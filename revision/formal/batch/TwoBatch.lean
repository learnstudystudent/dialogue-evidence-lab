import Answers

namespace Batch.Structural
variable {m : Nat} {K : Type}

/-- P.first is fixed. P.second is any function, with the whole first vector
    as its sole run-dependent argument. Either list may be empty or repeat. -/
structure Plan (m : Nat) (K : Type) where
  first : List (Ask m K)
  second : List K → List (Ask m K)

abbrev Oracle (m : Nat) (K : Type) := Ask m K → K

def tests (P : Plan m K) (f : Oracle m K) :=
  P.first ++ P.second (P.first.map f)

def transcript (P : Plan m K) (f : Oracle m K) :=
  let a := P.first.map f
  (a,(P.second a).map f)

variable [Lean.Grind.Field K]

/-- A single deterministic decoder must correctly predict all future
    allowed experiments for every acyclic structural model. -/
def Solves (P : Plan m K) : Prop :=
  ∃ decode : List K × List K → Oracle m K, ∀ f, Legal f → decode (transcript P f) = f

def Budget (P : Plan m K) (d : Nat) : Prop :=
  ∀ f, Legal f → (tests P f).length ≤ d

def Possible (m : Nat) (K : Type) [Lean.Grind.Field K] (d : Nat) :=
  ∃ P : Plan m K, Solves P ∧ Budget P d

theorem separation (P : Plan m K) :
    Solves P ↔ ∀ f g, Legal f → Legal g → transcript P f = transcript P g → f = g := by
  constructor
  · rintro ⟨D,h⟩ f g a b eq
    exact (h f a).symm.trans ((congrArg D eq).trans (h g b))
  · intro sep
    classical
    let D : List K × List K → Oracle m K := fun x =>
      if h : ∃ f, Legal f ∧ transcript P f = x then Classical.choose h else fun _ => 0
    refine ⟨D,fun f a => ?_⟩
    have ok : ∃ g, Legal g ∧ transcript P g = transcript P f := ⟨f,a,rfl⟩
    simp only [D,dite_eq_left ok]
    exact sep _ _ (Classical.choose_spec ok).1 a (Classical.choose_spec ok).2

/-- Reinsert uninformative responses at their original positions. -/
def inflate : List (Ask m K) → List K → List K
  | [], _ => []
  | q::qs, xs =>
    match simple q with
    | none => fixed q :: inflate qs xs
    | some _ => xs.headD 0 :: inflate qs xs.tail

theorem restore (L : List (Ask m K)) (M : Model m K) :
    inflate L ((L.filterMap simple).map (answer M)) = L.map (raw M) := by
  induction L with
  | nil => rfl
  | cons q qs ih =>
    cases h : simple q <;>
      simp only [inflate,h,List.filterMap_cons,List.map_cons,List.headD_cons,
                 List.tail_cons,ih,raw]

def simulate (P : Plan m K) : Policy m K where
  first := P.first.filterMap simple
  second := fun xs => (P.second (inflate P.first xs)).filterMap simple

theorem same_tests (P : Plan m K) (M : Model m K) :
    probes (simulate P) M = (tests P (raw M)).filterMap simple := by
  simp [probes,simulate,restore,tests,List.filterMap_append]

theorem transcript_eq {P : Plan m K} {M N : Model m K}
    (h : Agree (probes (simulate P) M) M N) :
    transcript P (raw M) = transcript P (raw N) := by
  rw [same_tests] at h
  have eq (q : Ask m K) (mem : q ∈ tests P (raw M)) : raw M q = raw N q := by
    cases k : simple q with
    | none => simp [raw,k]
    | some p =>
      have sub : p ∈ (tests P (raw M)).filterMap simple :=
        List.mem_filterMap.mpr ⟨q,mem,k⟩
      simp [raw,k,h p sub]
  have first : P.first.map (raw M) = P.first.map (raw N) :=
    List.map_congr_left (fun q m => eq q (List.mem_append_left _ m))
  have second : (P.second (P.first.map (raw M))).map (raw M) =
                (P.second (P.first.map (raw M))).map (raw N) :=
    List.map_congr_left (fun q m => eq q (List.mem_append_right _ m))
  simp only [transcript,← first,second]

theorem simulate_correct {P : Plan m K} (ok : Solves P) : Correct (simulate P) := by
  intro M N a b h
  have e := (separation P).mp ok _ _ (realization a) (realization b) (transcript_eq h)
  funext q
  rw [←raw_embed M q,←raw_embed N q,e]

theorem simulate_budget {P : Plan m K} {d : Nat} (size : Budget P d) :
    Affordable (simulate P) d := by
  intro M h
  rw [same_tests]
  exact Nat.le_trans (List.length_filterMap_le _ _) (size _ (realization h))

theorem two_batch_lower {P : Plan m K} {d : Nat} (ok : Solves P) (size : Budget P d) :
    m^2 ≤ d :=
  lower (simulate_correct ok) (simulate_budget size)

/-- The matching one-batch list is completely explicit. -/
def once (m : Nat) (K : Type) [Lean.Grind.Field K] : Plan m K :=
  ⟨(direct m K).first.map embed,fun _ => []⟩

theorem one_batch_cost (f : Oracle m K) :
    (tests (once m K) f).length = m^2 := by
  simp [tests,once,direct,slots_length]

theorem one_batch_correct (m : Nat) (K : Type) [Lean.Grind.Field K] :
    Solves (once m K) := by
  apply (separation _).mpr
  intro f g a b h
  obtain ⟨M,_,rfl⟩ := representation.mp a
  obtain ⟨N,_,rfl⟩ := representation.mp b
  have eq := congrArg Prod.fst h
  simp only [transcript,once,List.map_map,Function.comp_def,raw_embed] at eq
  have same : Agree (probes (direct m K) M) M N := by
    intro q mem
    have e : q ∈ (direct m K).first := by simpa [probes,direct] using mem
    exact List.map_inj_left.mp eq q e
  have res := identified same
  funext q
  simp [raw,res]

theorem exact_two_batches (m : Nat) (K : Type) [Lean.Grind.Field K] (d : Nat) :
    Possible m K d ↔ m^2 ≤ d := by
  constructor
  · rintro ⟨P,h,q⟩
    exact two_batch_lower h q
  · intro h
    exact ⟨once m K,one_batch_correct m K,fun f _ => (one_batch_cost f).symm ▸ h⟩

#print axioms two_batch_lower
#print axioms one_batch_cost
#print axioms one_batch_correct
#print axioms exact_two_batches
end Batch.Structural
