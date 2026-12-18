import Lower
namespace Query
open FieldEffect

variable {V K : Type} [DecidableEq V] [Lean.Grind.Field K] {T : V → Prop}
variable {k d : Nat} {vs : List V}

def pins (q : Q V) := q.1 :: q.2.toList

omit [DecidableEq V] in
theorem pins_nd {q : Q V} (ok : Legal k q) : (pins q).Nodup := by
  exact List.nodup_cons.mpr ⟨ok.2, by cases q.2 <;> simp⟩

theorem observed_ask {B : Edges V K} {r : V → Nat} (h : Acyclic B r)
    {q : Q V} (ok : Legal k q) (x : Subtype T) :
    answer B (pins q) (pulse q.1) x.val = ask T B q x := by
  by_cases e : q.1 = x.val
  · simp [answer,pulse,e,ask,pins]
  · by_cases b : x.val ∈ q.2.toList
    · have m : x.val ∈ pins q := List.mem_cons.mpr (.inr b)
      simp only [answer, m, pulse, e, ask, b, ite_true, ite_false]
    · unfold pins
      rw [single_response h _ _ _ ok.2 b e]
      simp [ask,e,b]

/-- A black-box answer is defined directly by the structural equations.
    It does not refer to total effects. -/
def Returned (vs : List V) (T : V → Prop) (A : Edges V K)
    (q : Q V) (a : Subtype T → K) : Prop :=
  ∃ y, Solves vs A (pins q) (pulse q.1) y ∧ ∀ t : Subtype T, y t.val = a t

theorem returned_iff {A : Edges V K} {r : V → Nat} (h : Acyclic A r)
    {q : Q V} (ok : Legal k q) {a : Subtype T → K} :
    Returned vs T A q a ↔ ask T (induced A r h vs) q = a := by
  have b := induced_acyclic h vs
  have real := answer_solves b (induced_eq h vs) (pins q) (pulse q.1) (pins_nd ok)
  constructor
  · rintro ⟨y,hy,e⟩
    funext t
    rw [← observed_ask b ok t, unique_solution h real hy, e t]
  · intro e
    exact ⟨_,real,fun t => (observed_ask b ok t).trans (congrFun e t)⟩

/-- A depth budget for deterministic decision trees on direct matrices.
    At a leaf all remaining instances have identical responses to arbitrary
    assignments with support size at most k, not just the pulse probes. -/
inductive DirectTree (vs : List V) (T : V → Prop) (k : Nat) :
    Nat → (Edges V K → Prop) → Prop where
  | done {d S} (solved : ∀ A D, S A → S D → DirectAgreement vs A D T k) :
      DirectTree vs T k d S
  | step {d S} (q : Q V) (ok : Legal k q)
      (branches : ∀ a : Subtype T → K,
        DirectTree vs T k d (fun A => S A ∧ Returned vs T A q a)) :
      DirectTree vs T k (d+1) S

theorem to_direct {P S : Edges V K → Prop} (tree : Tree T k d P)
    (lift : ∀ A, S A → ∃ r, ∃ h : Acyclic A r, P (induced A r h vs)) :
    DirectTree vs T k d S := by
  induction tree generalizing S with
  | done solved =>
    apply DirectTree.done
    intro A D a b
    obtain ⟨r,h,p⟩ := lift A a
    obtain ⟨s,g,q⟩ := lift D b
    exact (structural_criterion vs h g).mpr (solved _ _ p q)
  | step q ok _ ih =>
    apply DirectTree.step q ok
    intro a
    apply ih a
    rintro A ⟨m,e⟩
    obtain ⟨r,h,p⟩ := lift A m
    exact ⟨r,h,p,(returned_iff h ok).mp e⟩

theorem from_direct {P S : Edges V K → Prop} (tree : DirectTree vs T k d S)
    (hn : vs.Nodup) (all : ∀ x, x ∈ vs)
    (lift : ∀ B, P B → Graph B ∧ S (cut B vs)) : Tree T k d P := by
  induction tree generalizing P with
  | done solved =>
    apply Tree.done
    intro B C b c
    obtain ⟨⟨r,h⟩,p⟩ := lift B b
    obtain ⟨⟨s,g⟩,q⟩ := lift C c
    have e := solved _ _ p q
    rwa [structural_criterion vs (cut_acyclic h vs) (cut_acyclic g vs),
         induced_cut h vs hn all, induced_cut g vs hn all] at e
  | step q ok _ ih =>
    apply Tree.step q ok
    intro a
    apply ih a
    rintro B ⟨m,e⟩
    obtain ⟨⟨r,h⟩,p⟩ := lift B m
    refine ⟨⟨r,h⟩, p,(returned_iff (cut_acyclic h vs) ok).mpr ?_⟩
    rwa [induced_cut h vs hn all]

def DirectPossible (K : Type) [Lean.Grind.Field K] (vs : List V)
    (T : V → Prop) (k d : Nat) :=
  DirectTree vs T k d (Graph (K := K))

theorem direct_bridge (hn : vs.Nodup) (all : ∀ x, x ∈ vs) :
    DirectPossible K vs T k d ↔ Possible K T k d := by
  constructor
  · intro tree
    apply from_direct tree hn all
    rintro B ⟨r,h⟩
    exact ⟨⟨r,h⟩,r,cut_acyclic h vs⟩
  · intro tree
    apply to_direct tree
    rintro A ⟨r,h⟩
    exact ⟨r,h,r,induced_acyclic h vs⟩

#print axioms returned_iff
#print axioms direct_bridge

end Query
