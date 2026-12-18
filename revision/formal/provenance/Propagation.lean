import Identify
namespace Provenance
variable {V K : Type} [Lean.Grind.Field K]
variable {D : DAG V K} {p q : Table V K} {i j : V} {u v : V → K}

/-- Recover parents in increasing rank. Preserve the arbitrary experiment
    at i and before it, leave j unpinned, and directly assign all remaining
    nodes. Earlier parents already agree, later and tied parents are pinned,
    and the response at i has not changed. -/
theorem parent_same (same : SameAt D u v p q j) (a : p j = none) (b : q j = none)
    (edge : D.A i j ≠ 0) : SameAt D u v p q i := by
  classical
  induction i using (measure D.rank).wf.induction with
  | h i ih =>
    intro f allowed
    let g : Table V K := fun t =>
      if t = j then none
      else if t = i ∨ D.rank t < D.rank i then f t else some (u t)
    have legal : Levels u v g := by
      intro t z h
      unfold g at h
      split at h
      · contradiction
      split at h
      · exact allowed t z h
      · exact Or.inl (Option.some.inj h).symm
    have free : g j = none := by simp [g]
    have eq : original D (value D p g) j = original D (value D q g) j := by
      rw [←native free a,←native free b]
      exact same g legal
    have rest (t : V) (ne : t ≠ i) (parent : D.A t j ≠ 0) :
        value D p g t = value D q g t := by
      by_cases early : D.rank t < D.rank i
      · exact ih t early parent g legal
      · have nj : t ≠ j := fun e => Nat.ne_of_lt (D.forward parent) (congrArg D.rank e)
        have pin : g t = some (u t) := by simp [g,nj,ne,early]
        rw [imposed pin,imposed pin]
    have earlier (t : V) (lt : D.rank t < D.rank i) : f t = g t := by
      have nj : t ≠ j := fun e => Nat.ne_of_lt (Nat.lt_trans lt (D.forward edge))
        (congrArg D.rank e)
      simp [g,nj,lt]
    have nj : i ≠ j := fun e => Nat.ne_of_lt (D.forward edge) (congrArg D.rank e)
    have atI : f i = g i := by simp [g,nj]
    rw [unchanged atI earlier,unchanged atI earlier]
    exact one_parent edge rest eq

/-- Trace upward from each target in the first candidate only. A fixed
    site is included, but it does not pass the trace on to its parents. -/
inductive Reached (D : DAG V K) (T : V → Prop) (p : Table V K) : V → Prop where
  | target {j : V} : T j → Reached D T p j
  | parent {i j : V} : Reached D T p j → p j = none → D.A i j ≠ 0 → Reached D T p i

def Matches (D : DAG V K) (T : V → Prop) (p q : Table V K) :=
  ∀ j, Reached D T p j →
    (Root D j → effective D p j = effective D q j) ∧ (¬Root D j → p j = q j)

def TwoLevels (D : DAG V K) (T : V → Prop) (u v : V → K) (p q : Table V K) :=
  ∀ j, T j → SameAt D u v p q j

def All (D : DAG V K) (T : V → Prop) (p q : Table V K) :=
  ∀ f j, T j → value D p f j = value D q f j

variable {T : V → Prop}

theorem trace_same (sep : ∀ a, u a ≠ v a) (test : TwoLevels D T u v p q)
    (reach : Reached D T p i) : SameAt D u v p q i := by
  induction reach with
  | target ht => exact test _ ht
  | @parent i j _ free edge ih =>
    have notRoot : ¬Root D j := fun root => edge (root i)
    have pin := nonroot_pin sep ih notRoot
    exact parent_same ih free (pin.symm.trans free) edge

theorem necessary (sep : ∀ a, u a ≠ v a) (test : TwoLevels D T u v p q) :
    Matches D T p q := by
  intro j reach
  have eq := trace_same sep test reach
  exact ⟨root_effective eq,nonroot_pin sep eq⟩

theorem at_reached (matchPins : Matches D T p q) (f : Table V K)
    (reach : Reached D T p j) : value D p f j = value D q f j := by
  induction j using (measure D.rank).wf.induction with
  | h j ih =>
    cases pin : f j with
    | some x => rw [imposed pin,imposed pin]
    | none =>
      by_cases root : Root D j
      · rw [root_value root pin,root_value root pin]
        exact (matchPins j reach).1 root
      have eq := (matchPins j reach).2 root
      cases base : p j with
      | some a => rw [fixed pin base,fixed pin (eq.symm.trans base)]
      | none =>
        rw [native pin base,native pin (eq.symm.trans base)]
        exact original_congr (fun i edge =>
          ih i (D.forward edge) (.parent reach base edge))

theorem sufficient (matchPins : Matches D T p q) : All D T p q :=
  fun f _ ht => at_reached matchPins f (.target ht)

theorem two_level_iff (sep : ∀ a, u a ≠ v a) :
    TwoLevels D T u v p q ↔ Matches D T p q :=
  ⟨necessary sep,fun h t target f _ => sufficient h f t target⟩

theorem all_iff : All D T p q ↔ Matches D T p q := by
  constructor
  · intro h
    exact necessary (u:=fun _ => 0) (v:=fun _ => 1)
      (fun _ => Lean.Grind.Field.zero_ne_one) (fun j ht f _ => h f j ht)
  · exact sufficient

#print axioms parent_same
#print axioms trace_same
#print axioms two_level_iff
#print axioms all_iff
end Provenance
