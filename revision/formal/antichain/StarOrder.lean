import PairCut

namespace Compressed.Star

/-- A family witnessing unbounded improvement over branching on all
    violation tails. The n leaves are sources and the center is the only
    terminal. All existing lengths are zero, and the budget is one. -/
def graph (n : Nat) : Graph (Option (Fin n)) where
  src v a := v ≠ none ∧ a = 0
  arc i j w := i ≠ none ∧ j = none ∧ w = 0
  dst j d := j = none ∧ d = 0

def vertices (n : Nat) := Free (graph n) (fun _ => True) 1

variable {n : Nat}

theorem present (i : Option (Fin n)) : vertices n i := by
  refine ⟨trivial,?_⟩
  rintro ⟨a,b,start,stop,_⟩
  exact start.1 stop.1

theorem arc (i : Fin n) : Violation (graph n) (vertices n) 1 (some i) none 0 := by
  refine ⟨present _,present _,⟨⟨by simp,rfl,rfl⟩,fun _ _ => Nat.zero_le _⟩,0,0,
    ⟨.src (present _) ⟨by simp,rfl⟩,fun _ _ => Nat.zero_le _⟩,
    ⟨direct_tail (graph n) (vertices n) ⟨rfl,rfl⟩,fun _ _ => Nat.zero_le _⟩,
    Nat.zero_lt_one,?_⟩
  rintro ⟨_,start,_⟩
  exact start.1 rfl

theorem old_exception (i : Option (Fin n)) :
    (¬ MinimumXi (graph n) (vertices n) 1 i) ↔ i ≠ none := by
  rw [xi_no_violation (present i)]
  constructor
  · intro h eq
    subst i
    exact h (fun _ _ bad => bad.2.2.1.1.1 rfl)
  · intro ne all
    cases i with
    | none => contradiction
    | some i => exact all none 0 (arc i)

theorem leaves_antichain (n : Nat) :
    Antichain (graph n) (vertices n) 1 (fun i => i ≠ none) := by
  intro i j _ leaf w path
  cases path with
  | one bad => exact leaf bad.2.2.1.1.2.1
  | next _ bad => exact leaf bad.2.2.1.1.2.1

theorem every_cover {B : Option (Fin n) → Prop}
    (h : PairCover (graph n) (vertices n) 1 B) (i : Fin n) : B (some i) ∨ B none := by
  apply h
  exact ⟨by simp,Or.inl (conflict_iff.mpr ⟨0,0,0,
    .src (present _) ⟨by simp,rfl⟩,.one (arc i),
    direct_tail (graph n) (vertices n) ⟨rfl,rfl⟩,Nat.zero_lt_one⟩)⟩

theorem center_cover (n : Nat) :
    PairCover (graph n) (vertices n) 1 (fun i => i = none) := by
  have order : Ranked (graph n) (fun i => if i = none then 1 else 0) := by
    rintro i j w ⟨ne,rfl,_⟩
    simp [ne]
  exact (cover_iff_separated order).mpr (antichain_separated (leaves_antichain n))

#print axioms old_exception
#print axioms leaves_antichain
#print axioms every_cover
#print axioms center_cover
end Compressed.Star
