import Cover
import Repair

namespace Hard
variable {V E : Type} [DecidableEq V] [DecidableEq E]

namespace Graph
variable (G : Graph V E) {k : Nat}

def Decision (gate : Gate) (k m : Nat) :=
  ∃ S, Safe gate G.subdivide k S ∧ price G.subdivide S ≤ m

theorem soft_decision (pos : 0 < k) (m : Nat) :
    (∃ D, G.Covers D ∧ G.cost D ≤ m) ↔
      G.Decision soft k (G.edges.xs.length + m) := by
  simp only [Decision,soft_iff pos]
  exact G.twice_subdivided m

theorem hard_decision (pos : 0 < k) (m : Nat) :
    (∃ D, G.Covers D ∧ G.cost D ≤ m) ↔
      G.Decision hard k (G.edges.xs.length + m) := by
  rw [hard_eq_soft]
  exact G.soft_decision pos m

def CoverValue (n : Nat) :=
  (∃ D, G.Covers D ∧ G.cost D = n) ∧ ∀ Y, G.Covers Y → n ≤ G.cost Y

def ConfirmationValue (gate : Gate) (k n : Nat) :=
  (∃ S, Safe gate G.subdivide k S ∧ price G.subdivide S = n) ∧
  ∀ S, Safe gate G.subdivide k S → n ≤ price G.subdivide S

omit [DecidableEq V] [DecidableEq E] in
theorem exists_min : ∃ n, G.CoverValue n := by
  have smallest (D : V → Bool) (ok : G.Covers D) : ∃ n, G.CoverValue n := by
    induction D using (measure G.cost).wf.induction with
    | h D ih =>
      by_cases best : ∀ Y, G.Covers Y → G.cost D ≤ G.cost Y
      · exact ⟨G.cost D,⟨D,ok,rfl⟩,best⟩
      have better : ∃ Y, G.Covers Y ∧ G.cost Y < G.cost D := by
        apply Classical.byContradiction
        intro no
        exact best (fun Y y => Nat.le_of_not_lt (fun lt => no ⟨Y,y,lt⟩))
      obtain ⟨Y,y,lt⟩ := better
      exact ih Y lt y
  exact smallest (fun _ => true) (fun _ => Or.inl rfl)

theorem exact_values (pos : 0 < k) :
    ∃ n, G.CoverValue n ∧
      G.ConfirmationValue soft k (G.edges.xs.length + n) ∧
      G.ConfirmationValue hard k (G.edges.xs.length + n) := by
  obtain ⟨n,⟨D,ok,rfl⟩,best⟩ := G.exists_min
  obtain ⟨cov,eq,least⟩ := G.min_transfer ok best
  have softMin : G.ConfirmationValue soft k (G.edges.xs.length + G.cost D) := by
    simp only [ConfirmationValue,soft_iff pos]
    exact ⟨⟨_,cov,eq⟩,least⟩
  exact ⟨_,⟨⟨D,ok,rfl⟩,best⟩,softMin,hard_eq_soft.symm ▸ softMin⟩

#print axioms soft_decision
#print axioms hard_decision
#print axioms exact_values
end Graph
end Hard
