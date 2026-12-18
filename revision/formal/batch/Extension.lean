import Orders
namespace Batch
open Classical
variable {m : Nat} {K : Type} [Lean.Grind.Field K]

/-- Does this edge support nonzero weights in both possible orders? -/
def Both (L : Batch m K) (e : Edge m) :=
  ∃ p : K × K, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ Kernel L e p.1 p.2

noncomputable def weights (L : Batch m K) (e : Edge m) : K × K :=
  if h : Both L e then Classical.choose h else (0,0)

theorem fit (L : Batch m K) (e : Edge m) :
    Kernel L e (weights L e).1 (weights L e).2 := by
  unfold weights
  split
  · next h => exact (Classical.choose_spec h).2.2
  · intro x y _
    exact (Lean.Grind.Semiring.zero_mul _).trans (Lean.Grind.Semiring.zero_mul _).symm

theorem wt_nonzero {L : Batch m K} {e : Edge m} (h : Both L e) :
    (weights L e).1 ≠ 0 ∧ (weights L e).2 ≠ 0 := by
  unfold weights
  rw [dite_eq_left h]
  exact ⟨(Classical.choose_spec h).1,(Classical.choose_spec h).2.1⟩

noncomputable def extend (L : Batch m K) (r : Fin m → Nat) : Model m K where
  a := fun _ => 1
  w := fun e => if r e.i < r e.j then ((weights L e).1,0) else (0,(weights L e).2)

theorem extend_ok (L : Batch m K) {r : Fin m → Nat} (hr : Total r) :
    Consistent r (extend L r) := by
  intro e
  have ne : r e.i ≠ r e.j := by
    intro eq
    have := hr eq
    have := e.lt
    omega
  simp only [extend]
  split
  · next h => exact ⟨fun _ => ⟨h,neq_one⟩,fun hn => False.elim (hn rfl)⟩
  · exact ⟨fun hn => False.elim (hn rfl),fun _ => ⟨by omega,neq_one⟩⟩

theorem extend_valid (L : Batch m K) {r : Fin m → Nat} (hr : Total r) :
    Valid (extend L r) := ⟨r,hr,extend_ok L hr⟩

/-- Even when the first list contains multiple probes per edge, it admits
    one shared transcript consistent with *every* choice of total order. -/
theorem same_first (L : Batch m K) (r s : Fin m → Nat) :
    Agree L (extend L r) (extend L s) := by
  intro q m
  cases q with
  | single => rfl
  | pair e x y =>
    have eq := fit L e x y m
    simp only [answer, extend]
    split <;> split <;> simp only <;> grind

noncomputable def joint (P : Policy m K) := probes P (extend P.first Fin.val)

theorem same_joint (P : Policy m K) (r : Fin m → Nat) :
    probes P (extend P.first r) = joint P := by
  simp only [joint,probes,map_eq (same_first P.first r Fin.val)]

theorem on_branch {P : Policy m K} (ok : Correct P)
    (M N : Model m K) (v : Valid M) (w : Valid N) (r : Fin m → Nat)
    (first : Agree P.first M (extend P.first r)) (both : Agree (joint P) M N) :
    answer M = answer N := by
  have same : probes P M = probes P (extend P.first r) := by
    simp only [probes,map_eq first]
  apply ok M N v w
  rw [same,same_joint]
  exact both

theorem both_of_joint {P : Policy m K} {e : Edge m} {a b : K}
    (nz : a ≠ 0) (nz' : b ≠ 0) (ker : Kernel (joint P) e a b) :
    Both P.first e := by
  exact ⟨(a,b),nz,nz',fun x y mem => ker x y (List.mem_append.mpr (.inl mem))⟩

end Batch
