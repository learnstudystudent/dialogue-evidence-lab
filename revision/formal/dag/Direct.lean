import Observe

namespace Effect

variable {V : Type} [DecidableEq V] {A B : Edges V} {r : V → Nat}

/-- Direct coefficients A induce the strict part B of the total-effect matrix.
    Contributions with a zero last edge are skipped to justify termination. -/
def induced (A : Edges V) (r : V → Nat) (h : Acyclic A r)
    (vs : List V) (i t : V) : Rat :=
  total vs fun x => if _hx : A x t ≠ 0 then
    (pulse i x + induced A r h vs i x) * A x t else 0
termination_by r t
decreasing_by exact h _hx

def Expands (vs : List V) (A B : Edges V) : Prop :=
  ∀ i t, B i t = total vs (fun x => (pulse i x + B i x) * A x t)

theorem induced_eq (h : Acyclic A r) (vs : List V) :
    Expands vs A (induced A r h vs) := by
  intro i t
  rw [induced]
  apply total_eq
  intro x _
  split
  · rfl
  · next hn => rw [Classical.byContradiction hn, Rat.mul_zero]

theorem induced_acyclic (h : Acyclic A r) (vs : List V) :
    Acyclic (induced A r h vs) r := by
  intro i t
  induction t using (measure r).wf.induction with
  | h t ih =>
    intro nz
    apply Classical.byContradiction
    intro ge
    apply nz
    rw [induced_eq h vs]
    apply total_zero
    intro x _
    by_cases e : A x t = 0
    · rw [e, Rat.mul_zero]
    have lt := h e
    have z : induced A r h vs i x = 0 := by
      apply Classical.byContradiction
      intro nonzero
      exact ge (Nat.lt_trans (ih x lt nonzero) lt)
    have ne : i ≠ x := by intro f; subst x; exact ge lt
    simp only [z, pulse, ite_eq_right ne, Rat.add_zero, Rat.zero_mul]

/-- Contribution to a node x from a unit assigned at i, pins l. -/
def gain (B : Edges V) (l : List V) (i x : V) : Rat :=
  pulse i x + if x ∈ l then 0 else cut B l i x

theorem cut_expands (h : Acyclic B r) {vs : List V} (e : Expands vs A B)
    (l : List V) (hn : l.Nodup) (i t : V) :
    cut B l i t = total vs (fun x => gain B l i x * A x t) := by
  induction l generalizing i with
  | nil => simpa only [cut, gain, List.not_mem_nil, ite_false] using e i t
  | cons a l ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp hn
    have ia := ih nd i
    have aa := ih nd a
    simp only [cut]
    rw [ia, aa, ← total_submul vs (gain B l i) (gain B l a) (fun x => A x t)]
    apply total_eq
    intro x _
    by_cases ex : a = x
    · subst x
      have diag := back_zero (cut_acyclic h l) (Nat.le_refl (r a))
      simp only [gain, pulse, na, ite_true, ite_false, List.mem_cons_self, diag]
      grind
    · simp only [gain, pulse, ex, List.mem_cons, Ne.symm ex, false_or, ite_false, cut]
      by_cases hx : x ∈ l <;> simp only [hx, ite_true, ite_false] <;> grind

end Effect
