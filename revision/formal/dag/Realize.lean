import Structural

namespace Effect

variable {V : Type} {A B C : Edges V} {r : V → Nat}

private theorem total_submul_right (l : List V) (f g h : V → Rat) (c : Rat) :
    total l (fun j => h j * (f j - g j * c)) =
      total l (fun j => h j * f j) - total l (fun j => h j * g j) * c := by
  induction l with
  | nil => simp only [total]; grind
  | cons a l ih => simp only [total, ih]; grind

theorem cut_right (h : Acyclic B r) (l : List V) (i t : V) :
    cut B l i t + total l (fun j => B i j * cut B l j t) = B i t := by
  induction l generalizing t with
  | nil => simp only [cut, total, Rat.add_zero]
  | cons a l ih =>
    have z : cut B l a a = 0 := back_zero (cut_acyclic h l) (Nat.le_refl _)
    have x := ih t
    have y := ih a
    have e := total_submul_right l (fun j => cut B l j t) (fun j => cut B l j a)
      (B i) (cut B l a t)
    simp only [cut, total]
    rw [e, z]
    grind

variable [DecidableEq V]

theorem realize (h : Acyclic B r) (vs : List V) (hn : vs.Nodup) (cover : ∀ x, x ∈ vs) :
    Expands vs (cut B vs) B := by
  intro i t
  have pulse_eq : total vs (fun x => pulse i x * cut B vs x t) = cut B vs i t := by
    rw [← total_pulse vs (fun x => cut B vs x t) i hn (cover i)]
    apply total_eq
    intro x _
    by_cases e : x = i
    · subst x; exact Rat.mul_comm _ _
    · simp [pulse, e, Ne.symm e, Rat.zero_mul, Rat.mul_zero]
  simp only [Rat.add_mul]
  rw [total_add vs (fun x => pulse i x * cut B vs x t) (fun x => B i x * cut B vs x t),
      pulse_eq]
  exact (cut_right h vs i t).symm

theorem expansion_unique (h : Acyclic A r) {vs : List V}
    (hb : Expands vs A B) (hc : Expands vs A C) : B = C := by
  funext i t
  induction t using (measure r).wf.induction with
  | h t ih =>
    rw [hb i t, hc i t]
    apply total_eq
    intro x _
    by_cases e : A x t = 0
    · rw [e, Rat.mul_zero, Rat.mul_zero]
    · rw [ih x (h e)]

/-- Every ranked strict total-effect matrix is realized by a direct
    coefficient matrix on the same fields and with the same rank. -/
theorem induced_cut (h : Acyclic B r) (vs : List V) (hn : vs.Nodup)
    (cover : ∀ x, x ∈ vs) :
    induced (cut B vs) r (cut_acyclic h vs) vs = B :=
  expansion_unique (cut_acyclic h vs) (induced_eq _ _) (realize h vs hn cover)

#print axioms induced_cut

end Effect
