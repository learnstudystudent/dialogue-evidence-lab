import Direct

namespace Effect

variable {V : Type}

theorem total_add (l : List V) (f g : V → Rat) :
    total l (fun i => f i + g i) = total l f + total l g := by
  induction l with
  | nil => simp only [total, Rat.add_zero]
  | cons a l ih => simp only [total, ih]; grind

theorem total_mul_left (l : List V) (c : Rat) (f : V → Rat) :
    total l (fun i => c * f i) = c * total l f := by
  induction l with
  | nil => simp only [total, Rat.mul_zero]
  | cons a l ih => simp only [total, ih, Rat.mul_add]

theorem total_mul_right (l : List V) (c : Rat) (f : V → Rat) :
    total l (fun i => f i * c) = total l f * c := by
  induction l with
  | nil => simp only [total, Rat.zero_mul]
  | cons a l ih => simp only [total, ih, Rat.add_mul]

theorem total_comm (l vs : List V) (f : V → V → Rat) :
    total l (fun i => total vs (f i)) =
      total vs (fun x => total l (fun i => f i x)) := by
  induction l with
  | nil =>
    simp only [total]
    exact (total_zero (fun _ _ => rfl)).symm
  | cons a l ih =>
    simp only [total, ih]
    exact (total_add _ (f a) (fun x => total l (fun i => f i x))).symm

variable [DecidableEq V] {A B C D : Edges V} {r s : V → Nat} {T : V → Prop} {k : Nat}

theorem total_pulse (l : List V) (u : V → Rat) (t : V) (hl : l.Nodup) (ht : t ∈ l) :
    total l (fun i => u i * pulse i t) = u t := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp hl
    rw [total]
    by_cases e : a = t
    · subst a
      have z : total l (fun i => u i * pulse i t) = 0 := by
        apply total_zero
        intro x hx
        have ne : x ≠ t := by intro ex; subst x; exact na hx
        simp [pulse, ne, Rat.mul_zero]
      rw [z]
      simp [pulse, Rat.mul_one, Rat.add_zero]
    · have m := (List.mem_cons.mp ht).resolve_left (Ne.symm e)
      rw [ih nd m]
      simp [pulse, e, Rat.mul_zero, Rat.zero_add]

theorem answer_gain (B : Edges V) (l : List V) (u : V → Rat) (t : V)
    (hl : l.Nodup) :
    answer B l u t = total l (fun i => u i * gain B l i t) := by
  unfold answer
  split
  · next ht =>
    simp only [gain, ht, ite_true, Rat.add_zero]
    exact (total_pulse _ _ _ hl ht).symm
  · next nt =>
    apply total_eq
    intro i hi
    have ne : i ≠ t := by intro ex; subst i; exact nt hi
    simp [gain, pulse, nt, ne, Rat.zero_add]

/-- Forced fields receive the prescribed shifts. All others recompute from
    the direct parents. This definition uses no total effects or cut operator. -/
def Solves (vs : List V) (A : Edges V) (l : List V) (u y : V → Rat) : Prop :=
  ∀ t, y t = if t ∈ l then u t else total vs (fun x => y x * A x t)

theorem answer_solves (h : Acyclic B r) {vs : List V} (e : Expands vs A B)
    (l : List V) (u : V → Rat) (hl : l.Nodup) : Solves vs A l u (answer B l u) := by
  intro t
  by_cases ht : t ∈ l
  · simp only [answer, ht, ite_true]
  · rw [ite_eq_right ht]
    conv => lhs; unfold answer; rw [ite_eq_right ht]
    calc
      _ = total l (fun i => total vs (fun x => u i * gain B l i x * A x t)) := by
        apply total_eq
        intro i _
        rw [cut_expands h e l hl i t, ← total_mul_left]
        apply total_eq
        intro x _
        exact (Rat.mul_assoc _ _ _).symm
      _ = total vs (fun x => total l (fun i => u i * gain B l i x * A x t)) :=
        total_comm l vs (fun i x => u i * gain B l i x * A x t)
      _ = _ := by
        apply total_eq
        intro x _
        rw [answer_gain B l u x hl]
        exact total_mul_right _ _ (fun i => u i * gain B l i x)

theorem unique_solution (h : Acyclic A r) {vs l : List V} {u y z : V → Rat}
    (hy : Solves vs A l u y) (hz : Solves vs A l u z) :
    y = z := by
  funext t
  induction t using (measure r).wf.induction with
  | h t ih =>
    rw [hy t, hz t]
    split
    · rfl
    · apply total_eq
      intro x _
      by_cases e : A x t = 0
      · simp only [e, Rat.mul_zero]
      · rw [ih x (h e)]

/-- Agreement in the original simultaneous linear equations, with independent
    topological orders and the same list of fields. No structural assumption
    on T (it may include internal nodes). -/
def DirectAgreement (vs : List V) (A D : Edges V) (T : V → Prop) (k : Nat) : Prop :=
  ∀ (l : List V), l.length ≤ k → l.Nodup → ∀ (u y z : V → Rat),
    Solves vs A l u y → Solves vs D l u z → ∀ t, T t → y t = z t

theorem solution_exists (vs : List V) (h : Acyclic A r)
    (l : List V) (u : V → Rat) (hl : l.Nodup) :
    ∃ y, Solves vs A l u y :=
  ⟨_, answer_solves (induced_acyclic h vs) (induced_eq h vs) l u hl⟩

theorem structural_criterion (vs : List V) (h : Acyclic A r) (g : Acyclic D s) :
    DirectAgreement vs A D T k ↔
      Same (induced A r h vs) (induced D s g vs) T k := by
  have b := induced_acyclic h vs
  have c := induced_acyclic g vs
  rw [← response_criterion b c]
  constructor
  · intro agree l hk hl u
    exact agree l hk hl u _ _
      (answer_solves b (induced_eq h vs) l u hl)
      (answer_solves c (induced_eq g vs) l u hl)
  · intro agree l hk hl u y z hy hz t ht
    rw [unique_solution h hy (answer_solves b (induced_eq h vs) l u hl),
        unique_solution g hz (answer_solves c (induced_eq g vs) l u hl)]
    exact agree l hk hl u t ht

#print axioms answer_solves
#print axioms solution_exists
#print axioms unique_solution
#print axioms structural_criterion

end Effect
