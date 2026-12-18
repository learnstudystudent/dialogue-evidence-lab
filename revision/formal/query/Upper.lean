import Schedule
namespace Query
open FieldEffect

variable {V K : Type} [DecidableEq V] [Lean.Grind.Field K] {T : V → Prop}
variable {B C : Edges V K}

theorem column (p : Layout T) (hb : Graph B) (hc : Graph C)
    (e : ∀ q ∈ one p, ask T B q = ask T C q) (t : V) (ht : T t) (i : V) :
    B i t = C i t := by
  obtain ⟨r,h⟩ := hb
  obtain ⟨s,g⟩ := hc
  by_cases ne : i = t
  · subst i
    exact (back_zero h (Nat.le_refl (r t))).trans (back_zero g (Nat.le_refl (s t))).symm
  have m : (i,none) ∈ one p := by
    apply (one_mem _ _ _).mpr
    refine ⟨rfl, ?_⟩
    by_cases multi : p.t = p.s
    · exact Or.inl (fun eq => ne (eq.trans (p.unique multi t ht).symm))
    · exact Or.inr multi
  have ans := congrFun (e _ m) ⟨t,ht⟩
  rwa [ask_single ht ne, ask_single ht ne] at ans

theorem one_upper (K : Type) [Lean.Grind.Field K] (p : Layout T)
    {d : Nat} (size : oneCost p ≤ d) : Possible K T 1 d := by
  unfold Possible
  have n := one_len p
  rw [show d = (one p).length + (d - oneCost p) by omega]
  apply batch _ (one_legal p (Nat.le_refl _))
  intro P hp e
  apply Tree.done
  intro B C b c
  have v (M : Edges V K) (j : V) : Visible M T 1 j ↔ T j := by simp [Visible]
  exact ⟨fun j => (v B j).trans (v C j).symm,
    fun j hj => column p (hp _ b) (hp _ c) (e _ _ b c) j ((v B j).mp hj)⟩

omit [DecidableEq V] in
theorem nonzero_witness (p : Layout T) (D : Edges V K) :
    ∃ f : V → V, (∀ j, T (f j)) ∧
         (∀ j, (∃ t, T t ∧ D j t ≠ 0) → D j (f j) ≠ 0) := by
  have point (j : V) : ∃ t, T t ∧ ((∃ y, T y ∧ D j y ≠ 0) → D j t ≠ 0) := by
    by_cases e : ∃ y, T y ∧ D j y ≠ 0
    · obtain ⟨t,ht,nz⟩ := e
      exact ⟨t,ht,fun _ => nz⟩
    · exact ⟨p.t,p.ht,fun h => False.elim (e h)⟩
  exact ⟨fun j => Classical.choose (point j),fun j => (Classical.choose_spec (point j)).1,
      fun j => (Classical.choose_spec (point j)).2⟩

theorem two_recover (p : Layout T) (f : V → V) (target : ∀ j, T (f j))
    (hb : Graph B) (hc : Graph C)
    (col : ∀ t, T t → ∀ i, B i t = C i t)
    (nz : ∀ j, (∃ t, T t ∧ B j t ≠ 0) → B j (f j) ≠ 0)
    (pair : ∀ q ∈ pairs p f, ask T B q = ask T C q) : Same B C T 2 := by
  obtain ⟨r,h⟩ := hb
  obtain ⟨s,g⟩ := hc
  have v (M : Edges V K) (j : V) :
      Visible M T 2 j ↔ T j ∨ ∃ t, T t ∧ M j t ≠ 0 := by
    simp [Visible, and_comm]
  have eq_vis (j : V) : Visible B T 2 j ↔ Visible C T 2 j := by
    rw [v,v]
    constructor
    · rintro (e | ⟨t,ht,n⟩)
      · exact Or.inl e
      · exact Or.inr ⟨t,ht,(col t ht j) ▸ n⟩
    · rintro (e | ⟨t,ht,n⟩)
      · exact Or.inl e
      · exact Or.inr ⟨t,ht,(col t ht j).symm ▸ n⟩
  refine ⟨eq_vis, ?_⟩
  intro j hj i
  by_cases jT : T j
  · exact col j jT i
  have n := nz j (((v B j).mp hj).resolve_left jT)
  have m : C j (f j) ≠ 0 := (col (f j) (target j) j) ▸ n
  by_cases eq : i = j
  · subst i
    exact (back_zero h (Nat.le_refl (r j))).trans (back_zero g (Nat.le_refl (s j))).symm
  by_cases et : i = f j
  · subst i
    exact (back_zero h (Nat.le_of_lt (h n))).trans (back_zero g (Nat.le_of_lt (g m))).symm
  have jt : j ≠ f j := fun e => jT (e.symm ▸ target j)
  have mem := (pairs_mem p f i (some j)).mpr ⟨j,rfl,jT,eq,et⟩
  have a := congrFun (pair _ mem) ⟨f j,target j⟩
  rw [ask_pair (target j) et jt,ask_pair (target j) et jt,
      col _ (target j) i, col _ (target j) j] at a
  grind

theorem two_upper (K : Type) [Lean.Grind.Field K] (p : Layout T)
    {d : Nat} (size : twoCost p ≤ d) : Possible K T 2 d := by
  unfold Possible
  have n := one_len p
  unfold twoCost at size
  rw [show d = (one p).length + (d - oneCost p) by omega]
  apply batch _ (one_legal p (by decide))
  intro S sub eq
  have col (B C : Edges V K) (b : S B) (c : S C) :=
    column p (sub _ b) (sub _ c) (eq _ _ b c)
  by_cases live : ∃ D, S D
  · obtain ⟨D,hD⟩ := live
    obtain ⟨f,ht,nz⟩ := nonzero_witness p D
    have len := pairs_len p f ht
    rw [show d - oneCost p = (pairs p f).length + (d - twoCost p) by
        unfold twoCost; omega]
    apply batch _ (pairs_legal p f)
    intro P hp pair
    apply Tree.done
    intro B C b c
    have b' := hp _ b
    have c' := hp _ c
    refine two_recover p f ht (sub _ b') (sub _ c') (col _ _ b' c') ?_ (pair _ _ b c)
    intro j ex
    obtain ⟨t,Tt,n⟩ := ex
    rw [col B D b' hD _ (ht j) j]
    exact nz j ⟨t,Tt,(col B D b' hD _ Tt j) ▸ n⟩
  · exact Tree.done (fun B _ b _ => False.elim (live ⟨B,b⟩))

#print axioms one_upper
#print axioms two_upper
end Query
