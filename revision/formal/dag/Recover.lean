import Effect

namespace Effect

variable {V : Type} {B C : Edges V} {T : V → Prop} {r s : V → Nat} {k : Nat}

/-- Blocking vertices cannot introduce an arrow against the topological order. -/
theorem cut_acyclic (h : Acyclic B r) (l : List V) : Acyclic (cut B l) r := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    intro i j hn
    rw [cut] at hn
    by_cases e : cut B l i j = 0
    · have p : cut B l i a ≠ 0 := by intro f; simp [e, f, Rat.zero_mul] at hn; exact hn (by grind)
      have q : cut B l a j ≠ 0 := by intro f; simp [e, f, Rat.mul_zero] at hn; exact hn (by grind)
      exact Nat.lt_trans (ih p) (ih q)
    · exact ih e

theorem back_zero (h : Acyclic B r) {i j : V} (a : r j ≤ r i) : B i j = 0 :=
  Classical.byContradiction fun b => (Nat.not_lt_of_le a) (h b)

theorem cut_late (h : Acyclic B r) (i j : V) (l : List V)
    (late : ∀ a ∈ l, r j ≤ r a) : cut B l i j = B i j := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e := back_zero (cut_acyclic h l) (late a List.mem_cons_self)
    have f := ih (fun x hx => late x (List.mem_cons_of_mem _ hx))
    simp only [cut, e, Rat.mul_zero, f]
    grind

theorem Tests.weaken (h : Tests B C T k) {d : Nat} (e : d ≤ k) : Tests B C T d :=
  fun l i t ht hl => h l i t ht (Nat.lt_of_lt_of_le hl e)

theorem Tests.flip (h : Tests B C T k) : Tests C B T k :=
  fun l i t ht hl nd hi htl hit => (h l i t ht hl nd hi htl hit).symm

/-- An observable target or a nonzero experiment separating this column.
    Both orders can differ. Only the selected downstream probes need be later. -/
def Probe (B : Edges V) (T : V → Prop) (r s : V → Nat) (k : Nat) (j : V) : Prop :=
  T j ∨ ∃ (t : V) (l : List V), T t ∧ l.length + 1 < k ∧ l.Nodup ∧ t ∉ l ∧
    (∀ a ∈ t :: l, r j < r a ∧ s j < s a) ∧ cut B l j t ≠ 0

private theorem early_not_mem {j : V} {xs : List V}
    (h : ∀ a ∈ xs, r j < r a ∧ s j < s a) : j ∉ xs :=
  fun e => Nat.lt_irrefl _ (h _ e).1

/-- Grow a probe one edge upstream. If a shortcut survives, keep it.
    Otherwise force y to zero, uncovering a nonzero contribution. -/
theorem Probe.step {i j : V} (hy : Probe B T r s k j) (pos : 0 < k)
    (h : Acyclic B r) (e : B i j ≠ 0) (f : s i < s j) :
    Probe B T r s (k+1) i := by
  have p := h e
  rcases hy with ht | ⟨t, l, ht, hl, hn, he, ha, hcut⟩
  · right
    refine ⟨j, [], ht, by simp; omega, by simp, by simp, ?_, e⟩
    simpa using And.intro p f
  · right
    have after : ∀ a ∈ t :: l, r i < r a ∧ s i < s a := by
      intro a mem
      exact ⟨Nat.lt_trans p (ha a mem).1, Nat.lt_trans f (ha a mem).2⟩
    by_cases skip : cut B l i t = 0
    · have nj : j ∉ t :: l := early_not_mem ha
      simp only [List.mem_cons, not_or] at nj
      refine ⟨t, j :: l, ht, by simp; omega, List.nodup_cons.mpr ⟨nj.2, hn⟩,
        by simp [Ne.symm nj.1, he], ?_, ?_⟩
      · intro a mem
        rcases List.mem_cons.mp mem with ha' | ha'
        · exact after a (List.mem_cons.mpr (.inl ha'))
        · rcases List.mem_cons.mp ha' with h' | h'
          · subst a; exact ⟨p,f⟩
          · exact after a (List.mem_cons_of_mem _ h')
      · have late := cut_late h i j l
          (fun a mem => Nat.le_of_lt (ha a (List.mem_cons_of_mem _ mem)).1)
        simp only [cut, skip, late]
        have nonzero : B i j * cut B l j t ≠ 0 := fun hz =>
          (Rat.mul_eq_zero.mp hz).elim e hcut
        grind
    · exact ⟨t,l,ht,by omega,hn,he,after,skip⟩

theorem Probe.recover (h : Acyclic B r) (g : Acyclic C s)
    (agree : Tests B C T k) (pos : 0 < k) {j : V} (probe : Probe B T r s k j) :
    ∀ i, B i j = C i j := by
  intro i
  by_cases hji : i = j
  · subst i
    exact (back_zero h (Nat.le_refl (r j))).trans (back_zero g (Nat.le_refl (s j))).symm
  rcases probe with hT | ⟨t,l,ht,hl,hn,he,ha,hcut⟩
  · exact agree [] i j hT pos (by simp) (by simp) (by simp) hji
  by_cases hmem : i ∈ t::l
  · exact (back_zero h (Nat.le_of_lt (ha i hmem).1)).trans
      (back_zero g (Nat.le_of_lt (ha i hmem).2)).symm
  have nj : j ∉ t::l := early_not_mem ha
  simp only [List.mem_cons, not_or] at nj hmem
  have a := agree l i t ht (by omega) hn hmem.2 he hmem.1
  have b := agree l j t ht (by omega) hn nj.2 he nj.1
  have c := agree (j::l) i t ht hl (List.nodup_cons.mpr ⟨nj.2,hn⟩)
     (by simp [hji,hmem.2]) (by simp [Ne.symm nj.1,he]) hmem.1
  have x := cut_late h i j l (fun a m => Nat.le_of_lt (ha a (List.mem_cons_of_mem _ m)).1)
  have y := cut_late g i j l (fun a m => Nat.le_of_lt (ha a (List.mem_cons_of_mem _ m)).2)
  simp only [cut, x, y, ← a, ← b] at c
  grind

theorem recover (h : Acyclic B r) (g : Acyclic C s)
    (agree : Tests B C T k) {j : V} (hj : Visible B T k j) :
    Probe B T r s k j ∧ Visible C T k j ∧ ∀ i, B i j = C i j := by
  induction k generalizing j with
  | zero => exact False.elim hj
  | succ k ih =>
    have pair : Probe B T r s (k+1) j ∧ Visible C T (k+1) j := by
      rcases hj with ht | ⟨y, e, hy⟩
      · exact ⟨Or.inl ht, Or.inl ht⟩
      · obtain ⟨py, vy, eq⟩ := ih (agree.weaken (Nat.le_succ k)) hy
        have nz : C j y ≠ 0 := (eq j) ▸ e
        have pos : 0 < k := by cases k with
                              | zero => exact False.elim hy
                              | succ => exact Nat.zero_lt_succ _
        exact ⟨py.step pos h e (g nz), Or.inr ⟨y,nz,vy⟩⟩
    exact ⟨pair.1, pair.2, pair.1.recover h g agree (Nat.zero_lt_succ _)⟩

theorem necessary (h : Acyclic B r) (g : Acyclic C s)
    (agree : Tests B C T k) : Same B C T k :=
  ⟨fun _ => ⟨fun hj => (recover h g agree hj).2.1, fun hj => (recover g h agree.flip hj).2.1⟩,
    fun _ hj => (recover h g agree hj).2.2⟩

end Effect
