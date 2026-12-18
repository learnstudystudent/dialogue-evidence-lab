import Std
/- Generated from the seven formal/dag modules by generate.py. This file
   is a self-contained proof. No import from the rational version occurs. -/
open Lean.Grind
namespace FieldEffect

variable {K : Type} [Field K]
private theorem addL (x : K) : 0 + x = x := by grind
private theorem mulL (x : K) : 1 * x = x := by grind


-- Effect
section

abbrev Edges (V K : Type) := V → V → K

variable {V : Type}

def Acyclic (B : Edges V K) (r : V → Nat) : Prop :=
  ∀ ⦃i j⦄, B i j ≠ 0 → r i < r j

def Visible (B : Edges V K) (T : V → Prop) : Nat → V → Prop
  | 0, _ => False
  | k+1, j => T j ∨ ∃ y, B j y ≠ 0 ∧ Visible B T k y

def Same (B C : Edges V K) (T : V → Prop) (k : Nat) : Prop :=
  (∀ j, Visible B T k j ↔ Visible C T k j) ∧
  (∀ j, Visible B T k j → ∀ i, B i j = C i j)

def cut (B : Edges V K) : List V → Edges V K
  | [] => B
  | a :: l => fun i j => cut B l i j - cut B l i a * cut B l a j

def Tests (B C : Edges V K) (T : V → Prop) (k : Nat) : Prop :=
  ∀ (l : List V) (i t : V), T t → l.length < k → l.Nodup →
    i ∉ l → t ∉ l → i ≠ t → cut B l i t = cut C l i t

end

-- Recover
section

variable {V : Type} {B C : Edges V K} {T : V → Prop} {r s : V → Nat} {k : Nat}

/-- Blocking vertices cannot introduce an arrow against the topological order. -/
theorem cut_acyclic (h : Acyclic B r) (l : List V) : Acyclic (cut B l) r := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    intro i j hn
    rw [cut] at hn
    by_cases e : cut B l i j = 0
    · have p : cut B l i a ≠ 0 := by intro f; simp [e, f, Semiring.zero_mul] at hn; exact hn (by grind)
      have q : cut B l a j ≠ 0 := by intro f; simp [e, f, Semiring.mul_zero] at hn; exact hn (by grind)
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
    simp only [cut, e, Semiring.mul_zero, f]
    grind

theorem Tests.weaken (h : Tests B C T k) {d : Nat} (e : d ≤ k) : Tests B C T d :=
  fun l i t ht hl => h l i t ht (Nat.lt_of_lt_of_le hl e)

theorem Tests.flip (h : Tests B C T k) : Tests C B T k :=
  fun l i t ht hl nd hi htl hit => (h l i t ht hl nd hi htl hit).symm

/-- An observable target or a nonzero experiment separating this column.
    Both orders can differ. Only the selected downstream probes need be later. -/
def Probe (B : Edges V K) (T : V → Prop) (r s : V → Nat) (k : Nat) (j : V) : Prop :=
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
      simp only [List.mem_cons, _root_.not_or] at nj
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
          (Field.of_mul_eq_zero hz).elim e hcut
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
  simp only [List.mem_cons, _root_.not_or] at nj hmem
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

end

-- Criterion
section

variable {V : Type} {B C : Edges V K} {T : V → Prop} {r s : V → Nat} {k : Nat}

def total (l : List V) (f : V → K) : K :=
  match l with
  | [] => 0
  | a :: xs => f a + total xs f

theorem total_eq {l : List V} {f g : V → K} (e : ∀ a ∈ l, f a = g a) :
    total l f = total l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [total, e x List.mem_cons_self]
    rw [ih (fun a h => e a (List.mem_cons_of_mem _ h))]

theorem total_submul (l : List V) (f g h : V → K) (c : K) :
    total l (fun j => (f j - c * g j) * h j) =
      total l (fun j => f j * h j) - c * total l (fun j => g j * h j) := by
  induction l with
  | nil => simp only [total]; grind
  | cons a l ih => simp only [total, ih]; grind

/-- A rank-one cut recursion is also the solution of a triangular system.
    The sum can include the output itself since the diagonal of B vanishes. -/
theorem cut_identity (h : Acyclic B r) (l : List V) (i t : V) :
    cut B l i t + total l (fun j => cut B l i j * B j t) = B i t := by
  induction l generalizing i with
  | nil => simp only [cut, total, Semiring.add_zero]
  | cons a l ih =>
    have z : cut B l a a = 0 := back_zero (cut_acyclic h l) (Nat.le_refl _)
    have x := ih i
    have y := ih a
    have e := total_submul l (cut B l i) (cut B l a) (fun j => B j t) (cut B l i a)
    simp only [cut, total]
    rw [e, z]
    grind

/-- A pin at a or later cannot change the incoming column of a. -/
theorem erase_late [DecidableEq V] (h : Acyclic B r) (l : List V) (a i t : V)
    (le : r t ≤ r a) : cut B l i t = cut B (l.erase a) i t := by
  induction l generalizing i t with
  | nil => rfl
  | cons j l ih =>
    by_cases e : j = a
    · subst j
      have p := back_zero (cut_acyclic h l) le
      rw [List.erase_cons_head]
      simp only [cut, p]
      grind
    · rw [List.erase_cons_tail (by simpa using e)]
      simp only [cut]
      rw [ih i t le, ih j t le]
      by_cases e' : cut B (l.erase a) j t = 0
      · simp only [e', Semiring.mul_zero]
      · rw [ih i j (Nat.le_trans (Nat.le_of_lt (cut_acyclic h _ e')) le)]

theorem visible_mono {t : V} {d : Nat} (hd : Visible B T d t) (le : d ≤ k) :
    Visible B T k t := by
  induction d generalizing k t with
  | zero => exact False.elim hd
  | succ d ih =>
    cases k with
    | zero => omega
    | succ k =>
      rcases hd with h | ⟨a,e,ha⟩
      · exact Or.inl h
      · exact Or.inr ⟨a,e,ih ha (by omega)⟩

theorem cut_visible (h : Acyclic B r) (g : Acyclic C s)
    (same : Same B C T k)
    (m : Nat) (l : List V) (i t : V) {d : Nat}
    (hd : Visible B T d t) (hlen : l.length ≤ m) (budget : d + m ≤ k) :
    cut B l i t = cut C l i t := by
  classical
  induction m generalizing d l t with
  | zero =>
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst l
    exact same.2 t (visible_mono hd (by omega)) i
  | succ m ih =>
    have col := same.2 t (visible_mono hd (by omega))
    have e : total l (fun j => cut B l i j * B j t) =
        total l (fun j => cut C l i j * C j t) := by
      apply total_eq
      intro j hj
      simp only [← col j]
      by_cases nz : B j t = 0
      · simp only [nz, Semiring.mul_zero]
      · have hnext : Visible B T (d+1) j := Or.inr ⟨t,nz,hd⟩
        have hshort : (l.erase j).length ≤ m := by rw [List.length_erase_of_mem hj]; omega
        rw [erase_late h l j i j (Nat.le_refl _),
          erase_late g l j i j (Nat.le_refl _), ih _ j hnext hshort (by omega)]
    have x := cut_identity h l i t
    have y := cut_identity g l i t
    rw [e, col i, ← y] at x
    grind

theorem sufficient (h : Acyclic B r) (g : Acyclic C s)
    (same : Same B C T k) : Tests B C T k := by
  intro l i t ht hl _ _ _ _
  have v : Visible B T 1 t := Or.inl ht
  exact cut_visible h g same l.length l i t v (Nat.le_refl _) (by omega)

theorem exact_criterion (h : Acyclic B r) (g : Acyclic C s) :
    Tests B C T k ↔ Same B C T k :=
  ⟨necessary h g, sufficient h g⟩

#print axioms exact_criterion

end

-- Observe
section

variable {V : Type} {B C : Edges V K} {T : V → Prop} {r s : V → Nat} {k : Nat}

theorem erase_early [DecidableEq V] (h : Acyclic B r) (l : List V) (a i t : V)
    (le : r a ≤ r i) : cut B l i t = cut B (l.erase a) i t := by
  induction l generalizing i t with
  | nil => rfl
  | cons j l ih =>
    by_cases e : j = a
    · subst j
      have p := back_zero (cut_acyclic h l) le
      rw [List.erase_cons_head]
      simp only [cut, p]
      grind
    · rw [List.erase_cons_tail (by simpa using e)]
      simp only [cut]
      rw [ih i t le, ih i j le]
      by_cases e' : cut B (l.erase a) i j = 0
      · simp only [e', Semiring.zero_mul]
      · rw [ih j t (Nat.le_trans le (Nat.le_of_lt (cut_acyclic h _ e')))]

theorem total_zero {l : List V} {f : V → K} (h : ∀ a ∈ l, f a = 0) :
    total l f = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [total, h x List.mem_cons_self, addL]
    exact ih (fun a hx => h a (List.mem_cons_of_mem _ hx))

variable [DecidableEq V]

/-- The change at t given all simultaneous assignments u on distinct fields l. -/
def answer (B : Edges V K) (l : List V) (u : V → K) (t : V) :=
  if t ∈ l then u t else total l (fun i => u i * cut B l i t)

def Observed (B C : Edges V K) (T : V → Prop) (k : Nat) : Prop :=
  ∀ (l : List V), l.length ≤ k → l.Nodup → ∀ (u : V → K) (t : V),
    T t → answer B l u t = answer C l u t

def pulse (i : V) (x : V) : K := if i = x then 1 else 0

theorem single_response (h : Acyclic B r) (i t : V) (l : List V)
    (ni : i ∉ l) (nt : t ∉ l) (ne : i ≠ t) :
    answer B (i::l) (pulse i) t = cut B l i t := by
  have z : total l (fun j => pulse i j * cut B (i :: l) j t) = 0 := by
    apply total_zero
    intro a ha
    have ha' : i ≠ a := fun e => ni (e.symm ▸ ha)
    simp only [pulse, ite_eq_right ha', Semiring.zero_mul]
  have diag := back_zero (cut_acyclic h l) (Nat.le_refl (r i))
  have drop : cut B (i::l) i t = cut B l i t := by simp only [cut, diag]; grind
  rw [answer, ite_eq_right (by simp [Ne.symm ne, nt]), total, z, Semiring.add_zero, drop]
  simp [pulse, mulL]

theorem response_criterion (h : Acyclic B r) (g : Acyclic C s) :
    Observed B C T k ↔ Same B C T k := by
  constructor
  · intro all
    apply necessary h g
    intro l i t ht hl hn hi htl hit
    have e := all (i::l) (by simp; omega) (List.nodup_cons.mpr ⟨hi,hn⟩) (pulse i) t ht
    rwa [single_response h i t l hi htl hit, single_response g i t l hi htl hit] at e
  · intro same l hl _ u t ht
    unfold answer
    split
    · rfl
    · apply total_eq
      intro i hi
      have short : 1 + (l.erase i).length ≤ k := by
        have := List.length_pos_of_mem hi
        rw [List.length_erase_of_mem hi]
        omega
      have v : Visible B T 1 t := Or.inl ht
      rw [erase_early h l i i t (Nat.le_refl _), erase_early g l i i t (Nat.le_refl _)]
      rw [cut_visible h g same _ _ _ t v (Nat.le_refl _) short]

#print axioms response_criterion

end

-- Direct
section

variable {V : Type} [DecidableEq V] {A B : Edges V K} {r : V → Nat}

open Classical in
/-- Direct coefficients A induce the strict part B of the total-effect matrix.
    Contributions with a zero last edge are skipped to justify termination. -/
noncomputable def induced (A : Edges V K) (r : V → Nat) (h : Acyclic A r)
    (vs : List V) (i t : V) : K :=
  total vs fun x => if _hx : A x t ≠ 0 then
    (pulse i x + induced A r h vs i x) * A x t else 0
termination_by r t
decreasing_by exact h _hx

def Expands (vs : List V) (A B : Edges V K) : Prop :=
  ∀ i t, B i t = total vs (fun x => (pulse i x + B i x) * A x t)

theorem induced_eq (h : Acyclic A r) (vs : List V) :
    Expands vs A (induced A r h vs) := by
  intro i t
  rw [induced]
  apply total_eq
  intro x _
  split
  · rfl
  · next hn => rw [Classical.byContradiction hn, Semiring.mul_zero]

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
    · rw [e, Semiring.mul_zero]
    have lt := h e
    have z : induced A r h vs i x = 0 := by
      apply Classical.byContradiction
      intro nonzero
      exact ge (Nat.lt_trans (ih x lt nonzero) lt)
    have ne : i ≠ x := by intro f; subst x; exact ge lt
    simp only [z, pulse, ite_eq_right ne, Semiring.add_zero, Semiring.zero_mul]

/-- Contribution to a node x from a unit assigned at i, pins l. -/
def gain (B : Edges V K) (l : List V) (i x : V) : K :=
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

end

-- Structural
section

variable {V : Type}

theorem total_add (l : List V) (f g : V → K) :
    total l (fun i => f i + g i) = total l f + total l g := by
  induction l with
  | nil => simp only [total, Semiring.add_zero]
  | cons a l ih => simp only [total, ih]; grind

theorem total_mul_left (l : List V) (c : K) (f : V → K) :
    total l (fun i => c * f i) = c * total l f := by
  induction l with
  | nil => simp only [total, Semiring.mul_zero]
  | cons a l ih => simp only [total, ih, Semiring.left_distrib]

theorem total_mul_right (l : List V) (c : K) (f : V → K) :
    total l (fun i => f i * c) = total l f * c := by
  induction l with
  | nil => simp only [total, Semiring.zero_mul]
  | cons a l ih => simp only [total, ih, Semiring.right_distrib]

theorem total_comm (l vs : List V) (f : V → V → K) :
    total l (fun i => total vs (f i)) =
      total vs (fun x => total l (fun i => f i x)) := by
  induction l with
  | nil =>
    simp only [total]
    exact (total_zero (fun _ _ => rfl)).symm
  | cons a l ih =>
    simp only [total, ih]
    exact (total_add _ (f a) (fun x => total l (fun i => f i x))).symm

variable [DecidableEq V] {A B C D : Edges V K} {r s : V → Nat} {T : V → Prop} {k : Nat}

theorem total_pulse (l : List V) (u : V → K) (t : V) (hl : l.Nodup) (ht : t ∈ l) :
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
        simp [pulse, ne, Semiring.mul_zero]
      rw [z]
      simp [pulse, Semiring.mul_one, Semiring.add_zero]
    · have m := (List.mem_cons.mp ht).resolve_left (Ne.symm e)
      rw [ih nd m]
      simp [pulse, e, Semiring.mul_zero, addL]

theorem answer_gain (B : Edges V K) (l : List V) (u : V → K) (t : V)
    (hl : l.Nodup) :
    answer B l u t = total l (fun i => u i * gain B l i t) := by
  unfold answer
  split
  · next ht =>
    simp only [gain, ht, ite_true, Semiring.add_zero]
    exact (total_pulse _ _ _ hl ht).symm
  · next nt =>
    apply total_eq
    intro i hi
    have ne : i ≠ t := by intro ex; subst i; exact nt hi
    simp [gain, pulse, nt, ne, addL]

/-- Forced fields receive the prescribed shifts. All others recompute from
    the direct parents. This definition uses no total effects or cut operator. -/
def Solves (vs : List V) (A : Edges V K) (l : List V) (u y : V → K) : Prop :=
  ∀ t, y t = if t ∈ l then u t else total vs (fun x => y x * A x t)

theorem answer_solves (h : Acyclic B r) {vs : List V} (e : Expands vs A B)
    (l : List V) (u : V → K) (hl : l.Nodup) : Solves vs A l u (answer B l u) := by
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
        exact (Semiring.mul_assoc _ _ _).symm
      _ = total vs (fun x => total l (fun i => u i * gain B l i x * A x t)) :=
        total_comm l vs (fun i x => u i * gain B l i x * A x t)
      _ = _ := by
        apply total_eq
        intro x _
        rw [answer_gain B l u x hl]
        exact total_mul_right _ _ (fun i => u i * gain B l i x)

theorem unique_solution (h : Acyclic A r) {vs l : List V} {u y z : V → K}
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
      · simp only [e, Semiring.mul_zero]
      · rw [ih x (h e)]

/-- Agreement in the original simultaneous linear equations, with independent
    topological orders and the same list of fields. No structural assumption
    on T (it may include internal nodes). -/
def DirectAgreement (vs : List V) (A D : Edges V K) (T : V → Prop) (k : Nat) : Prop :=
  ∀ (l : List V), l.length ≤ k → l.Nodup → ∀ (u y z : V → K),
    Solves vs A l u y → Solves vs D l u z → ∀ t, T t → y t = z t

theorem solution_exists (vs : List V) (h : Acyclic A r)
    (l : List V) (u : V → K) (hl : l.Nodup) :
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

end

-- Realize
section

variable {V : Type} {A B C : Edges V K} {r : V → Nat}

private theorem total_submul_right (l : List V) (f g h : V → K) (c : K) :
    total l (fun j => h j * (f j - g j * c)) =
      total l (fun j => h j * f j) - total l (fun j => h j * g j) * c := by
  induction l with
  | nil => simp only [total]; grind
  | cons a l ih => simp only [total, ih]; grind

theorem cut_right (h : Acyclic B r) (l : List V) (i t : V) :
    cut B l i t + total l (fun j => B i j * cut B l j t) = B i t := by
  induction l generalizing t with
  | nil => simp only [cut, total, Semiring.add_zero]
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
    · subst x; exact CommSemiring.mul_comm _ _
    · simp [pulse, e, Ne.symm e, Semiring.zero_mul, Semiring.mul_zero]
  simp only [Semiring.right_distrib]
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
    · rw [e, Semiring.mul_zero, Semiring.mul_zero]
    · rw [ih x (h e)]

/-- Every ranked strict total-effect matrix is realized by a direct
    coefficient matrix on the same fields and with the same rank. -/
theorem induced_cut (h : Acyclic B r) (vs : List V) (hn : vs.Nodup)
    (cover : ∀ x, x ∈ vs) :
    induced (cut B vs) r (cut_acyclic h vs) vs = B :=
  expansion_unique (cut_acyclic h vs) (induced_eq _ _) (realize h vs hn cover)

#print axioms induced_cut

end

end FieldEffect
