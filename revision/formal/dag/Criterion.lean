import Recover

namespace Effect

variable {V : Type} {B C : Edges V} {T : V → Prop} {r s : V → Nat} {k : Nat}

def total (l : List V) (f : V → Rat) : Rat :=
  match l with
  | [] => 0
  | a :: xs => f a + total xs f

theorem total_eq {l : List V} {f g : V → Rat} (e : ∀ a ∈ l, f a = g a) :
    total l f = total l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [total, e x List.mem_cons_self]
    rw [ih (fun a h => e a (List.mem_cons_of_mem _ h))]

theorem total_submul (l : List V) (f g h : V → Rat) (c : Rat) :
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
  | nil => simp only [cut, total, Rat.add_zero]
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
      · simp only [e', Rat.mul_zero]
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
      · simp only [nz, Rat.mul_zero]
      · have hnext : Visible B T (d+1) j := Or.inr ⟨t,nz,hd⟩
        have hshort : (l.erase j).length ≤ m := by rw [List.length_erase_of_mem hj]; omega
        rw [erase_late h l j i j (Nat.le_refl _),
          erase_late g l j i j (Nat.le_refl _), ih _ j hnext hshort (by omega)]
    have x := cut_identity h l i t
    have y := cut_identity g l i t
    rw [e, col i, ← y] at x
    exact Rat.add_right_cancel _ x

theorem sufficient (h : Acyclic B r) (g : Acyclic C s)
    (same : Same B C T k) : Tests B C T k := by
  intro l i t ht hl _ _ _ _
  have v : Visible B T 1 t := Or.inl ht
  exact cut_visible h g same l.length l i t v (Nat.le_refl _) (by omega)

theorem exact_criterion (h : Acyclic B r) (g : Acyclic C s) :
    Tests B C T k ↔ Same B C T k :=
  ⟨necessary h g, sufficient h g⟩

#print axioms exact_criterion

end Effect
