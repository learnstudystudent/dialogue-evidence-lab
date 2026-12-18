import SixSpec
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Soundness of finite integral certificates for arbitrary ordered-field transports. -/
namespace SixGame

open Finset
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {g : Instance} {c : Cert} {x y i j u w : ℕ} {xs : List ℕ}

abbrev Table (R : Type) := ℕ → ℕ → R

structure Valid (g : Instance) (W : Table R) : Prop where
  nonneg : ∀ i ∈ range 6, ∀ j ∈ range 6, 0 ≤ W i j
  shape : ∀ i ∈ range 6, ∀ j ∈ range 6, permitted g i j = false → W i j = 0
  rows : ∀ i ∈ range 6, ∑ j ∈ range 6, W i j = ↑(mass g.starts i)
  cols : ∀ j ∈ range 6, ∑ i ∈ range 6, W i j = ↑(mass g.ends j)

def liftTable (w : ℕ) : Table R := fun i j => ↑(entry w i j)

def dot (W : Table R) (f : ℕ → ℕ → ℤ) : R :=
  ∑ i ∈ range 6, ∑ j ∈ range 6, W i j * ↑(f i j)

def val (W : Table R) (y : ℕ) : R := dot W (hit y)

def loss (W : Table R) (y x : ℕ) : R := dot W (diff y x)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem score_loss (W : Table R) (y x : ℕ) :
    loss W y x = val W y - val W x := by
  simp only [val,loss,dot,diff,Int.cast_sub,mul_sub,Finset.sum_sub_distrib]

theorem each6_ok {p : ℕ → Bool} (h : each6 p = true) (hi : i ∈ range 6) : p i = true := by
  simp only [each6,Bool.and_eq_true] at h
  rw [mem_range] at hi
  have he : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> tauto

theorem sum6_int (f : ℕ → ℤ) : sum6 f = ∑ i ∈ range 6, f i := by
  simp only [sum6,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sum6_nat_cast (f : ℕ → ℕ) :
    (↑(sum6 f) : R) = ∑ i ∈ range 6, (↑(f i) : R) := by
  simp only [sum6,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.cast_add]

theorem lift_valid (hl : legal g w = true) : Valid g (liftTable (R := R) w) := by
  have h (i : ℕ) (hi : i ∈ range 6) := each6_ok hl hi
  constructor
  · intro i hi j hj
    exact Nat.cast_nonneg _
  · intro i hi j hj hjj
    have hp := each6_ok (Bool.and_eq_true _ _ |>.mp (h i hi)).2 hj
    simp only [hjj,Bool.false_or,decide_eq_true_eq] at hp
    simp [liftTable,hp]
  · intro i hi
    have he := h i hi
    simp only [Bool.and_eq_true,decide_eq_true_eq] at he
    exact (sum6_nat_cast _).symm.trans (congrArg Nat.cast he.1.1)
  · intro j hj
    have he := h j hj
    simp only [Bool.and_eq_true,decide_eq_true_eq] at he
    exact (sum6_nat_cast _).symm.trans (congrArg Nat.cast he.1.2)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem lift_pay (w y x : ℕ) : (↑(pay w y x) : R) = loss (liftTable w) y x := by
  simp only [pay,sum6_int,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.ofNat_eq_natCast,
    loss,dot,liftTable]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem lifted_bundle (W : Table R) (y : ℕ) (xs : List ℕ) :
    dot W (bundle xs y) = (xs.map (loss W y)).sum := by
  induction xs with
  | nil => simp [dot,bundle]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    simp only [dot,bundle,List.map_cons,List.sum_cons,Int.cast_add,mul_add,
      Finset.sum_add_distrib,loss]

theorem transport_bound {W : Table R} (hw : Valid g W) {f : ℕ → ℕ → ℤ}
    (hu : dualOk g f u = true) : dot W f ≤ ↑(charge g u) := by
  calc
    _ ≤ ∑ i ∈ range 6, ∑ j ∈ range 6, W i j * (↑(price u i) + (↑(price u (6+j)) : R)) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      cases he : permitted g i j with
      | false => rw [hw.shape i hi j hj he,zero_mul,zero_mul]
      | true =>
        have hp := each6_ok (each6_ok hu hi) hj
        simp only [he,Bool.not_true,Bool.false_or,decide_eq_true_eq] at hp
        rw [← Int.cast_add]
        exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr hp) (hw.nonneg i hi j hj)
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib,charge,sum6_int,Int.cast_add,Int.cast_sum,
        Int.cast_mul,Int.ofNat_eq_natCast,Int.cast_natCast]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.sum_mul,hw.rows i hi]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.sum_mul,hw.cols j hj]

theorem verified_header (h : checked g c = true) :
    0 < c.q ∧ c.a.length = c.q ∧ c.b.length = c.q+1 ∧
    c.base.length = c.q ∧ c.wall.length = c.q ∧
    (∀ x ∈ c.a, allowed g x = true) ∧ (∀ x ∈ c.b, allowed g x = true) ∧
    (∀ r ∈ c.base, allowed g r.1 = true ∧ legal g r.2 = true) ∧
    (∀ r ∈ c.wall, allowed g r.1 = true ∧ legal g r.2 = true) ∧ allowed g c.rival = true := by
  have hv := ((Bool.and_eq_true _ _).mp h).1
  simpa only [header,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc] using hv

theorem verified_at (h : checked g c = true) (hx : allowed g x = true) :
    upper g c x = true ∧ lower g c x = true := by
  have hv := ((Bool.and_eq_true _ _).mp h).2
  have hi : x < 64 := (show x < 64 ∧ size x ≤ g.count from of_decide_eq_true hx).1
  have ht := List.all_eq_true.mp hv x (List.mem_range.mpr hi)
  simpa only [test,hx,Bool.not_true,Bool.false_or,Bool.and_eq_true] using ht

theorem verified_upper (h : checked g c = true) (hy : allowed g y = true) :
    dualOk g (bundle c.a y) (c.one y) = true ∧ charge g (c.one y) ≤ ↑c.q - 1 ∧
    (∀ x ∈ c.a, dualOk g (diff y x) (c.sep y x) = true) ∧
    (∀ x ∈ c.b, dualOk g (diff y x) (c.sep y x) = true) ∧
    costOf g c y c.a ≤ ↑c.q ∧ costOf g c y c.b ≤ ↑c.q := by
  simpa only [upper,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc,
    Int.ofNat_eq_natCast] using (verified_at h hy).1

theorem verified_lower (h : checked g c = true) (hx : allowed g x = true) :
    legal g (c.plan x) = true ∧ ↑c.q - 1 ≤ total c.base x ∧
      ↑c.q ≤ total c.wall x + pay (c.plan x) c.rival x := by
  simpa only [lower,Bool.and_eq_true,decide_eq_true_eq,and_assoc,
    Int.ofNat_eq_natCast] using (verified_at h hx).2

/-- An aggregate row bound for one real table chosen before the sampled action. -/
theorem common_price (h : checked g c = true) (hy : allowed g y = true)
    {W : Table R} (hw : Valid g W) :
    (c.a.map (loss W y)).sum ≤ (↑c.q : R)-1 := by
  obtain ⟨hu,hc,_⟩ := verified_upper h hy
  rw [← lifted_bundle]
  apply (transport_bound hw hu).trans
  simpa only [Int.cast_sub,Int.cast_one,Int.cast_natCast] using (Int.cast_le (R := R)).mpr hc

/-- A separate transport price bounds each action, including against different real tables. -/
theorem separate_price {P : ℕ → Table R}
    (hp : ∀ x, allowed g x = true → Valid g (P x))
    (hx : ∀ x ∈ xs, allowed g x = true)
    (hu : ∀ x ∈ xs, dualOk g (diff y x) (c.sep y x) = true) :
    (xs.map (fun x => loss (P x) y x)).sum ≤ (↑(costOf g c y xs) : R) := by
  induction xs with
  | nil => simp [costOf]
  | cons x xs ih =>
    have h0 := transport_bound (hp x (hx x (by simp))) (hu x (by simp))
    have h1 := ih (fun z hz => hx z (by simp [hz])) (fun z hz => hu z (by simp [hz]))
    simp only [costOf,List.map_cons,List.sum_cons,Int.cast_add] at h1 ⊢
    exact add_le_add h0 h1

theorem separate_prices (h : checked g c = true) (hy : allowed g y = true)
    {P : ℕ → Table R} (hp : ∀ x, allowed g x = true → Valid g (P x)) :
    (c.a.map (fun x => loss (P x) y x)).sum ≤ (↑c.q : R) ∧
    (c.b.map (fun x => loss (P x) y x)).sum ≤ (↑c.q : R) := by
  obtain ⟨_,_,_,_,_,ha,hb,_⟩ := verified_header h
  obtain ⟨_,_,h1,h2,h3,h4⟩ := verified_upper h hy
  constructor
  · apply (separate_price hp ha h1).trans
    simpa only [Int.cast_natCast] using (Int.cast_le (R := R)).mpr h3
  · apply (separate_price hp hb h2).trans
    simpa only [Int.cast_natCast] using (Int.cast_le (R := R)).mpr h4

def rewards (rows : List (ℕ × ℕ)) (x : ℕ) : R :=
  (rows.map fun r => loss (liftTable (R := R) r.2) r.1 x).sum

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem total_eq (rows : List (ℕ × ℕ)) (x : ℕ) : (↑(total rows x) : R) = rewards rows x := by
  induction rows with
  | nil => simp [total,rewards]
  | cons r rows ih =>
    simp only [total,rewards,List.map_cons,List.sum_cons,Int.cast_add,lift_pay] at ih ⊢
    rw [ih]

theorem base_row (h : checked g c = true) (hx : allowed g x = true) :
    (↑c.q : R)-1 ≤ rewards c.base x := by
  have h0 := (Int.cast_le (R := R)).mpr (verified_lower h hx).2.1
  simpa only [Int.cast_sub,Int.cast_one,Int.cast_natCast,total_eq] using h0

theorem wall_row (h : checked g c = true) (hx : allowed g x = true) :
    (↑c.q : R) ≤ rewards c.wall x + loss (liftTable (c.plan x)) c.rival x := by
  have h0 := (Int.cast_le (R := R)).mpr (verified_lower h hx).2.2
  simpa only [Int.cast_add,Int.cast_natCast,total_eq,lift_pay] using h0

#print axioms score_loss
#print axioms each6_ok
#print axioms sum6_int
#print axioms sum6_nat_cast
#print axioms lift_valid
#print axioms lift_pay
#print axioms lifted_bundle
#print axioms transport_bound
#print axioms verified_header
#print axioms verified_at
#print axioms verified_upper
#print axioms verified_lower
#print axioms common_price
#print axioms separate_price
#print axioms separate_prices
#print axioms total_eq
#print axioms base_row
#print axioms wall_row

end SixGame
