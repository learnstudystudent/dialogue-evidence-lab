import Packing
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Width-three evidence, hidden randomization, and two response oracles.
The attacker knows the lottery, never its draw. One compatible table
attains an entire row of the pure payoff matrix. -/

namespace HiddenDraw

open Finset IsolatedGain Packing
open scoped Classical

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {M W : Weights R} {X Y Z : Set ℤ} {n m : ℕ}
variable {K : Finset (Set ℤ)} {v : R}

structure Lottery (R : Type*) [CommRing R] [LinearOrder R] where
  support : Finset (Set ℤ)
  weight : Set ℤ → R
  nonneg : ∀ X ∈ support, 0 ≤ weight X
  norm : ∑ X ∈ support, weight X = 1

variable (π σ : Lottery R)

noncomputable def avg (π : Lottery R) (f : Set ℤ → R) : R :=
  ∑ X ∈ π.support, π.weight X * f X

omit [IsStrictOrderedRing R] in
theorem avg_const (a : R) : avg π (fun _ => a) = a := by
  rw [avg,← sum_mul,π.norm,one_mul]

omit [IsStrictOrderedRing R] in
theorem avg_add (f g : Set ℤ → R) :
    avg π (fun X => f X + g X) = avg π f + avg π g := by
  simp only [avg,mul_add,sum_add_distrib]

omit [IsStrictOrderedRing R] in
theorem avg_sub (f g : Set ℤ → R) :
    avg π (fun X => f X - g X) = avg π f - avg π g := by
  simp only [avg,mul_sub,sum_sub_distrib]

omit [IsStrictOrderedRing R] in
theorem avg_factor (f : Set ℤ → R) (a : R) :
    avg π (fun X => a * f X) = a * avg π f := by
  rw [avg,avg,mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [IsStrictOrderedRing R] in
theorem avg_sum (n : ℕ) (f : Set ℤ → ℕ → R) :
    avg π (fun X => ∑ t ∈ range n, f X t) =
      ∑ t ∈ range n, avg π (fun X => f X t) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

omit [IsStrictOrderedRing R] in
theorem avg_swap (f : Set ℤ → Set ℤ → R) :
    avg σ (fun Y => avg π (f Y)) = avg π (fun X => avg σ (fun Y => f Y X)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_le {f g : Set ℤ → R} (h : ∀ X ∈ π.support, f X ≤ g X) :
    avg π f ≤ avg π g :=
  Finset.sum_le_sum fun X hX => mul_le_mul_of_nonneg_left (h X hX) (π.nonneg X hX)

theorem avg_upper {f : Set ℤ → R} (h : ∀ X ∈ π.support, f X ≤ v) :
    avg π f ≤ v :=
  (avg_le π (g := fun _ => v) h).trans_eq (avg_const π v)

theorem avg_lower {f : Set ℤ → R} (h : ∀ X ∈ π.support, v ≤ f X) :
    v ≤ avg π f :=
  (avg_const π v).symm.trans_le (avg_le π (f := fun _ => v) h)

noncomputable def cap (M : Weights R) (i : ℤ) : R :=
  min (M.pair (i-1)) (M.pair i)

noncomputable def iso (X : Set ℤ) (i : ℤ) : R :=
  if Isolated X i then 1 else 0

noncomputable def prob (π : Lottery R) (i : ℤ) : R :=
  avg π (fun X => iso X i)

theorem prob_bounds (i : ℤ) : 0 ≤ prob π i ∧ prob π i ≤ 1 := by
  unfold prob
  constructor
  · apply avg_lower
    intro X _
    unfold iso
    split <;> simp
  · apply avg_upper
    intro X _
    unfold iso
    split <;> simp

omit [IsStrictOrderedRing R] in
theorem cap_nonneg (hn : Nonneg M) (i : ℤ) : 0 ≤ cap M i :=
  le_min (hn _).2.1 (hn _).2.1

omit [IsStrictOrderedRing R] in
theorem cap_interior (hn : Nonneg M) (hm : Inside n M) : Interior n (cap M) := by
  intro i hi
  apply le_antisymm _ (cap_nonneg hn i)
  rcases hi with h|h
  · exact (min_le_left _ _).trans (hm.pair (i-1) (by omega)).le
  · exact (min_le_right _ _).trans (hm.pair i (by omega)).le

noncomputable def pure (n : ℕ) (M : Weights R) (Y X : Set ℤ) : R :=
  gap n M Y X + envelope n M.pair Y X

noncomputable def shared (M : Weights R) (Y : Set ℤ) : Weights R :=
  update M (best M.pair Y ∅)

theorem shared_compatible (hn : Nonneg M) (hm : Inside n M) (Y : Set ℤ) :
    Compatible n M (shared M Y) :=
  update_compatible hn hm (best_feasible (fun i => (hn i).2.1) Y ∅)

omit [IsStrictOrderedRing R] in
theorem shared_local (M : Weights R) (Y X : Set ℤ) (i : ℤ) :
    gain (best M.pair Y ∅) Y i - gain (best M.pair Y ∅) X i =
    best M.pair Y X i := by
  have hempty : ¬ Isolated ∅ i := fun h => h.1
  by_cases hy : Isolated Y i <;> by_cases hx : Isolated X i <;>
    simp [gain,best,Advantage,hx,hy,hempty]

/-- A single table depends on Y alone and simultaneously attains every column. -/
theorem shared_row (hn : Nonneg M) (hm : Inside n M) (Y X : Set ℤ) :
    gap n (shared M Y) Y X = pure n M Y X := by
  unfold shared pure
  rw [gap_change hm (best_feasible (fun i => (hn i).2.1) Y ∅)]
  simp only [changeGap,shared_local,envelope]

theorem expected_row (hn : Nonneg M) (hm : Inside n M) (hc : Canonical M) (Y : Set ℤ) :
    (∀ W, Compatible n M W → avg π (gap n W Y) ≤ avg π (pure n M Y)) ∧
    Compatible n M (shared M Y) ∧
    avg π (gap n (shared M Y) Y) = avg π (pure n M Y) := by
  refine ⟨fun W hw => avg_le π fun X _ => (gap_bounds hm hc hw Y X).2,
    shared_compatible hn hm Y,?_⟩
  exact congrArg (avg π) (funext (shared_row hn hm Y))

/-- The adversary adds a bonus only for isolated positions it might gain. -/
noncomputable def attackBonus (π : Lottery R) (M : Weights R) (i : ℤ) : R :=
  cap M i * (1 - prob π i)

noncomputable def attack (π : Lottery R) (M : Weights R) : Weights R :=
  update M (attackBonus π M)

omit [IsStrictOrderedRing R] in
theorem attack_interior (hn : Nonneg M) (hm : Inside n M) :
    Interior n (attackBonus π M) := by
  intro i hi
  rw [attackBonus,cap_interior hn hm i hi,zero_mul]

theorem attack_nonneg (hn : Nonneg M) (i : ℤ) : 0 ≤ attackBonus π M i :=
  mul_nonneg (cap_nonneg hn i) (sub_nonneg.mpr (prob_bounds π i).2)

omit [IsStrictOrderedRing R] in
theorem row_term (M : Weights R) (Y : Set ℤ) (i : ℤ) :
    avg π (fun X => best M.pair Y X i) = gain (attackBonus π M) Y i := by
  by_cases hy : Isolated Y i
  · have he (X : Set ℤ) : best M.pair Y X i = cap M i * (1 - iso X i) := by
      by_cases hx : Isolated X i <;> simp [best,Advantage,cap,iso,hx,hy]
    simp only [he,avg_factor,avg_sub,avg_const,gain,hy,ite_true,attackBonus,prob]
  · simp only [gain,best,Advantage,hy,false_and,ite_false,avg_const]

/- Pure rows against a randomized defender are priced with ONE signed table. -/
omit [IsStrictOrderedRing R] in
theorem row_price (hn : Nonneg M) (hm : Inside n M) (Y : Set ℤ) :
    avg π (pure n M Y) = score n (attack π M) Y - avg π (score n M) := by
  change avg π (fun X => (score n M Y - score n M X) +
    ∑ t ∈ range n, best M.pair Y X t) = _
  rw [avg_add,avg_sub,avg_const,avg_sum,attack,signed_score M (attack_interior π hn hm)]
  simp only [row_term]
  ring

theorem attack_prefix_nonneg (hn : Nonneg M) (hm : Inside n M) (hle : m ≤ n)
    (Y : Set ℤ) : 0 ≤ prefixScore m (attack π M) Y :=
  signed_prefix_nonneg hn hm (attack_interior π hn hm) (attack_nonneg π hn) hle Y

/-- Simultaneous upper bound and attained exact value using the terminal DP layer. -/
theorem packed_attack (hn : Nonneg M) (hm : Inside n M) (hc : Canonical M)
    (c : ℕ → ℕ) (k b : ℕ) :
    ∃ Y, Admissible n c k b Y ∧ (∀ i ∈ Y, i < (n : ℤ)) ∧
      observed n (attack π M) c Y ∈ layer (attack π M) c k b n ∧
      (∀ V, Admissible n c k b V → ∀ W, Compatible n M W →
        avg π (gap n W V) ≤ score n (attack π M) Y - avg π (score n M)) ∧
      Compatible n M (shared M Y) ∧
      avg π (gap n (shared M Y) Y) = score n (attack π M) Y - avg π (score n M) := by
  have hi : Inside n (attack π M) := signed_inside hm (attack_interior π hn hm)
  obtain ⟨Y,hy,hdoc,hmem,hmax⟩ := packed_max hi c k b
  refine ⟨Y,hy,hdoc,hmem,?_,shared_compatible hn hm Y,?_⟩
  · intro V hv W hw
    have h := (expected_row π hn hm hc V).1 W hw
    rw [row_price π hn hm V] at h
    exact h.trans (sub_le_sub (hmax V hv) le_rfl)
  · exact (expected_row π hn hm hc Y).2.2.trans (row_price π hn hm Y)

noncomputable def risk (n : ℕ) (M : Weights R) (K : Finset (Set ℤ)) (hk : K.Nonempty)
    (π : Lottery R) : R :=
  K.sup' hk fun Y => avg π (pure n M Y)

omit [IsStrictOrderedRing R] in
theorem risk_ge (M : Weights R) (n : ℕ) (hk : K.Nonempty) (hy : Y ∈ K) :
    avg π (pure n M Y) ≤ risk n M K hk π :=
  Finset.le_sup' (fun Y => avg π (pure n M Y)) hy

theorem risk_le_iff (hn : Nonneg M) (hm : Inside n M) (hc : Canonical M)
    (hk : K.Nonempty) :
    risk n M K hk π ≤ v ↔
      ∀ Y ∈ K, ∀ W, Compatible n M W → avg π (gap n W Y) ≤ v := by
  constructor
  · intro h Y hy W hw
    exact ((expected_row π hn hm hc Y).1 W hw).trans ((risk_ge π M n hk hy).trans h)
  · intro h
    apply Finset.sup'_le
    intro Y hy
    obtain ⟨_,hw,he⟩ := expected_row π hn hm hc Y
    exact he.symm.trans_le (h Y hy _ hw)

theorem risk_attained (hn : Nonneg M) (hm : Inside n M) (hc : Canonical M)
    (hk : K.Nonempty) :
    ∃ Y ∈ K, Compatible n M (shared M Y) ∧
      avg π (gap n (shared M Y) Y) = risk n M K hk π := by
  obtain ⟨Y,hy,hmax⟩ := K.exists_max_image (fun V => avg π (pure n M V)) hk
  refine ⟨Y,hy,shared_compatible hn hm Y,?_⟩
  rw [(expected_row π hn hm hc Y).2.2]
  exact le_antisymm (risk_ge π M n hk hy) (Finset.sup'_le hk _ hmax)

/-- Averaging whole attack rows gives a legal physical table for the defender. -/
noncomputable def defendBonus (σ : Lottery R) (M : Weights R) (i : ℤ) : R :=
  cap M i * prob σ i

noncomputable def defend (σ : Lottery R) (M : Weights R) : Weights R :=
  update M (defendBonus σ M)

omit [IsStrictOrderedRing R] in
theorem shift_mean (M : Weights R) (i : ℤ) :
    avg σ (fun Y => best M.pair Y ∅ i) = defendBonus σ M i := by
  have hempty : ¬ Isolated ∅ i := fun h => h.1
  have eq (Y : Set ℤ) : best M.pair Y ∅ i = cap M i * iso Y i := by
    by_cases hy : Isolated Y i <;> simp [cap,iso,best,Advantage,hy,hempty]
  simp only [eq,avg_factor,defendBonus,prob]

theorem defend_feasible (hn : Nonneg M) : Feasible M.pair (defendBonus σ M) := by
  have h (Y : Set ℤ) : Feasible M.pair (best M.pair Y ∅) :=
    best_feasible (fun i => (hn i).2.1) Y ∅
  intro i
  rw [← shift_mean,← shift_mean,← avg_add]
  exact ⟨avg_lower σ fun Y _ => (h Y i).1,avg_upper σ fun Y _ => (h Y i).2⟩

theorem defend_compatible (hn : Nonneg M) (hm : Inside n M) :
    Compatible n M (defend σ M) :=
  update_compatible hn hm (defend_feasible σ hn)

omit [IsStrictOrderedRing R] in
theorem averaged_gain (M : Weights R) (X : Set ℤ) (i : ℤ) :
    avg σ (fun Y => gain (best M.pair Y ∅) X i) = gain (defendBonus σ M) X i := by
  by_cases hx : Isolated X i <;> simp [gain,hx,shift_mean,avg_const]

theorem averaged_score (hn : Nonneg M) (hm : Inside n M) (X : Set ℤ) :
    avg σ (fun Y => score n (shared M Y) X) = score n (defend σ M) X := by
  have h (Y : Set ℤ) :
      score n (shared M Y) X =
        score n M X + ∑ t ∈ range n, gain (best M.pair Y ∅) X t := by
    rw [shared,signed_score M (fun i => center_zero (i := i) hm (best_feasible (fun i => (hn i).2.1) Y ∅))]
  simp only [h]
  rw [avg_add,avg_const,avg_sum,defend,signed_score M (fun i => center_zero (i := i) hm (defend_feasible σ hn))]
  simp only [averaged_gain]

noncomputable def level (σ : Lottery R) (n : ℕ) (M : Weights R) : R :=
  avg σ (fun Y => score n (shared M Y) Y)

theorem column_price (hn : Nonneg M) (hm : Inside n M) (X : Set ℤ) :
    avg σ (fun Y => pure n M Y X) = level σ n M - score n (defend σ M) X := by
  simp only [← shared_row hn hm,gap,avg_sub,averaged_score σ hn hm,level]

/-- Every admissible attack lottery gives a lower bound for every defense lottery. -/
theorem weak_dual (M : Weights R) (n : ℕ) (hk : K.Nonempty) (hs : σ.support ⊆ K)
    (hl : ∀ X ∈ π.support, v ≤ avg σ (fun Y => pure n M Y X)) :
    v ≤ risk n M K hk π := by
  have h := avg_lower π hl
  rw [← avg_swap π σ (pure n M)] at h
  exact h.trans (avg_upper σ fun Y hy => risk_ge π M n hk (hs hy))

/-- A pair of oracle outputs bounds suboptimality even without an equilibrium proof. -/
theorem dual_certificate (hn : Nonneg M) (hm : Inside n M) (hk : K.Nonempty)
    (hs : σ.support ⊆ K) (hx : ∀ X ∈ K, score n (defend σ M) X ≤ v) :
    ∀ ρ : Lottery R, ρ.support ⊆ K → level σ n M - v ≤ risk n M K hk ρ := by
  intro ρ hρ
  apply weak_dual ρ σ M n hk hs
  intro X hx'
  rw [column_price σ hn hm]
  exact sub_le_sub le_rfl (hx X (hρ hx'))

theorem packed_defend (hn : Nonneg M) (hm : Inside n M) (c : ℕ → ℕ) (k b : ℕ) :
    ∃ X, Admissible n c k b X ∧ (∀ i ∈ X, i < (n : ℤ)) ∧
      observed n (defend σ M) c X ∈ layer (defend σ M) c k b n ∧
      (∀ V, Admissible n c k b V →
        level σ n M - score n (defend σ M) X ≤ avg σ (fun Y => pure n M Y V)) ∧
      avg σ (fun Y => pure n M Y X) = level σ n M - score n (defend σ M) X := by
  have hi := (defend_compatible σ hn hm).2.1
  obtain ⟨X,hx,hdoc,hmem,hmax⟩ := packed_max hi c k b
  refine ⟨X,hx,hdoc,hmem,?_,column_price σ hn hm X⟩
  intro V hv
  rw [column_price σ hn hm]
  exact sub_le_sub le_rfl (hmax V hv)

/- Twice the midpoint score avoids all division, including in integer arithmetic. -/
noncomputable def mid2 (n : ℕ) (M : Weights R) (X : Set ℤ) : R :=
  2 * score n M X + ∑ t ∈ range n, gain (cap M) X t

omit [IsStrictOrderedRing R] in
theorem midpoint_difference (M : Weights R) (n : ℕ) (Y X : Set ℤ) :
    pure n M Y X - pure n M X Y = mid2 n M Y - mid2 n M X := by
  have he : envelope n M.pair Y X - envelope n M.pair X Y =
      (∑ t ∈ range n, gain (cap M) Y t) - ∑ t ∈ range n, gain (cap M) X t := by
    unfold envelope
    rw [← sum_sub_distrib,← sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases hy : Isolated Y t <;> by_cases hx : Isolated X t <;>
      simp [best,Advantage,cap,gain,hx,hy]
  unfold pure gap mid2
  calc
    _ = 2 * score n M Y - 2 * score n M X +
        (envelope n M.pair Y X - envelope n M.pair X Y) := by ring
    _ = _ := by rw [he]; ring

theorem triangle (hn : Nonneg M) (hm : Inside n M) (hc : Canonical M) (Y X Z : Set ℤ) :
    pure n M Y Z ≤ pure n M Y X + pure n M X Z := by
  have hw := shared_compatible hn hm Y
  rw [← shared_row hn hm Y Z]
  calc
    _ = gap n (shared M Y) Y X + gap n (shared M Y) X Z := by
      unfold gap
      ring
    _ ≤ _ := add_le_add (gap_bounds hm hc hw Y X).2 (gap_bounds hm hc hw X Z).2

/-- A strengthened bound for any deterministic Z, with an exact midpoint correction. -/
theorem averaged_triangle (hn : Nonneg M) (hm : Inside n M) (hc : Canonical M)
    (Y Z : Set ℤ) :
    pure n M Y Z + mid2 n M Z ≤
      avg π (pure n M Y) + avg π (pure n M Z) + avg π (mid2 n M) := by
  rw [← avg_add,← avg_add]
  apply avg_lower
  intro X _
  linarith only [triangle hn hm hc Y X Z,midpoint_difference M n X Z]

theorem risk_plus_midpoint (hn : Nonneg M) (hm : Inside n M) (hc : Canonical M)
    (hk : K.Nonempty) (hz : Z ∈ K) :
    regret n M K hk Z + mid2 n M Z ≤ 2 * risk n M K hk π + avg π (mid2 n M) := by
  rw [← le_sub_iff_add_le]
  apply Finset.sup'_le
  intro Y hy
  change pure n M Y Z ≤ _
  linarith only [averaged_triangle π hn hm hc Y Z,risk_ge π M n hk hy,risk_ge π M n hk hz]

/-- Compete against every hidden lottery, not only against deterministic choices. -/
theorem midpoint_twice (hn : Nonneg M) (hm : Inside n M) (hc : Canonical M)
    (hk : K.Nonempty) (hz : Z ∈ K) (hπ : π.support ⊆ K)
    (hmax : ∀ X ∈ K, mid2 n M X ≤ mid2 n M Z) :
    regret n M K hk Z ≤ 2 * risk n M K hk π := by
  have h : avg π (mid2 n M) ≤ mid2 n M Z := avg_upper π fun X hx => hmax X (hπ hx)
  linarith only [risk_plus_midpoint π hn hm hc hk hz,h]

theorem exists_midpoint (hn : Nonneg M) (hm : Inside n M) (hc : Canonical M)
    (hk : K.Nonempty) :
    ∃ Z ∈ K, (∀ X ∈ K, mid2 n M X ≤ mid2 n M Z) ∧
      ∀ ρ : Lottery R, ρ.support ⊆ K → regret n M K hk Z ≤ 2 * risk n M K hk ρ := by
  obtain ⟨Z,hz,hmax⟩ := K.exists_max_image (mid2 n M) hk
  exact ⟨Z,hz,hmax,fun ρ hρ => midpoint_twice ρ hn hm hc hk hz hρ hmax⟩

def twice (M : Weights R) : Weights R where
  single i := 2 * M.single i
  pair i := 2 * M.pair i
  triple i := 2 * M.triple i

theorem twice_nonneg (hn : Nonneg M) : Nonneg (twice M) := by
  intro i
  exact ⟨mul_nonneg zero_le_two (hn i).1,mul_nonneg zero_le_two (hn i).2.1,
    mul_nonneg zero_le_two (hn i).2.2⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem twice_inside (hm : Inside n M) : Inside n (twice M) := by
  constructor
  · intro i hi
    simp only [twice,hm.single i hi,mul_zero]
  · intro i hi
    simp only [twice,hm.pair i hi,mul_zero]
  · intro i hi
    simp only [twice,hm.triple i hi,mul_zero]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem twice_score (M : Weights R) (n : ℕ) (X : Set ℤ) :
    score n (twice M) X = 2 * score n M X := by
  rw [score,score,mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [twice,row]
  ring

noncomputable def midTable (M : Weights R) : Weights R :=
  update (twice M) (cap M)

theorem mid_compatible (hn : Nonneg M) (hm : Inside n M) :
    Compatible n (twice M) (midTable M) := by
  apply update_compatible (twice_nonneg hn) (twice_inside hm)
  intro i
  refine ⟨cap_nonneg hn i,?_⟩
  simp only [twice,two_mul,cap,add_sub_cancel_right]
  exact add_le_add (min_le_right _ _) (min_le_left _ _)

omit [IsStrictOrderedRing R] in
theorem midpoint_score (hn : Nonneg M) (hm : Inside n M) (X : Set ℤ) :
    score n (midTable M) X = mid2 n M X := by
  rw [midTable,signed_score _ (cap_interior hn hm),twice_score,mid2]

/-- The midpoint action can also be obtained from one three-tail-state DP. -/
theorem packed_midpoint (hn : Nonneg M) (hm : Inside n M) (hc : Canonical M)
    (c : ℕ → ℕ) (k b : ℕ) :
    ∃ Z, Admissible n c k b Z ∧ (∀ i ∈ Z, i < (n : ℤ)) ∧
      observed n (midTable M) c Z ∈ layer (midTable M) c k b n ∧
      (∀ X, Admissible n c k b X → mid2 n M X ≤ mid2 n M Z) ∧
      ∀ ρ : Lottery R, (∀ X ∈ ρ.support, Admissible n c k b X) →
      ∀ t : R, (∀ V, Admissible n c k b V → ∀ W, Compatible n M W → avg ρ (gap n W V) ≤ t) →
      ∀ Y, Admissible n c k b Y → ∀ W, Compatible n M W → gap n W Y Z ≤ 2 * t := by
  obtain ⟨Z,hz,hdoc,hmem,hmax⟩ := packed_max (mid_compatible hn hm).2.1 c k b
  simp only [midpoint_score hn hm] at hmax
  refine ⟨Z,hz,hdoc,hmem,hmax,?_⟩
  intro ρ hρ t hu Y hy W hw
  have h0 : avg ρ (mid2 n M) ≤ mid2 n M Z := avg_upper ρ fun X hx => hmax X (hρ X hx)
  have h1 (V : Set ℤ) (hv : Admissible n c k b V) : avg ρ (pure n M V) ≤ t := by
    rw [← (expected_row ρ hn hm hc V).2.2]
    exact hu V hv _ (shared_compatible hn hm V)
  have h2 : gap n W Y Z ≤ pure n M Y Z := (gap_bounds hm hc hw Y Z).2
  linarith only [averaged_triangle ρ hn hm hc Y Z,h0,h1 Y hy,h1 Z hz,h2]

/- Independent draws from the same policy give an intrinsic dispersion lower bound. -/
omit [IsStrictOrderedRing R] in
theorem mean_gain (z : ℤ → R) (i : ℤ) :
    avg π (fun X => gain z X i) = z i * prob π i := by
  have he (X : Set ℤ) : gain z X i = z i * iso X i := by
    by_cases hx : Isolated X i <;> simp [gain,iso,hx]
  simp only [he,avg_factor,prob]

omit [IsStrictOrderedRing R] in
theorem self_play (hn : Nonneg M) (hm : Inside n M) :
    avg π (fun Y => avg π (pure n M Y)) =
      ∑ t ∈ range n, cap M t * prob π t * (1 - prob π t) := by
  simp only [row_price π hn hm,attack,signed_score M (attack_interior π hn hm)]
  rw [avg_sub,avg_const,avg_add,avg_sum,add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro t _
  rw [mean_gain,attackBonus]
  ring

theorem variance_lower (hn : Nonneg M) (hm : Inside n M)
    (hk : K.Nonempty) (hπ : π.support ⊆ K) :
    (∑ t ∈ range n, cap M t * prob π t * (1 - prob π t)) ≤ risk n M K hk π := by
  rw [← self_play π hn hm]
  exact avg_upper π fun Y hy => risk_ge π M n hk (hπ hy)

theorem risk_nonneg (hn : Nonneg M) (hm : Inside n M)
    (hk : K.Nonempty) (hπ : π.support ⊆ K) : 0 ≤ risk n M K hk π := by
  apply le_trans _ (variance_lower π hn hm hk hπ)
  exact Finset.sum_nonneg fun t _ =>
    mul_nonneg (mul_nonneg (cap_nonneg hn t) (prob_bounds π t).1)
      (sub_nonneg.mpr (prob_bounds π t).2)

/-- The risk of the lottery controls the weighted pure risk of each of its actions. -/
theorem atom_lower (hn : Nonneg M) (hm : Inside n M) (hc : Canonical M)
    (hk : K.Nonempty) (hπ : π.support ⊆ K) (hx : X ∈ π.support) :
    π.weight X * regret n M K hk X ≤ risk n M K hk π := by
  obtain ⟨Y,hy,hmax⟩ := K.exists_max_image (fun V => pure n M V X) hk
  have hb : regret n M K hk X ≤ pure n M Y X := Finset.sup'_le hk _ hmax
  obtain ⟨Z,hz,hzmax⟩ := K.exists_max_image (score n (shared M Y)) hk
  have hle : pure n M Y X ≤ gap n (shared M Y) Z X := by
    rw [← shared_row hn hm Y X,gap,gap]
    exact sub_le_sub (hzmax Y hy) le_rfl
  have hp (V : Set ℤ) (hv : V ∈ π.support) :
      0 ≤ π.weight V * gap n (shared M Y) Z V :=
    mul_nonneg (π.nonneg V hv) (sub_nonneg.mpr (hzmax V (hπ hv)))
  calc
    _ ≤ π.weight X * gap n (shared M Y) Z X :=
      mul_le_mul_of_nonneg_left (hb.trans hle) (π.nonneg X hx)
    _ ≤ avg π (gap n (shared M Y) Z) := Finset.single_le_sum hp hx
    _ ≤ _ := (risk_le_iff π hn hm hc hk).mp le_rfl Z hz _ (shared_compatible hn hm Y)

/-- Randomization cannot make zero regret possible if every pure action has positive risk. -/
theorem zero_iff (hn : Nonneg M) (hm : Inside n M) (hc : Canonical M)
    (hk : K.Nonempty) (hπ : π.support ⊆ K) :
    risk n M K hk π = 0 ↔
      ∀ X ∈ π.support, 0 < π.weight X → regret n M K hk X = 0 := by
  constructor
  · intro h X hx hp
    have ht : (0 : R) = pure n M X X := by
      simp [pure,gap,envelope,best,Advantage]
    have hlo : 0 ≤ regret n M K hk X :=
      ht.trans_le (Finset.le_sup' (fun V => pure n M V X) (hπ hx))
    apply le_antisymm _ hlo
    by_contra! hh
    exact (mul_pos hp hh).not_ge ((atom_lower π hn hm hc hk hπ hx).trans_eq h)
  · intro h
    apply le_antisymm _ (risk_nonneg π hn hm hk hπ)
    apply Finset.sup'_le
    intro Y hy
    apply Finset.sum_nonpos
    intro X hx
    rcases (π.nonneg X hx).eq_or_lt with he|hp
    · rw [← he,zero_mul]
    · have hu : pure n M Y X ≤ regret n M K hk X :=
        Finset.le_sup' (fun V => pure n M V X) hy
      exact mul_nonpos_of_nonneg_of_nonpos hp.le (hu.trans_eq (h X hx hp))

/- A sharp width-three example. Every singleton and the empty action are available. -/
def tightBase : Weights ℚ where
  single _ := 0
  pair i := if 0 ≤ i ∧ i ≤ 2 then 2 else 0
  triple _ := 0

theorem tight_nonneg : Nonneg tightBase := by
  intro i
  by_cases h : 0 ≤ i ∧ i ≤ 2 <;> simp [tightBase,h]

theorem tight_inside : Inside 4 tightBase := by
  refine ⟨fun _ _ => rfl,?_,fun _ _ => rfl⟩
  intro i hi
  have h : ¬ (0 ≤ i ∧ i ≤ 2) := by omega
  simp [tightBase,h]

theorem tight_canonical : Canonical tightBase := fun _ => Or.inl rfl

noncomputable def tightK : Finset (Set ℤ) :=
  {∅, {0}, {1}, {2}, {3}}

theorem tight_nonempty : tightK.Nonempty := ⟨∅,by simp [tightK]⟩

noncomputable def coin : Lottery ℚ where
  support := {{1}, {2}}
  weight _ := 1/2
  nonneg _ _ := by norm_num
  norm := by norm_num

theorem coin_support : coin.support ⊆ tightK := by
  intro X hx
  simp [coin] at hx
  rcases hx with rfl|rfl <;> simp [tightK]

theorem tight_scores (hx : X ∈ tightK) : score 4 tightBase X = 0 := by
  simp only [tightK,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [score,Finset.sum_range_succ,row,tightBase,bit]

theorem tight_payoff (hy : Y ∈ tightK) (hx : X ∈ tightK) :
    pure 4 tightBase Y X =
      if (Y = {1} ∧ X ≠ {1}) ∨ (Y = {2} ∧ X ≠ {2}) then 2 else 0 := by
  rw [pure,gap,tight_scores hy,tight_scores hx,sub_self,zero_add]
  simp only [tightK,mem_insert,mem_singleton] at hy hx
  rcases hy with rfl|rfl|rfl|rfl|rfl <;> rcases hx with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [envelope,Finset.sum_range_succ,best,Advantage,Isolated,tightBase]

theorem tight_pure (hx : X ∈ tightK) :
    regret 4 tightBase tightK tight_nonempty X = 2 := by
  have hlo (Y : Set ℤ) (hy : Y ∈ tightK) :
      pure 4 tightBase Y X ≤ regret 4 tightBase tightK tight_nonempty X :=
    Finset.le_sup' (fun V => pure 4 tightBase V X) hy
  apply le_antisymm
  · apply Finset.sup'_le
    intro Y hy
    change pure 4 tightBase Y X ≤ 2
    rw [tight_payoff hy hx]
    split <;> norm_num
  · by_cases he : X = {1}
    · have h := hlo {2} (by simp [tightK])
      rw [tight_payoff (by simp [tightK]) hx] at h
      norm_num [he] at h ⊢
      exact h
    · have h := hlo {1} (by simp [tightK])
      rw [tight_payoff (by simp [tightK]) hx] at h
      simpa [he] using h

theorem coin_lower (ρ : Lottery ℚ) (hρ : ρ.support ⊆ tightK) :
    1 ≤ risk 4 tightBase tightK tight_nonempty ρ := by
  apply weak_dual ρ coin tightBase 4 tight_nonempty coin_support
  intro X hx
  have ha : ({1} : Set ℤ) ∈ tightK := by simp [tightK]
  have hb : ({2} : Set ℤ) ∈ tightK := by simp [tightK]
  have hk := hρ hx
  simp only [tightK,mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [avg,coin,tight_payoff ha (hρ hx),tight_payoff hb (hρ hx)]

theorem tight_mixed : risk 4 tightBase tightK tight_nonempty coin = 1 := by
  apply le_antisymm _ (coin_lower coin coin_support)
  apply Finset.sup'_le
  intro Y hy
  have ha : ({1} : Set ℤ) ∈ tightK := by simp [tightK]
  have hb : ({2} : Set ℤ) ∈ tightK := by simp [tightK]
  have hk := hy
  simp only [tightK,mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [avg,coin,tight_payoff hy ha,tight_payoff hy hb]

#print axioms avg_const
#print axioms avg_add
#print axioms avg_sub
#print axioms avg_factor
#print axioms avg_sum
#print axioms avg_swap
#print axioms avg_le
#print axioms avg_upper
#print axioms avg_lower
#print axioms prob_bounds
#print axioms cap_nonneg
#print axioms cap_interior
#print axioms shared_compatible
#print axioms shared_local
#print axioms shared_row
#print axioms expected_row
#print axioms attack_interior
#print axioms attack_nonneg
#print axioms row_term
#print axioms row_price
#print axioms attack_prefix_nonneg
#print axioms packed_attack
#print axioms risk_ge
#print axioms risk_le_iff
#print axioms risk_attained
#print axioms shift_mean
#print axioms defend_feasible
#print axioms defend_compatible
#print axioms averaged_gain
#print axioms averaged_score
#print axioms column_price
#print axioms weak_dual
#print axioms dual_certificate
#print axioms packed_defend
#print axioms midpoint_difference
#print axioms triangle
#print axioms averaged_triangle
#print axioms risk_plus_midpoint
#print axioms midpoint_twice
#print axioms exists_midpoint
#print axioms twice_nonneg
#print axioms twice_inside
#print axioms twice_score
#print axioms mid_compatible
#print axioms midpoint_score
#print axioms packed_midpoint
#print axioms mean_gain
#print axioms self_play
#print axioms variance_lower
#print axioms risk_nonneg
#print axioms atom_lower
#print axioms zero_iff
#print axioms tight_nonneg
#print axioms tight_inside
#print axioms tight_canonical
#print axioms tight_nonempty
#print axioms coin_support
#print axioms tight_scores
#print axioms tight_payoff
#print axioms tight_pure
#print axioms coin_lower
#print axioms tight_mixed

end HiddenDraw
