import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Sharp pairwise score changes for endpoint-preserving perturbations of short intervals. -/

namespace IsolatedGain

open Finset
open scoped Classical

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {d z : ℤ → R} {X Y : Set ℤ} {i : ℤ}

def Isolated (X : Set ℤ) (i : ℤ) : Prop :=
  i ∈ X ∧ i-1 ∉ X ∧ i+1 ∉ X

def Advantage (X Y : Set ℤ) (i : ℤ) : Prop :=
  Isolated X i ∧ ¬ Isolated Y i

def Feasible (d z : ℤ → R) : Prop := ∀ i, 0 ≤ z i ∧ z i + z (i+1) ≤ d i

noncomputable def gain (z : ℤ → R) (X : Set ℤ) (i : ℤ) : R :=
  if Isolated X i then z i else 0

noncomputable def best (d : ℤ → R) (X Y : Set ℤ) (i : ℤ) : R :=
  if Advantage X Y i then min (d (i-1)) (d i) else 0

theorem no_adjacent (h : Advantage X Y i) : ¬ Advantage X Y (i+1) :=
  fun h' => h.1.2.2 h'.1.1

theorem feasible_bound (h : Feasible d z) (i : ℤ) :
    z i ≤ min (d (i-1)) (d i) := by
  apply le_min
  · have he := (h (i-1)).2
    rw [sub_add_cancel] at he
    exact (le_add_of_nonneg_left (h (i-1)).1).trans he
  · exact (le_add_of_nonneg_right (h (i+1)).1).trans (h i).2

omit [IsStrictOrderedRing R] in
theorem best_feasible (hd : ∀ i, 0 ≤ d i) (X Y : Set ℤ) : Feasible d (best d X Y) := by
  intro i
  constructor
  · unfold best
    split
    · exact le_min (hd _) (hd _)
    · exact le_rfl
  · by_cases h : Advantage X Y i
    · simp only [best,ite_eq_left h,ite_eq_right (no_adjacent h),add_zero]
      exact min_le_right _ _
    · simp only [best,ite_eq_right h,zero_add]
      split
      · rw [add_sub_cancel_right]
        exact min_le_left _ _
      · exact hd _

theorem gain_le_best (h : Feasible d z) (X Y : Set ℤ) (i : ℤ) :
    gain z X i - gain z Y i ≤ best d X Y i := by
  have h0 := (h i).1
  by_cases hx : Isolated X i <;> by_cases hy : Isolated Y i <;>
    simp [gain,best,Advantage,hx,hy,h0,feasible_bound h]

omit [IsStrictOrderedRing R] in
theorem gain_best (d : ℤ → R) (X Y : Set ℤ) (i : ℤ) :
    gain (best d X Y) X i - gain (best d X Y) Y i = best d X Y i := by
  by_cases hx : Isolated X i <;> by_cases hy : Isolated Y i <;>
    simp [gain,best,Advantage,hx,hy]

noncomputable def changeGap (n : ℕ) (z : ℤ → R) (X Y : Set ℤ) : R :=
  ∑ t ∈ range n, (gain z X t - gain z Y t)

noncomputable def envelope (n : ℕ) (d : ℤ → R) (X Y : Set ℤ) : R :=
  ∑ t ∈ range n, best d X Y t

theorem upper_bound (h : Feasible d z) (n : ℕ) (X Y : Set ℤ) :
    changeGap n z X Y ≤ envelope n d X Y :=
  Finset.sum_le_sum fun _ _ => gain_le_best h X Y _

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem gap_swap (n : ℕ) (z : ℤ → R) (X Y : Set ℤ) :
    changeGap n z X Y = - changeGap n z Y X := by
  unfold changeGap
  rw [sum_sub_distrib,sum_sub_distrib,neg_sub]

theorem lower_bound (h : Feasible d z) (n : ℕ) (X Y : Set ℤ) :
    -envelope n d Y X ≤ changeGap n z X Y := by
  rw [gap_swap]
  exact neg_le_neg (upper_bound h n Y X)

omit [IsStrictOrderedRing R] in
theorem attain_upper (n : ℕ) (d : ℤ → R) (X Y : Set ℤ) :
    changeGap n (best d X Y) X Y = envelope n d X Y :=
  Finset.sum_congr rfl fun _ _ => gain_best d X Y _

omit [IsStrictOrderedRing R] in
theorem attain_lower (n : ℕ) (d : ℤ → R) (X Y : Set ℤ) :
    changeGap n (best d Y X) X Y = -envelope n d Y X := by
  rw [gap_swap,attain_upper]

/-- Singleton at i, pair starting at i, triple centered at i. -/
@[ext] structure Weights (R : Type*) where
  single : ℤ → R
  pair : ℤ → R
  triple : ℤ → R

variable {M W : Weights R} {n : ℕ}

def Nonneg (M : Weights R) : Prop :=
  ∀ i, 0 ≤ M.single i ∧ 0 ≤ M.pair i ∧ 0 ≤ M.triple i

def Canonical (M : Weights R) : Prop :=
  ∀ i, M.single i = 0 ∨ M.triple i = 0

/-- All positive intervals are inside the zero-based document [0,n). -/
structure Inside (n : ℕ) (M : Weights R) : Prop where
  single : ∀ i, (i < 0 ∨ (n : ℤ) ≤ i) → M.single i = 0
  pair : ∀ i, (i < 0 ∨ (n : ℤ) ≤ i+1) → M.pair i = 0
  triple : ∀ i, (i ≤ 0 ∨ (n : ℤ) ≤ i+1) → M.triple i = 0

def leftMass (M : Weights R) (i : ℤ) : R :=
  M.single i + M.pair i + M.triple (i+1)

def rightMass (M : Weights R) (i : ℤ) : R :=
  M.single i + M.pair (i-1) + M.triple (i-1)

def update (M : Weights R) (z : ℤ → R) : Weights R where
  single i := M.single i + z i
  pair i := M.pair i - (z i + z (i+1))
  triple i := M.triple i + z i

def Compatible (n : ℕ) (M W : Weights R) : Prop :=
  Nonneg W ∧ Inside n W ∧ leftMass W = leftMass M ∧ rightMass W = rightMass M

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem left_update (M : Weights R) (z : ℤ → R) : leftMass (update M z) = leftMass M := by
  funext i
  simp only [leftMass,update]
  ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem right_update (M : Weights R) (z : ℤ → R) : rightMass (update M z) = rightMass M := by
  funext i
  simp only [rightMass,update,sub_add_cancel]
  ring

theorem update_nonneg (hm : Nonneg M) (hz : Feasible M.pair z) : Nonneg (update M z) := by
  intro i
  exact ⟨add_nonneg (hm i).1 (hz i).1,sub_nonneg.mpr (hz i).2,
    add_nonneg (hm i).2.2 (hz i).1⟩

theorem center_zero (hm : Inside n M) (hz : Feasible M.pair z)
    (hi : i ≤ 0 ∨ (n : ℤ) ≤ i+1) : z i = 0 := by
  apply le_antisymm _ (hz i).1
  have hb := feasible_bound hz i
  rcases hi with hi|hi
  · exact (hb.trans (min_le_left _ _)).trans (hm.pair (i-1) (by omega)).le
  · exact (hb.trans (min_le_right _ _)).trans (hm.pair i (by omega)).le

theorem update_inside (hm : Inside n M) (hz : Feasible M.pair z) :
    Inside n (update M z) := by
  constructor
  · intro i hi
    simp only [update,hm.single i hi,center_zero hm hz (i := i) (by omega),add_zero]
  · intro i hi
    simp only [update,hm.pair i hi,center_zero hm hz (i := i) (by omega),
      center_zero hm hz (i := i+1) (by omega),add_zero,sub_zero]
  · intro i hi
    simp only [update,hm.triple i hi,center_zero hm hz hi,add_zero]

theorem update_compatible (hn : Nonneg M) (hm : Inside n M) (hz : Feasible M.pair z) :
    Compatible n M (update M z) :=
  ⟨update_nonneg hn hz,update_inside hm hz,left_update M z,right_update M z⟩

/-- Total weight crossing the cut between i and i+1. -/
def crossing (M : Weights R) (i : ℤ) : R :=
  M.pair i + M.triple i + M.triple (i+1)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem crossing_diff (M : Weights R) (i : ℤ) :
    crossing M i - crossing M (i-1) = leftMass M i - rightMass M i := by
  simp only [crossing,leftMass,rightMass,sub_add_cancel]
  ring

omit [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] in
theorem constant_of_prev (f : ℤ → R) (h : ∀ i, f i = f (i-1)) (i : ℤ) : f i = f 0 := by
  induction i using Int.induction_on with
  | zero => rfl
  | succ j hj =>
    have he := h ((j : ℤ)+1)
    rw [add_sub_cancel_right] at he
    exact he.trans hj
  | pred j hj => exact (h _).symm.trans hj

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem crossing_anchor (hm : Inside n M) : crossing M (-2) = 0 := by
  unfold crossing
  rw [hm.pair (-2) (by omega),hm.triple (-2) (by omega),hm.triple (-2+1) (by omega)]
  simp

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem crossing_same (hm : Inside n M) (hw : Inside n W)
    (hl : leftMass W = leftMass M) (hr : rightMass W = rightMass M) :
    crossing W = crossing M := by
  let f := fun i => crossing W i - crossing M i
  have hc (i : ℤ) : f i = f (i-1) := by
    have he : crossing W i - crossing W (i-1) = crossing M i - crossing M (i-1) := by
      rw [crossing_diff,crossing_diff,hl,hr]
    calc
      f i = (crossing W i - crossing W (i-1)) + crossing W (i-1) - crossing M i := by
        unfold f
        ring
      _ = f (i-1) := by rw [he]; unfold f; ring
  have ha : f (-2) = 0 := by
    unfold f
    rw [crossing_anchor hw,crossing_anchor hm,sub_self]
  funext i
  exact sub_eq_zero.mp (((constant_of_prev f hc i).trans
    (constant_of_prev f hc (-2)).symm).trans ha)

/-- The endpoint equations force every alternative to be a unique local update. -/
theorem compatible_update (hm : Inside n M) (hc : Canonical M) (hw : Compatible n M W) :
    ∃ z, Feasible M.pair z ∧ W = update M z := by
  obtain ⟨hwn,hwi,hl,hr⟩ := hw
  have he := crossing_same hm hwi hl hr
  let z := fun i => W.triple i - M.triple i
  have hs (i : ℤ) : W.single i = M.single i + z i := by
    have h1 := congrFun he i
    have h2 := congrFun hl i
    unfold crossing at h1
    unfold leftMass at h2
    unfold z
    linarith only [h1,h2]
  have hp (i : ℤ) : W.pair i = M.pair i - (z i + z (i+1)) := by
    have h1 := congrFun he i
    unfold crossing at h1
    unfold z
    linarith only [h1]
  refine ⟨z,?_,?_⟩
  · intro i
    constructor
    · rcases hc i with h0 | h0
      · have hei := hs i
        rw [h0,zero_add] at hei
        exact (hwn i).1.trans hei.le
      · unfold z
        rw [h0,sub_zero]
        exact (hwn i).2.2
    · exact sub_nonneg.mp ((hwn i).2.1.trans (hp i).le)
  · apply Weights.ext
    · exact funext hs
    · exact funext hp
    · funext i
      simp only [update,z]
      ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem update_injective (M : Weights R) : Function.Injective (update M) := by
  intro z w he
  funext i
  exact add_left_cancel (congrFun (congrArg Weights.triple he) i)

theorem compatible_iff (hn : Nonneg M) (hm : Inside n M) (hc : Canonical M) :
    Compatible n M W ↔ ∃! z, Feasible M.pair z ∧ W = update M z := by
  constructor
  · intro hw
    obtain ⟨z,hz,he⟩ := compatible_update hm hc hw
    exact ⟨z,⟨hz,he⟩,fun _ h => update_injective M (h.2.symm.trans he)⟩
  · rintro ⟨z,⟨hz,rfl⟩,_⟩
    exact update_compatible hn hm hz

noncomputable def bit (X : Set ℤ) (i : ℤ) : R := if i ∈ X then 1 else 0

noncomputable def row (M : Weights R) (X : Set ℤ) (i : ℤ) : R :=
  M.single i * bit X i + M.pair i * bit X i * bit X (i+1) +
    M.triple i * bit X (i-1) * bit X i * bit X (i+1)

noncomputable def score (n : ℕ) (M : Weights R) (X : Set ℤ) : R :=
  ∑ t ∈ range n, row M X t

noncomputable def gap (n : ℕ) (M : Weights R) (X Y : Set ℤ) : R :=
  score n M X - score n M Y

noncomputable def boundary (z : ℤ → R) (X : Set ℤ) (i : ℤ) : R :=
  z i * bit X (i-1) * bit X i

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem isolated_identity (z : ℤ → R) (X : Set ℤ) (i : ℤ) :
    gain z X i = z i * bit X i * (1 - bit X (i-1)) * (1 - bit X (i+1)) := by
  by_cases hc : i ∈ X <;> by_cases hl : i-1 ∈ X <;> by_cases hr : i+1 ∈ X <;>
    simp [gain,Isolated,bit,hc,hl,hr]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem row_change (M : Weights R) (z : ℤ → R) (X : Set ℤ) (i : ℤ) :
    row (update M z) X i - row M X i =
      gain z X i + (boundary z X i - boundary z X (i+1)) := by
  rw [isolated_identity]
  simp only [row,update,boundary,add_sub_cancel_right]
  ring

theorem score_change (hm : Inside n M) (hz : Feasible M.pair z) (X : Set ℤ) :
    score n (update M z) X - score n M X = ∑ t ∈ range n, gain z X t := by
  rw [score,score,← Finset.sum_sub_distrib]
  calc
    _ = ∑ t ∈ range n, (gain z X t + (boundary z X t - boundary z X (↑(t+1)))) := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [Int.natCast_add,Int.natCast_one,row_change]
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_range_sub' (fun t : ℕ => boundary z X t)]
      simp [boundary,center_zero hm hz (i := 0) (by omega),
        center_zero hm hz (i := n) (by omega)]

theorem gap_change (hm : Inside n M) (hz : Feasible M.pair z) (X Y : Set ℤ) :
    gap n (update M z) X Y = gap n M X Y + changeGap n z X Y := by
  unfold gap changeGap
  rw [Finset.sum_sub_distrib,← score_change hm hz,← score_change hm hz]
  ring

theorem gap_bounds (hm : Inside n M) (hc : Canonical M) (hw : Compatible n M W)
    (X Y : Set ℤ) :
    gap n M X Y - envelope n M.pair Y X ≤ gap n W X Y ∧
      gap n W X Y ≤ gap n M X Y + envelope n M.pair X Y := by
  obtain ⟨z,hz,rfl⟩ := compatible_update hm hc hw
  rw [gap_change hm hz,sub_eq_add_neg]
  exact ⟨add_le_add_right (lower_bound hz n X Y) _,add_le_add_right (upper_bound hz n X Y) _⟩

theorem gap_maximum (hn : Nonneg M) (hm : Inside n M) (X Y : Set ℤ) :
    ∃ W, Compatible n M W ∧ gap n W X Y = gap n M X Y + envelope n M.pair X Y := by
  have hz := best_feasible (d := M.pair) (fun i => (hn i).2.1) X Y
  exact ⟨update M (best M.pair X Y),update_compatible hn hm hz,
    by rw [gap_change hm hz,attain_upper]⟩

theorem gap_minimum (hn : Nonneg M) (hm : Inside n M) (X Y : Set ℤ) :
    ∃ W, Compatible n M W ∧ gap n W X Y = gap n M X Y - envelope n M.pair Y X := by
  have hz := best_feasible (d := M.pair) (fun i => (hn i).2.1) Y X
  exact ⟨update M (best M.pair Y X),update_compatible hn hm hz,
    by rw [gap_change hm hz,attain_lower,sub_eq_add_neg]⟩

/-- Remove the common mass of singleton and centered triple at each position. -/
def normalizeDelta (M : Weights R) (i : ℤ) : R := -min (M.single i) (M.triple i)

def normalize (M : Weights R) : Weights R := update M (normalizeDelta M)

theorem normalize_nonneg (hn : Nonneg M) : Nonneg (normalize M) := by
  have h0 (i : ℤ) : normalizeDelta M i ≤ 0 :=
    neg_nonpos.mpr (le_min (hn i).1 (hn i).2.2)
  intro i
  constructor
  · change 0 ≤ M.single i + -min (M.single i) (M.triple i)
    rw [← sub_eq_add_neg]
    exact sub_nonneg.mpr (min_le_left _ _)
  constructor
  · exact sub_nonneg.mpr ((add_nonpos (h0 i) (h0 (i+1))).trans (hn i).2.1)
  · change 0 ≤ M.triple i + -min (M.single i) (M.triple i)
    rw [← sub_eq_add_neg]
    exact sub_nonneg.mpr (min_le_right _ _)

omit [IsStrictOrderedRing R] in
theorem normalize_canonical (M : Weights R) : Canonical (normalize M) := by
  intro i
  rcases le_total (M.single i) (M.triple i) with h|h
  · left
    simp [normalize,update,normalizeDelta,min_eq_left h]
  · right
    simp [normalize,update,normalizeDelta,min_eq_right h]

omit [IsStrictOrderedRing R] in
theorem normalize_inside (hn : Nonneg M) (hm : Inside n M) : Inside n (normalize M) := by
  have hz (i : ℤ) (hi : i ≤ 0 ∨ (n : ℤ) ≤ i+1) : normalizeDelta M i = 0 := by
    unfold normalizeDelta
    rw [hm.triple i hi,min_eq_right (hn i).1,neg_zero]
  constructor
  · intro i hi
    simp only [normalize,update,hm.single i hi,hz i (by omega),add_zero]
  · intro i hi
    simp only [normalize,update,hm.pair i hi,hz i (by omega),hz (i+1) (by omega),add_zero,sub_zero]
  · intro i hi
    simp only [normalize,update,hm.triple i hi,hz i hi,add_zero]

omit [IsStrictOrderedRing R] in
theorem compatible_normalize :
    Compatible n (normalize M) W ↔ Compatible n M W := by
  unfold Compatible normalize
  rw [left_update,right_update]

theorem canonical_unique (hn : Nonneg M) (hm : Inside n M) (hmc : Canonical M)
    (hwc : Canonical W) (hw : Compatible n M W) : W = M := by
  obtain ⟨z,hz,rfl⟩ := compatible_update hm hmc hw
  have he : z = fun _ => 0 := by
    funext i
    apply le_antisymm _ (hz i).1
    rcases hwc i with hs|ht
    · change M.single i + z i = 0 at hs
      exact (le_add_of_nonneg_left (hn i).1).trans hs.le
    · change M.triple i + z i = 0 at ht
      exact (le_add_of_nonneg_left (hn i).2.2).trans ht.le
  rw [he]
  apply Weights.ext <;> funext i <;> simp [update]

theorem normalize_same (hn : Nonneg M) (hm : Inside n M) (hw : Compatible n M W) :
    normalize W = normalize M := by
  obtain ⟨hwn,hwi,hl,hr⟩ := hw
  apply canonical_unique (normalize_nonneg hn) (normalize_inside hn hm)
    (normalize_canonical M) (normalize_canonical W)
  apply compatible_normalize.mpr
  exact ⟨normalize_nonneg hwn,normalize_inside hwn hwi,
    (left_update W _).trans hl,(right_update W _).trans hr⟩

/-- A worst-case comparison from any legal representative of the endpoint marginals. -/
theorem guaranteed_iff (hn : Nonneg M) (hm : Inside n M) (X Y : Set ℤ) (t : R) :
    (∀ W, Compatible n M W → t ≤ gap n W X Y) ↔
    t ≤ gap n (normalize M) X Y - envelope n (normalize M).pair Y X := by
  have hi := normalize_inside hn hm
  constructor
  · intro h
    obtain ⟨W,hw,he⟩ := gap_minimum (normalize_nonneg hn) hi X Y
    exact (h W (compatible_normalize.mp hw)).trans he.le
  · intro h W hw
    exact h.trans (gap_bounds hi (normalize_canonical M) (compatible_normalize.mpr hw) X Y).1

theorem possible_iff (hn : Nonneg M) (hm : Inside n M) (X Y : Set ℤ) (t : R) :
    (∃ W, Compatible n M W ∧ t ≤ gap n W X Y) ↔
    t ≤ gap n (normalize M) X Y + envelope n (normalize M).pair X Y := by
  have hi := normalize_inside hn hm
  constructor
  · rintro ⟨W,hw,h⟩
    exact h.trans (gap_bounds hi (normalize_canonical M) (compatible_normalize.mpr hw) X Y).2
  · intro h
    obtain ⟨W,hw,he⟩ := gap_maximum (normalize_nonneg hn) hi X Y
    exact ⟨W,compatible_normalize.mp hw,h.trans he.ge⟩

#print axioms no_adjacent
#print axioms feasible_bound
#print axioms best_feasible
#print axioms gain_le_best
#print axioms gain_best
#print axioms upper_bound
#print axioms gap_swap
#print axioms lower_bound
#print axioms attain_upper
#print axioms attain_lower
#print axioms left_update
#print axioms right_update
#print axioms update_nonneg
#print axioms center_zero
#print axioms update_inside
#print axioms update_compatible
#print axioms crossing_diff
#print axioms constant_of_prev
#print axioms crossing_anchor
#print axioms crossing_same
#print axioms compatible_update
#print axioms update_injective
#print axioms compatible_iff
#print axioms isolated_identity
#print axioms row_change
#print axioms score_change
#print axioms gap_change
#print axioms gap_bounds
#print axioms gap_maximum
#print axioms gap_minimum
#print axioms normalize_nonneg
#print axioms normalize_canonical
#print axioms normalize_inside
#print axioms compatible_normalize
#print axioms canonical_unique
#print axioms normalize_same
#print axioms guaranteed_iff
#print axioms possible_iff

end IsolatedGain
