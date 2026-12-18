import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Simultaneous lower envelope for coverage under all couplings of endpoint multisets. -/

namespace RankCoupling

open Finset

variable {n : ℕ}

abbrev Ends (n : ℕ) := Fin n → ℕ
abbrev Seg := ℕ × ℕ

variable {l r u v : Ends n} {S : Finset ℕ} {x y : Seg}

/-- Counts are over row indices. Repeated endpoint values retain their multiplicities. -/
def cdf (f : Ends n) (t : ℕ) : ℕ := (univ.filter fun i => f i ≤ t).card

def early (f : Ends n) (a : ℕ) : ℕ := (univ.filter fun i => f i < a).card

def frequency (f : Ends n) (a : ℕ) : ℕ := (univ.filter fun i => f i = a).card

def Legal (l r : Ends n) : Prop := ∀ i, l i ≤ r i

def Capped (c : ℕ → ℕ) (l r : Ends n) : Prop := ∀ i, r i ≤ c (l i)

def Margins (l r u v : Ends n) : Prop := cdf u = cdf l ∧ cdf v = cdf r

theorem cdf_le (f : Ends n) (t : ℕ) : cdf f t ≤ n := by
  exact (card_filter_le _ _).trans (card_fin n).le

theorem cdf_compare {f g : Ends n} {s t : ℕ}
    (h : ∀ i, f i ≤ s → g i ≤ t) : cdf f s ≤ cdf g t := by
  apply Finset.card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ i,h i (mem_filter.mp hi).2⟩

theorem cdf_exists (f : Ends n) (i : Fin n) : ∃ t, i.val < cdf f t := by
  refine ⟨univ.sup f,?_⟩
  unfold cdf
  rw [Finset.filter_true_of_mem (fun _ h => Finset.le_sup h),card_fin]
  exact i.isLt

/-- The zero-based order statistic is the first threshold with more than i entries. -/
def sorted (f : Ends n) (i : Fin n) : ℕ := Nat.find (cdf_exists f i)

theorem sorted_le_iff (f : Ends n) (i : Fin n) (t : ℕ) :
    sorted f i ≤ t ↔ i.val < cdf f t := by
  constructor
  · intro hi
    have h0 : i.val < cdf f (sorted f i) := Nat.find_spec (cdf_exists f i)
    exact lt_of_lt_of_le h0 (cdf_compare fun _ h => h.trans hi)
  · exact fun h => Nat.find_min' (cdf_exists f i) h

theorem sorted_mono (f : Ends n) : Monotone (sorted f) := by
  intro i j hij
  apply (sorted_le_iff f i _).mpr
  exact lt_of_le_of_lt hij ((sorted_le_iff f j _).mp le_rfl)

theorem cdf_sorted (f : Ends n) : cdf (sorted f) = cdf f := by
  funext t
  have h : (univ.filter fun i => sorted f i ≤ t).card = (range (cdf f t)).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      exact mem_range.mpr ((sorted_le_iff f i t).mp (mem_filter.mp hi).2)
    · intro i _ j _ he
      exact Fin.ext he
    · intro b hb
      have hlt := mem_range.mp hb
      let i : Fin n := ⟨b,lt_of_lt_of_le hlt (cdf_le f t)⟩
      exact ⟨i,mem_filter.mpr ⟨mem_univ i,(sorted_le_iff f i t).mpr hlt⟩,rfl⟩
  exact h.trans (card_range _)

theorem early_succ (f : Ends n) (a : ℕ) : early f (a+1) = cdf f a := by
  exact congrArg Finset.card (Finset.filter_congr fun _ _ => Nat.lt_succ_iff)

theorem early_of_cdf {f g : Ends n} (h : cdf f = cdf g) : early f = early g := by
  funext a
  cases a with
  | zero => simp [early]
  | succ a => rw [early_succ,early_succ,h]

theorem frequency_eq (f : Ends n) (a : ℕ) :
    frequency f a = cdf f a - early f a := by
  let B := univ.filter fun i => f i ≤ a
  let D := univ.filter fun i => f i < a
  have hs : D ⊆ B := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ i,(mem_filter.mp hi).2.le⟩
  have hd : (univ.filter fun i => f i = a) = B \ D := by
    ext i
    simp only [B,D,mem_sdiff,mem_filter,mem_univ,true_and]
    omega
  exact (congrArg Finset.card hd).trans (card_sdiff_of_subset hs)

theorem sorted_frequency (f : Ends n) : frequency (sorted f) = frequency f := by
  funext a
  rw [frequency_eq,frequency_eq,cdf_sorted,early_of_cdf (cdf_sorted f)]

theorem sorted_margins (l r : Ends n) : Margins l r (sorted l) (sorted r) :=
  ⟨cdf_sorted l,cdf_sorted r⟩

theorem sorted_legal (h : Legal l r) : Legal (sorted l) (sorted r) := by
  intro i
  apply (sorted_le_iff l i _).mpr
  exact lt_of_lt_of_le ((sorted_le_iff r i _).mp le_rfl)
    (cdf_compare fun j hj => (h j).trans hj)

theorem sorted_capped {c : ℕ → ℕ} (hc : Monotone c) (h : Capped c l r) :
    Capped c (sorted l) (sorted r) := by
  intro i
  apply (sorted_le_iff r i _).mpr
  exact lt_of_lt_of_le ((sorted_le_iff l i _).mp le_rfl)
    (cdf_compare fun j hj => (h j).trans (hc hj))

def rows (l r : Ends n) (x : Seg) : Finset (Fin n) :=
  univ.filter fun i => x.1 ≤ l i ∧ r i ≤ x.2

def lower (l r : Ends n) (x : Seg) : ℕ := cdf r x.2 - early l x.1

theorem rows_diff (l r : Ends n) (x : Seg) :
    rows l r x = (univ.filter fun i => r i ≤ x.2) \ (univ.filter fun i => l i < x.1) := by
  ext i
  simp only [rows,mem_sdiff,mem_filter,mem_univ,true_and]
  omega

theorem block_lower (l r : Ends n) (x : Seg) : lower l r x ≤ (rows l r x).card := by
  rw [rows_diff,card_sdiff]
  exact Nat.sub_le_sub_left (card_le_card inter_subset_left) _

theorem block_equal (hl : Monotone l) (hr : Monotone r) (x : Seg) :
    (rows l r x).card = lower l r x := by
  let B := univ.filter fun i => r i ≤ x.2
  let D := univ.filter fun i => l i < x.1
  rw [rows_diff]
  by_cases hs : D ⊆ B
  · exact card_sdiff_of_subset hs
  · obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp hs
    have hbd : B ⊆ D := by
      intro j hj
      have hji : j < i := by
        by_contra! hle
        exact hn (mem_filter.mpr ⟨mem_univ i,(hr hle).trans (mem_filter.mp hj).2⟩)
      exact mem_filter.mpr ⟨mem_univ j,lt_of_le_of_lt (hl hji.le) (mem_filter.mp hi).2⟩
    rw [sdiff_eq_empty_iff_subset.mpr hbd,card_empty]
    exact (Nat.sub_eq_zero_of_le (card_le_card hbd)).symm

theorem sorted_block (l r : Ends n) (x : Seg) :
    (rows (sorted l) (sorted r) x).card = lower l r x := by
  rw [block_equal (sorted_mono l) (sorted_mono r)]
  unfold lower
  rw [cdf_sorted,early_of_cdf (cdf_sorted l)]

theorem block_min (hm : Margins l r u v) (x : Seg) :
    (rows (sorted l) (sorted r) x).card ≤ (rows u v x).card := by
  rw [sorted_block]
  have eq : lower l r x = lower u v x := by
    unfold lower
    rw [hm.2,early_of_cdf hm.1]
  rw [eq]
  exact block_lower u v x

theorem cdf_of_frequency {f g : Ends n} (h : frequency f = frequency g) : cdf f = cdf g := by
  funext t
  induction t with
  | zero =>
    have h0 := congrFun h 0
    rw [frequency_eq,frequency_eq] at h0
    simpa [early] using h0
  | succ t ih =>
    have h1 := congrFun h (t+1)
    rw [frequency_eq,frequency_eq,early_succ,early_succ] at h1
    have hf : cdf f t ≤ cdf f (t+1) := cdf_compare fun _ h => h.trans (Nat.le_succ _)
    have hg : cdf g t ≤ cdf g (t+1) := cdf_compare fun _ h => h.trans (Nat.le_succ _)
    omega

theorem margins_iff_frequency :
    Margins l r u v ↔ frequency u = frequency l ∧ frequency v = frequency r := by
  constructor
  · rintro ⟨hl,hr⟩
    constructor
    · funext a
      rw [frequency_eq,frequency_eq,hl,early_of_cdf hl]
    · funext a
      rw [frequency_eq,frequency_eq,hr,early_of_cdf hr]
  · rintro ⟨hl,hr⟩
    exact ⟨cdf_of_frequency hl,cdf_of_frequency hr⟩

/-- Every location of this nonempty contiguous interval has been selected. -/
def Block (S : Finset ℕ) (x : Seg) : Prop :=
  x.1 ≤ x.2 ∧ Finset.Icc x.1 x.2 ⊆ S

/-- Inclusion-maximal nonempty contiguous interval of the selected positions. -/
def Run (S : Finset ℕ) (x : Seg) : Prop :=
  Block S x ∧ ∀ y, Block S y → y.1 ≤ x.1 → x.2 ≤ y.2 → y = x

theorem block_endpoints (h : Block S x) : x ∈ S ×ˢ S :=
  mem_product.mpr ⟨h.2 (mem_Icc.mpr ⟨le_rfl,h.1⟩), h.2 (mem_Icc.mpr ⟨h.1,le_rfl⟩)⟩

theorem extend_run (h : Block S x) :
    ∃ z, Run S z ∧ z.1 ≤ x.1 ∧ x.2 ≤ z.2 := by
  classical
  let T := (S ×ˢ S).filter fun z => Block S z ∧ z.1 ≤ x.1 ∧ x.2 ≤ z.2
  have ht : T.Nonempty := ⟨x,mem_filter.mpr ⟨block_endpoints h,h,le_rfl,le_rfl⟩⟩
  obtain ⟨z,hz,longest⟩ := T.exists_max_image (fun z => z.2 - z.1) ht
  obtain ⟨_,hb,hzx,hxz⟩ := mem_filter.mp hz
  refine ⟨z,⟨hb,?_⟩,hzx,hxz⟩
  intro y hy hyz hzy
  have hyt : y ∈ T :=
    mem_filter.mpr ⟨block_endpoints hy,hy,hyz.trans hzx,hxz.trans hzy⟩
  have hlong : y.2 - y.1 ≤ z.2 - z.1 := longest y hyt
  have hzv := hb.1
  apply Prod.ext <;> omega


noncomputable def runs (S : Finset ℕ) : Finset Seg := by
  classical
  exact (S ×ˢ S).filter (Run S)

theorem mem_runs : x ∈ runs S ↔ Run S x := by
  classical
  rw [runs,mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨block_endpoints h.1,h⟩⟩

theorem meeting_runs_equal (hx : Run S x) (hy : Run S y)
    (hxy : x.1 ≤ y.2) (hyx : y.1 ≤ x.2) : x = y := by
  let z : Seg := (min x.1 y.1,max x.2 y.2)
  have hz : Block S z := by
    change min x.1 y.1 ≤ max x.2 y.2 ∧ Icc (min x.1 y.1) (max x.2 y.2) ⊆ S
    refine ⟨by omega,?_⟩
    intro i hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    by_cases hi' : x.1 ≤ i ∧ i ≤ x.2
    · exact hx.1.2 (mem_Icc.mpr hi')
    · exact hy.1.2 (mem_Icc.mpr (by omega))
  have he : z = x := hx.2 z hz (min_le_left _ _) (le_max_left _ _)
  exact he.symm.trans (hy.2 z hz (min_le_right _ _) (le_max_right _ _))

def covered (l r : Ends n) (S : Finset ℕ) : Finset (Fin n) :=
  univ.filter fun i => Icc (l i) (r i) ⊆ S

def score (l r : Ends n) (S : Finset ℕ) : ℕ := (covered l r S).card

noncomputable def floorScore (l r : Ends n) (S : Finset ℕ) : ℕ :=
  ∑ x ∈ runs S, lower l r x

theorem covered_union (h : Legal l r) (S : Finset ℕ) :
    covered l r S = (runs S).biUnion (rows l r) := by
  ext i
  rw [covered,mem_filter,mem_biUnion]
  constructor
  · rintro ⟨_,hi⟩
    obtain ⟨x,hx,hl,hr⟩ := extend_run (x := (l i,r i)) (S := S) ⟨h i,hi⟩
    exact ⟨x,mem_runs.mpr hx,mem_filter.mpr ⟨mem_univ _,hl,hr⟩⟩
  · rintro ⟨x,hx,hi⟩
    obtain ⟨_,hl,hr⟩ := mem_filter.mp hi
    refine ⟨mem_univ _,?_⟩
    intro j hj
    obtain ⟨ha,hb⟩ := mem_Icc.mp hj
    exact (mem_runs.mp hx).1.2 (mem_Icc.mpr ⟨hl.trans ha,hb.trans hr⟩)

theorem runs_disjoint (h : Legal l r) (S : Finset ℕ) :
    (↑(runs S) : Set Seg).PairwiseDisjoint (rows l r) := by
  intro x hx y hy hne
  apply Finset.disjoint_left.mpr
  intro i hix hiy
  obtain ⟨_,hxl,hxr⟩ := mem_filter.mp hix
  obtain ⟨_,hyl,hyr⟩ := mem_filter.mp hiy
  exact hne (meeting_runs_equal (mem_runs.mp hx) (mem_runs.mp hy)
    (hxl.trans ((h i).trans hyr)) (hyl.trans ((h i).trans hxr)))

theorem score_sum (h : Legal l r) (S : Finset ℕ) :
    score l r S = ∑ x ∈ runs S, (rows l r x).card := by
  rw [score,covered_union h,Finset.card_biUnion (runs_disjoint h S)]

theorem sorted_score (h : Legal l r) (S : Finset ℕ) :
    score (sorted l) (sorted r) S = floorScore l r S := by
  rw [score_sum (sorted_legal h)]
  exact Finset.sum_congr rfl fun x _ => sorted_block l r x

theorem every_score_ge (hm : Margins l r u v) (h : Legal u v) (S : Finset ℕ) :
    floorScore l r S ≤ score u v S := by
  rw [score_sum h]
  apply Finset.sum_le_sum
  intro x _
  rw [← sorted_block]
  exact block_min hm x

theorem simultaneous_min (h : Legal l r) (hm : Margins l r u v) (h' : Legal u v)
    (S : Finset ℕ) : score (sorted l) (sorted r) S ≤ score u v S := by
  rw [sorted_score h]
  exact every_score_ge hm h' S

/-- One admissible coupling attains all minima, even with a monotone right-endpoint cap. -/
theorem common_witness {c : ℕ → ℕ} (hc : Monotone c) (h : Legal l r) (hb : Capped c l r) :
    ∃ u v, Margins l r u v ∧ Legal u v ∧ Capped c u v ∧
      ∀ S, score u v S = floorScore l r S :=
  ⟨sorted l,sorted r,sorted_margins l r,sorted_legal h,sorted_capped hc hb,sorted_score h⟩

/-- A guaranteed-score threshold can be tested solely against the marginal formula. -/
theorem guarantee_iff {c : ℕ → ℕ} (hc : Monotone c) (h : Legal l r) (hb : Capped c l r)
    (S : Finset ℕ) (z : ℕ) :
    (∀ u v, Margins l r u v → Legal u v → Capped c u v → z ≤ score u v S) ↔
      z ≤ floorScore l r S := by
  constructor
  · intro hg
    obtain ⟨u,v,hm,hl,hu,he⟩ := common_witness hc h hb
    exact (hg u v hm hl hu).trans (he S).le
  · intro hz u v hm hl _
    exact hz.trans (every_score_ge hm hl S)

#print axioms cdf_le
#print axioms cdf_compare
#print axioms cdf_exists
#print axioms sorted_le_iff
#print axioms sorted_mono
#print axioms cdf_sorted
#print axioms early_succ
#print axioms early_of_cdf
#print axioms frequency_eq
#print axioms sorted_frequency
#print axioms sorted_margins
#print axioms sorted_legal
#print axioms sorted_capped
#print axioms rows_diff
#print axioms block_lower
#print axioms block_equal
#print axioms sorted_block
#print axioms block_min
#print axioms cdf_of_frequency
#print axioms margins_iff_frequency
#print axioms block_endpoints
#print axioms extend_run
#print axioms mem_runs
#print axioms meeting_runs_equal
#print axioms covered_union
#print axioms runs_disjoint
#print axioms score_sum
#print axioms sorted_score
#print axioms every_score_ge
#print axioms simultaneous_min
#print axioms common_witness
#print axioms guarantee_iff

end RankCoupling
