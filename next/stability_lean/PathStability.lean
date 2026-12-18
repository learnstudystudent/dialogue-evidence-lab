import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Conservation-aware stability of mixed evidence regret. -/

open Finset
open scoped Classical
noncomputable section
namespace PathStability

abbrev Cell := ℕ × ℕ
abbrev Choice := Finset ℕ
abbrev Arcs := ℕ → Cell

def Legal (h : ℕ) (c : Cell) : Prop := c.1 ≤ c.2 ∧ c.2 < c.1 + h

def Full (Z : Choice) (c : Cell) : Prop := ∀ i, c.1 ≤ i → i ≤ c.2 → i ∈ Z

def hits (P : Arcs) (m : ℕ) (Z : Choice) :=
  (range m).filter fun i => Full Z (P i)

def count (P : Arcs) (m : ℕ) (Z : Choice) := #(hits P m Z)

def change (P D : Arcs) (m n : ℕ) (Z : Choice) : ℤ :=
  (count P m Z : ℤ) - count D n Z

def Distinct (P : Arcs) (m : ℕ) : Prop :=
  ∀ i < m, ∀ j < m, (P i).1 = (P j).1 → i = j

/-- P denotes added intervals, D removed intervals. a and b indicate an
initial and a terminal removal. The internal removal between P i and
P (i+1) has index a+i. All coordinates are local to one document. -/
structure Path (h : ℕ) where
  P : Arcs
  D : Arcs
  m : ℕ
  n : ℕ
  a : ℕ
  b : ℕ
  a_le : a ≤ 1
  b_le : b ≤ 1
  nonempty : 0 < m+n
  size : n + 1 = m + a + b
  pos : ∀ i < m, Legal h (P i)
  neg : ∀ j < n, Legal h (D j)
  pos_key : Distinct P m
  neg_key : Distinct D n
  joinL : ∀ i < m, ∀ j < n, j + 1 = a + i → (D j).1 = (P i).1
  joinR : ∀ i < m, ∀ j < n, j = a + i → (D j).2 = (P i).2
  no_cancel : ∀ i < m, ∀ j < n, P i ≠ D j
  no_skip : ∀ i j, i < j → j < m → ¬ Legal h ((P i).1, (P j).2)

variable {P D : Arcs} {m n h a b K : ℕ} {X Y Z : Choice}

theorem hit_iff {i : ℕ} : i ∈ hits P m Z ↔ i < m ∧ Full Z (P i) := by
  simp only [hits,mem_filter,mem_range]

theorem count_length (P : Arcs) (m : ℕ) (Z : Choice) : count P m Z ≤ m := by
  have h : hits P m Z ⊆ range m := fun i hi => mem_range.mpr (hit_iff.mp hi).1
  exact (card_le_card h).trans (card_range m).le

theorem count_budget (hl : ∀ i < m, Legal h (P i)) (hd : Distinct P m) (hk : #Z ≤ K) :
    count P m Z ≤ K := by
  refine le_trans (card_le_card_of_injOn (fun i => (P i).1) ?_ ?_) hk
  · intro i hi
    obtain ⟨hm,hf⟩ := hit_iff.mp hi
    exact hf _ le_rfl (hl i hm).1
  · intro i hi j hj he
    exact hd i (hit_iff.mp hi).1 j (hit_iff.mp hj).1 he

theorem full_sub {c d : Cell} (hl : c.1 ≤ d.1) (hr : d.2 ≤ c.2) (hc : Full Z c) :
    Full Z d := fun i h1 h2 => hc i (hl.trans h1) (h2.trans hr)

theorem full_count (hall : ∀ i < m, Full Z (P i)) : count P m Z = m := by
  have he : hits P m Z = range m := by
    ext i
    rw [hit_iff,mem_range]
    exact ⟨And.left, fun h => ⟨h,hall i h⟩⟩
  rw [count,he,card_range]

variable (T : Path h)

theorem inner {i : ℕ} (hi : i+1 < T.m) :
    T.a+i < T.n ∧ (T.D (T.a+i)).1 = (T.P (i+1)).1 ∧ (T.D (T.a+i)).2 = (T.P i).2 := by
  have he := T.size
  have hj : T.a+i < T.n := by omega
  exact ⟨hj,T.joinL (i+1) hi _ hj (by omega),T.joinR i (by omega) _ hj rfl⟩

theorem local_direction {i : ℕ} (hi : i+1 < T.m) :
    ((T.P i).1 < (T.P (i+1)).1 ∧ (T.P i).2 < (T.P (i+1)).2) ∨
    ((T.P (i+1)).1 < (T.P i).1 ∧ (T.P (i+1)).2 < (T.P i).2) := by
  have hp := T.pos i (by omega)
  have hq := T.pos (i+1) hi
  have hn := T.no_skip i (i+1) (by omega) hi
  simp only [Legal] at hp hq hn
  omega

theorem no_turn {i : ℕ} (hi : i+2 < T.m) :
    (T.P i).1 < (T.P (i+1)).1 ↔ (T.P (i+1)).1 < (T.P (i+2)).1 := by
  obtain ⟨hj,hjl,hjr⟩ := inner T (i := i) (by omega)
  obtain ⟨hk,hkl,hkr⟩ := inner T (i := i+1) hi
  change (T.D (T.a+(i+1))).1 = (T.P (i+2)).1 at hkl
  have hp := T.pos i (by omega)
  have hq := T.pos (i+1) (by omega)
  have hr := T.pos (i+2) hi
  have ha := T.neg (T.a+i) hj
  have hb := T.neg (T.a+(i+1)) hk
  have hab := T.no_skip i (i+1) (by omega) (by omega)
  have hbc := T.no_skip (i+1) (i+2) (by omega) hi
  have hac := T.no_skip i (i+2) (by omega) hi
  simp only [Legal] at hp hq hr ha hb hab hbc hac
  omega

def Rising (T : Path h) : Prop := ∀ i, i+1 < T.m →
  (T.P i).1 < (T.P (i+1)).1 ∧ (T.P i).2 < (T.P (i+1)).2

def Falling (T : Path h) : Prop := ∀ i, i+1 < T.m →
  (T.P (i+1)).1 < (T.P i).1 ∧ (T.P (i+1)).2 < (T.P i).2

theorem monotone_path : Rising T ∨ Falling T := by
  have equiv : ∀ i, i+1 < T.m →
      ((T.P 0).1 < (T.P 1).1 ↔ (T.P i).1 < (T.P (i+1)).1) := by
    intro i
    induction i with
    | zero => exact fun _ => Iff.rfl
    | succ i ih =>
      intro hi
      exact (ih (by omega)).trans (no_turn T hi)
  by_cases hs : (T.P 0).1 < (T.P 1).1
  · left
    intro i hi
    have h1 := (equiv i hi).mp hs
    have h2 := local_direction T hi
    omega
  · right
    intro i hi
    have h1 := mt (equiv i hi).mpr hs
    have h2 := local_direction T hi
    omega

/-! An interior removal contains the shared part on a rising path. An
uncovered addition allows an injection on both sides of the gap. -/

def Between (P D : Arcs) (m n a : ℕ) : Prop := ∀ i, i+1 < m →
  a+i < n ∧ ∀ Z, Full Z (P i) ∨ Full Z (P (i+1)) → Full Z (D (a+i))

theorem rising_between (hr : Rising T) : Between T.P T.D T.m T.n T.a := by
  intro i hi
  obtain ⟨hj,hl,hh⟩ := inner T hi
  obtain ⟨h1,h2⟩ := hr i hi
  refine ⟨hj,?_⟩
  intro Z hZ
  rcases hZ with hZ|hZ
  · exact full_sub (by omega) (by omega) hZ
  · exact full_sub (by omega) (by omega) hZ

theorem one_unpaired (hb : Between P D m n a) (Z : Choice) :
    count P m Z ≤ count D n Z + 1 := by
  refine le_trans (card_le_card_of_injOn (fun i => if i = 0 then n else a + (i-1)) ?_ ?_)
    (card_insert_le n (hits D n Z))
  · intro i hi
    obtain ⟨hil,hif⟩ := hit_iff.mp hi
    dsimp only
    rw [mem_coe,mem_insert]
    by_cases hi0 : i = 0
    · exact Or.inl (ite_eq_left hi0)
    · rw [ite_eq_right hi0]
      obtain ⟨hn,hc⟩ := hb (i-1) (by omega)
      exact Or.inr (hit_iff.mpr ⟨hn,hc Z (Or.inr (by rwa [Nat.sub_add_cancel (by omega)]))⟩)
  · intro i hi j hj he
    have hil := (hit_iff.mp hi).1
    have hjl := (hit_iff.mp hj).1
    have bi : i ≠ 0 → a + (i-1) < n := fun h => (hb (i-1) (by omega)).1
    have bj : j ≠ 0 → a + (j-1) < n := fun h => (hb (j-1) (by omega)).1
    dsimp only at he
    split_ifs at he <;> omega

theorem pair_around_miss (hb : Between P D m n a) {t : ℕ}
    (ht : t < m) (hmiss : ¬ Full Z (P t)) : count P m Z ≤ count D n Z := by
  refine card_le_card_of_injOn (fun i => if i < t then a + i else a + (i-1)) ?_ ?_
  · intro i hi
    obtain ⟨hil,hif⟩ := hit_iff.mp hi
    have hne : i ≠ t := by rintro rfl; exact hmiss hif
    dsimp only
    rw [mem_coe,hit_iff]
    by_cases hlt : i < t
    · rw [ite_eq_left hlt]
      obtain ⟨hn,hc⟩ := hb i (by omega)
      exact ⟨hn,hc Z (Or.inl hif)⟩
    · rw [ite_eq_right hlt]
      obtain ⟨hn,hc⟩ := hb (i-1) (by omega)
      exact ⟨hn,hc Z (Or.inr (by rwa [Nat.sub_add_cancel (by omega)]))⟩
  · intro i hi j hj he
    have hi' : i ≠ t := by rintro rfl; exact hmiss (hit_iff.mp hi).2
    have hj' : j ≠ t := by rintro rfl; exact hmiss (hit_iff.mp hj).2
    dsimp only at he
    split_ifs at he <;> omega

theorem rising_swing (hb : Between P D m n a) (hs : n+1 = m+a+b)
    (hy : count P m Y ≤ K) (hx : count D n X ≤ K) :
    change P D m n Y - change P D m n X ≤ ((K+a+b : ℕ) : ℤ) := by
  unfold change
  by_cases hall : ∀ i < m, Full Y (P i)
  · have hm := full_count hall
    have hd := count_length D n X
    have hp := one_unpaired hb Y
    omega
  · push Not at hall
    obtain ⟨t,ht,hmiss⟩ := hall
    have hp := pair_around_miss hb ht hmiss
    omega

theorem falling_pair (hr : Falling T) (Z : Choice) :
    count T.D T.n Z ≤ count T.P T.m Z + (T.a + T.b) := by
  let f := fun i => T.a + i
  let core := (range (T.m-1)).image f
  have hc : core ⊆ range T.n := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have hi' := mem_range.mp hi
    exact mem_range.mpr (inner T (i := i) (by omega)).1
  have hs : hits T.D T.n Z ⊆ (hits T.P T.m Z).image f ∪ (range T.n \ core) := by
    intro j hj
    obtain ⟨hn,hz⟩ := hit_iff.mp hj
    rw [mem_union]
    by_cases h : j ∈ core
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have hi' := mem_range.mp hi
      have hlt : i+1 < T.m := by omega
      obtain ⟨_,hl,hh⟩ := inner T hlt
      obtain ⟨h1,_⟩ := hr i hlt
      refine Or.inl (mem_image.mpr ⟨i, hit_iff.mpr ⟨by omega, ?_⟩,rfl⟩)
      exact full_sub (hl.le.trans h1.le) hh.ge hz
    · exact Or.inr (mem_sdiff.mpr ⟨mem_range.mpr hn,h⟩)
  have he : #core = T.m - 1 := by
    rw [card_image_of_injective _ (show Function.Injective f from
      fun _ _ h => Nat.add_left_cancel h),card_range]
  refine le_trans (card_le_card hs) ((card_union_le _ _).trans (Nat.add_le_add card_image_le ?_))
  rw [card_sdiff_of_subset hc,card_range,he]
  have hsize := T.size
  omega

def drift (T : Path h) (Z : Choice) : ℤ := change T.P T.D T.m T.n Z

theorem path_bound (hy : #Y ≤ K) (hx : #X ≤ K) :
    drift T Y - drift T X ≤ ((K+T.a+T.b : ℕ) : ℤ) := by
  have hp := count_budget T.pos T.pos_key hy
  have hd := count_budget T.neg T.neg_key hx
  rcases monotone_path T with hr|hr
  · exact rising_swing (rising_between T hr) T.size hp hd
  · have hf := falling_pair T hr X
    unfold drift change
    omega

theorem path_amplitude (hy : #Y ≤ K) (hx : #X ≤ K) :
    |drift T Y - drift T X| ≤ ((K+T.a+T.b : ℕ) : ℤ) := by
  exact abs_le.mpr ⟨by linarith only [path_bound T hx hy],path_bound T hy hx⟩

/-! Width one follows immediately from the impossibility of two consecutive
distinct diagonal arcs meeting on the same side. -/

theorem singleton_length (U : Path 1) : U.m + U.n = 1 := by
  have hole : ∀ i < U.m, ∀ j < U.n, j+1 = U.a+i ∨ j = U.a+i → False := by
    intro i hi j hj he
    have hp := U.pos i hi
    have hd := U.neg j hj
    simp only [Legal] at hp hd
    apply U.no_cancel i hi j hj
    rcases he with he|he
    · have h1 := U.joinL i hi j hj he
      exact Prod.ext (by omega) (by omega)
    · have h2 := U.joinR i hi j hj he
      exact Prod.ext (by omega) (by omega)
  have ha := U.a_le
  have hb := U.b_le
  have he := U.size
  have hnon := U.nonempty
  by_cases hp : 0 < U.m ∧ 0 < U.n
  · exact False.elim (hole 0 hp.1 0 hp.2 (by omega))
  · omega

theorem singleton_bound (U : Path 1) (X Y : Choice) : drift U Y - drift U X ≤ 1 := by
  have he := singleton_length U
  have hp := count_length U.P U.m Y
  have hd := count_length U.D U.n X
  unfold drift change
  omega

/-! Width two: either all additions are long or all removals are long.
The two index systems are dual under a ↦ 1-a. -/

def Neighbor (a i j : ℕ) : Prop := j+1 = a+i ∨ j = a+i

def Touches (P D : Arcs) (m n a : ℕ) : Prop :=
  ∀ i < m, ∀ j < n, Neighbor a i j → ∀ Z, Full Z (P i) → Full Z (D j)

theorem touches_inside (ht : Touches P D m n a) (he : n+1=m+a+b) :
    Between P D m n a := by
  intro i hi
  have hj : a+i < n := by omega
  refine ⟨hj,?_⟩
  intro Z hz
  rcases hz with hz|hz
  · exact ht i (by omega) _ hj (Or.inr rfl) Z hz
  · exact ht (i+1) hi _ hj (Or.inl (by omega)) Z hz

theorem touches_end (ht : Touches P D m n a) (he : n+1=m+a+b) (hab : 0 < a+b)
    (Z : Choice) : count P m Z ≤ count D n Z := by
  have hex : ∃ k, ∀ i < m, k+i < n ∧ Neighbor a i (k+i) := by
    by_cases hb : 0 < b
    · exact ⟨a,fun _ _ => ⟨by omega,Or.inr rfl⟩⟩
    · exact ⟨a-1,fun _ _ => ⟨by omega,Or.inl (by omega)⟩⟩
  obtain ⟨k,hk⟩ := hex
  refine card_le_card_of_injOn (fun i => k+i) ?_ (fun _ _ _ _ h => Nat.add_left_cancel h)
  intro i hi
  obtain ⟨hm,hc⟩ := hit_iff.mp hi
  obtain ⟨hn,had⟩ := hk i hm
  exact hit_iff.mpr ⟨hn,ht i hm _ hn had Z hc⟩

theorem long_bound (ht : Touches P D m n a) (he : n+1=m+a+b)
    (hy : count P m Y ≤ K) (hx : count D n X ≤ K) :
    change P D m n Y - change P D m n X ≤ (K:ℤ) := by
  by_cases hab : 0 < a+b
  · have hc := touches_end ht he hab Y
    unfold change
    omega
  · have hv := rising_swing (touches_inside ht he) he hy hx
    omega

def Long (c : Cell) : Prop := c.1 < c.2

theorem neighbor_two (U : Path 2) {i j : ℕ} (hi : i < U.m) (hj : j < U.n)
    (hne : Neighbor U.a i j) :
    (Long (U.P i) ∧ ¬Long (U.D j) ∧
      (U.P i).1 ≤ (U.D j).1 ∧ (U.D j).2 ≤ (U.P i).2) ∨
    (¬Long (U.P i) ∧ Long (U.D j) ∧
      (U.D j).1 ≤ (U.P i).1 ∧ (U.P i).2 ≤ (U.D j).2) := by
  have hp := U.pos i hi
  have hd := U.neg j hj
  have hdiff : (U.P i).1 ≠ (U.D j).1 ∨ (U.P i).2 ≠ (U.D j).2 := by
    by_contra! hh
    exact U.no_cancel i hi j hj (Prod.ext hh.1 hh.2)
  simp only [Legal,Long] at hp hd ⊢
  rcases hne with he|he
  · have h1 := U.joinL i hi j hj he
    omega
  · have h2 := U.joinR i hi j hj he
    omega

theorem long_uniform (U : Path 2) {i : ℕ} (hi : i < U.m) :
    Long (U.P i) ↔ Long (U.P 0) := by
  induction i with
  | zero => exact Iff.rfl
  | succ i ih =>
    have hj := (inner U (i := i) hi).1
    have h1 := neighbor_two U (i := i) (by omega) hj (Or.inr rfl)
    have h2 := neighbor_two U hi hj (Or.inl (by omega))
    refine Iff.trans ?_ (ih (by omega))
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2
    · exact iff_of_true h2.1 h1.1
    · exact False.elim (h1.2.1 h2.2.1)
    · exact False.elim (h2.2.1 h1.2.1)
    · exact iff_of_false h2.1 h1.1

theorem dual_touches (U : Path 2) :
    Touches U.P U.D U.m U.n U.a ∨ Touches U.D U.P U.n U.m (1-U.a) := by
  by_cases h : Long (U.P 0)
  · left
    intro i hi j hj hn Z hz
    have hp := (long_uniform U hi).mpr h
    rcases neighbor_two U hi hj hn with hx|hx
    · exact full_sub hx.2.2.1 hx.2.2.2 hz
    · exact False.elim (hx.1 hp)
  · right
    intro j hj i hi hn Z hz
    have hp := mt (long_uniform U hi).mp h
    have ha := U.a_le
    have hn' : Neighbor U.a i j := by unfold Neighbor at hn ⊢; omega
    rcases neighbor_two U hi hj hn' with hx|hx
    · exact False.elim (hp hx.1)
    · exact full_sub hx.2.2.1 hx.2.2.2 hz

theorem double_bound (U : Path 2) (hy : #Y ≤ K) (hx : #X ≤ K) :
    drift U Y - drift U X ≤ (K : ℤ) := by
  rcases dual_touches U with hf|hf
  · exact long_bound hf U.size (count_budget U.pos U.pos_key hy) (count_budget U.neg U.neg_key hx)
  · have ha := U.a_le
    have hb := U.b_le
    have hn := U.size
    have hs : U.m+1 = U.n+(1-U.a)+(1-U.b) := by omega
    have hfg := long_bound hf hs (count_budget U.neg U.neg_key hx) (count_budget U.pos U.pos_key hy)
    unfold drift change
    unfold change at hfg
    omega

theorem zero_drift (hz : #Z ≤ 0) : drift T Z = 0 := by
  have hp := count_budget T.pos T.pos_key hz
  have hd := count_budget T.neg T.neg_key hz
  unfold drift change
  omega

/-! A single path can have amplitude K+2. It is a component of a correction,
not by itself a mass-preserving correction. -/

def extraP : Arcs := fun i =>
  if i = 0 then (5,6) else if i = 1 then (4,4) else if i = 2 then (2,2) else (0,1)

def extraD : Arcs := fun j =>
  if j = 0 then (5,5) else if j = 1 then (4,6) else if j = 2 then (2,4)
  else if j = 3 then (0,2) else (1,1)

def examplePath : Path 3 where
  P := extraP
  D := extraD
  m := 4
  n := 5
  a := 1
  b := 1
  a_le := by decide
  b_le := by decide
  nonempty := by decide
  size := by decide
  pos := by unfold Legal; decide
  neg := by unfold Legal; decide
  pos_key := by unfold Distinct; decide
  neg_key := by unfold Distinct; decide
  joinL := by decide
  joinR := by decide
  no_cancel := by decide
  no_skip := by
    intro i j hi hj
    have hi' : i < 4 := by omega
    have hh : ∀ u < 4, ∀ v < 4, u < v → ¬Legal 3 ((extraP u).1,(extraP v).2) := by
      unfold Legal
      decide
    exact hh i hi' j hj hi

theorem full_finite (Z : Choice) (c : Cell) :
    Full Z c ↔ ∀ i < c.2 + 1, c.1 ≤ i → i ∈ Z := by
  exact ⟨fun h i hi hl => h i hl (by omega),fun h i hl hi => h i (by omega) hl⟩

theorem counterexample :
    #({1,5}:Choice) = 2 ∧ #({2,4}:Choice) = 2 ∧
    drift examplePath {1,5} = -2 ∧ drift examplePath {2,4} = 2 ∧
    2+1 < drift examplePath {2,4} - drift examplePath {1,5} := by
  unfold drift change count hits
  simp only [examplePath]
  simp_rw [full_finite]
  decide

/-! A signed correction is essential. It vanishes after aggregation. -/

def coeff (h K : ℕ) : ℕ :=
  if K = 0 then 0 else if h = 1 then 1 else if h = 2 then K else K + 1

def adjust (T : Path h) (K : ℕ) : ℤ :=
  if K = 0 ∨ h = 1 ∨ h = 2 then 0 else (T.n : ℤ) - T.m

theorem net_arcs : (T.n : ℤ) - T.m = T.a + (T.b:ℤ) - 1 := by
  have hs := T.size
  omega

theorem calibrated (hy : #Y ≤ K) (hx : #X ≤ K) :
    drift T Y - drift T X ≤ (coeff h K : ℤ) + adjust T K := by
  by_cases hk : K = 0
  · subst K
    simp [coeff,adjust,zero_drift T hx,zero_drift T hy]
  by_cases h1 : h = 1
  · subst h
    simpa [coeff,adjust,hk] using singleton_bound T X Y
  by_cases h2 : h = 2
  · subst h
    simpa [coeff,adjust,hk] using double_bound T hy hx
  simp only [coeff,adjust,hk,h1,h2,or_self,ite_false]
  have he := net_arcs T
  have hpath := path_bound T hy hx
  omega

/-! Piecewise table corrections. Changes are given per cell, before any
choice or payoff is specified. A single corrected table works for all choices. -/

variable {R : Type*} [Field R] {Ω : Finset Cell} {p q : Cell → R} {d : R}

def tally (P : Arcs) (m : ℕ) (c : Cell) : R :=
  ∑ i ∈ range m, if P i = c then 1 else 0

def value (Ω : Finset Cell) (p f : Cell → R) := ∑ c ∈ Ω, p c * f c

def mark (Z : Choice) (c : Cell) : R := if Full Z c then 1 else 0

def score (Ω : Finset Cell) (p : Cell → R) (Z : Choice) := value Ω p (mark Z)

structure Flow (Ω : Finset Cell) (h : ℕ) (d : R) (p q : Cell → R) where
  num : ℕ
  path : Fin num → Path h
  weight : Fin num → R
  amount : ∑ i, weight i = d / 2
  insideP : ∀ i, ∀ k < (path i).m, (path i).P k ∈ Ω
  insideD : ∀ i, ∀ k < (path i).n, (path i).D k ∈ Ω
  cell : ∀ c ∈ Ω, q c - p c =
    ∑ i, weight i * (tally (path i).P (path i).m c - tally (path i).D (path i).n c)

variable (F : Flow Ω h d p q)

theorem tally_value (hin : ∀ i < m, P i ∈ Ω) (f : Cell → R) :
    (∑ c ∈ Ω, tally P m c * f c) = ∑ i ∈ range m, f (P i) := by
  simp only [tally,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  simp [ite_mul,hin i (mem_range.mp hi)]

theorem flow_value (f : Cell → R) :
    value Ω q f - value Ω p f =
    ∑ i, F.weight i * ((∑ k ∈ range (F.path i).m, f ((F.path i).P k)) -
                       (∑ k ∈ range (F.path i).n, f ((F.path i).D k))) := by
  unfold value
  rw [← sum_sub_distrib]
  calc
    _ = ∑ c ∈ Ω, (∑ i, F.weight i *
        (tally (F.path i).P (F.path i).m c - tally (F.path i).D (F.path i).n c)) * f c := by
      refine sum_congr rfl fun c hc => ?_
      rw [← sub_mul,F.cell c hc]
    _ = _ := by
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp only [mul_assoc,← mul_sum,sub_mul,sum_sub_distrib,
        tally_value (F.insideP i),tally_value (F.insideD i)]

theorem mark_count (Z : Choice) (P : Arcs) (m : ℕ) :
    (∑ i ∈ range m, (mark Z (P i) : R)) = (count P m Z : R) := by
  unfold mark count hits
  rw [← sum_filter]
  simp

theorem flow_score (Z : Choice) :
    score Ω q Z - score Ω p Z = ∑ i, F.weight i * (drift (F.path i) Z : R) := by
  rw [score,score,flow_value F]
  simp only [mark_count,drift,change,Int.cast_sub,Int.cast_natCast]

theorem conserved (he : ∑ c ∈ Ω, q c = ∑ c ∈ Ω, p c) :
    ∑ i, F.weight i * (((F.path i).m : R) - (F.path i).n) = 0 := by
  have htotal := flow_value F (fun _ => 1)
  simp only [value,mul_one,sum_const,card_range,nsmul_eq_mul,he,sub_self] at htotal
  exact htotal.symm

theorem cancellation (he : ∑ c ∈ Ω, q c = ∑ c ∈ Ω, p c) (K : ℕ) :
    ∑ i, F.weight i * (adjust (F.path i) K : R) = 0 := by
  by_cases h0 : K = 0 ∨ h = 1 ∨ h = 2
  · simp [adjust,h0]
  have hc := conserved F he
  simp only [adjust,h0,ite_false,Int.cast_sub,Int.cast_natCast,mul_sub,sum_sub_distrib] at hc ⊢
  exact sub_eq_zero.mpr (sub_eq_zero.mp hc).symm

theorem endpoint_average (he : ∑ c ∈ Ω, q c = ∑ c ∈ Ω, p c) :
    ∑ i, F.weight i * (((F.path i).a : R) + (F.path i).b) = d/2 := by
  have hh : ∀ i, (((F.path i).a : R) + (F.path i).b) =
      1 - (((F.path i).m : R) - (F.path i).n) := by
    intro i
    have hi := congrArg (fun z : ℕ => (z:R)) (F.path i).size
    simp only [Nat.cast_add,Nat.cast_one] at hi
    linear_combination -hi
  have hc := conserved F he
  simp only [hh,mul_sub,mul_one,sum_sub_distrib,F.amount] at hc ⊢
  rw [hc, sub_zero]

variable [LinearOrder R] [IsStrictOrderedRing R]

theorem summed_bound (he : ∑ c ∈ Ω, q c = ∑ c ∈ Ω, p c)
    (hw : ∀ i, 0 ≤ F.weight i) (hy : #Y ≤ K) (hx : #X ≤ K) :
    (score Ω q Y - score Ω p Y) - (score Ω q X - score Ω p X) ≤
      (coeff h K : R) * d / 2 := by
  rw [flow_score F Y, flow_score F X, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i, F.weight i * ((coeff h K : R) + (adjust (F.path i) K : R)) := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (hw i)
      have hi := (Int.cast_le (R := R)).mpr (calibrated (F.path i) hy hx)
      simpa only [Int.cast_sub,Int.cast_add,Int.cast_natCast] using hi
    _ = _ := by
      simp only [mul_add,sum_add_distrib,cancellation F he K,add_zero,← sum_mul,F.amount]
      ring

theorem comparison_bound (he : ∑ c ∈ Ω, q c = ∑ c ∈ Ω, p c)
    (hw : ∀ i, 0 ≤ F.weight i) (hy : #Y ≤ K) (hx : #X ≤ K) :
    (score Ω p Y - score Ω p X) - (score Ω q Y - score Ω q X) ≤
      (coeff h K : R) * d / 2 := by
  linarith only [summed_bound F he hw hx hy]

/-! The adversary chooses a table and a feasible comparator before the draw. -/

variable {I A B : Type*} [Fintype I] {act : I → Choice} {π : I → R}

def Prob (π : I → R) : Prop := (∀ i, 0 ≤ π i) ∧ (∑ i, π i) = 1

def Normal (Ω : Finset Cell) (p : Cell → R) : Prop :=
  (∀ c ∈ Ω, 0 ≤ p c) ∧ (∑ c ∈ Ω, p c) = 1

def gain (Ω : Finset Cell) (p : Cell → R) (act : I → Choice) (π : I → R) (j : I) :=
  score Ω p (act j) - ∑ i, π i * score Ω p (act i)

omit [IsStrictOrderedRing R] in
theorem gain_mix (hp : Prob π) (j : I) (p : Cell → R) (act : I → Choice) :
    gain Ω p act π j = ∑ i, π i * (score Ω p (act j) - score Ω p (act i)) := by
  simp only [gain,mul_sub,sum_sub_distrib,← sum_mul,hp.2,one_mul]

theorem expectation_le {f : I → R} {r : R} (hπ : Prob π) (hf : ∀ i, f i ≤ r) :
    ∑ i, π i * f i ≤ r := by
  calc
    _ ≤ ∑ i, π i * r := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hπ.1 i)
    _ = r := by rw [← sum_mul,hπ.2,one_mul]

theorem gain_bound (he : ∑ c ∈ Ω, q c = ∑ c ∈ Ω, p c) (hw : ∀ i, 0 ≤ F.weight i)
    (ha : ∀ i, #(act i) ≤ K) (hπ : Prob π) (j : I) :
    gain Ω p act π j - gain Ω q act π j ≤ (coeff h K : R)*d/2 := by
  rw [gain_mix hπ,gain_mix hπ,← sum_sub_distrib]
  simp_rw [← mul_sub]
  exact expectation_le hπ fun i => comparison_bound F he hw (ha j) (ha i)

def Peak (Ω : Finset Cell) (src : A → Cell → R) (act : I → Choice)
    (π : I → R) (U : R) : Prop :=
  (∀ t j, gain Ω (src t) act π j ≤ U) ∧ ∃ t j, gain Ω (src t) act π j = U

def Repair (Ω : Finset Cell) (h : ℕ) (d : R) (src : A → Cell → R) (dst : B → Cell → R) : Prop :=
  ∀ t, ∃ s, ∃ F : Flow Ω h d (src t) (dst s), ∀ i, 0 ≤ F.weight i

variable {src : A → Cell → R} {dst : B → Cell → R} {U V : R}

theorem score_bounds (hp : Normal Ω p) (Z : Choice) :
    0 ≤ score Ω p Z ∧ score Ω p Z ≤ 1 := by
  simp only [score,value,mark,mul_ite,mul_one,mul_zero]
  constructor
  · refine sum_nonneg fun c hc => ?_
    split
    · exact hp.1 c hc
    · exact le_rfl
  · refine (le_trans ?_ hp.2.le)
    refine sum_le_sum fun c hc => ?_
    split
    · exact le_rfl
    · exact hp.1 c hc

theorem peak_bounds (hn : ∀ t, Normal Ω (src t)) (hp : Prob π)
    (hu : Peak Ω src act π U) : 0 ≤ U ∧ U ≤ 1 := by
  obtain ⟨t,j,he⟩ := hu.2
  constructor
  · have h := expectation_le hp (hu.1 t)
    simp only [gain,mul_sub,sum_sub_distrib,← sum_mul,hp.2,one_mul,sub_self] at h
    exact h
  · rw [← he,gain]
    refine le_trans (sub_le_self _ ?_) (score_bounds (hn t) (act j)).2
    exact sum_nonneg fun i _ => mul_nonneg (hp.1 i) (score_bounds (hn t) (act i)).1

theorem peak_oneway (hs : ∀ t, Normal Ω (src t)) (ht : ∀ t, Normal Ω (dst t))
    (ha : ∀ i, #(act i) ≤ K) (hπ : Prob π) (hrepair : Repair Ω h d src dst)
    (hu : Peak Ω src act π U) (hv : Peak Ω dst act π V) :
    U - V ≤ (coeff h K : R)*d/2 := by
  obtain ⟨t,j,he⟩ := hu.2
  obtain ⟨s,f,hw⟩ := hrepair t
  have hn := (ht s).2.trans (hs t).2.symm
  have hl := gain_bound f hn hw ha hπ j
  exact le_trans (sub_le_sub he.ge (hv.1 s j)) hl

/-- Worst-case regret changes by at most min(1,c(h,K)d/2). The transport
witness for each source table is chosen before either pure action. -/
theorem stability (hs : ∀ t, Normal Ω (src t)) (ht : ∀ t, Normal Ω (dst t))
    (ha : ∀ i, #(act i) ≤ K) (hπ : Prob π) (hf : Repair Ω h d src dst)
    (hb : Repair Ω h d dst src) (hu : Peak Ω src act π U) (hv : Peak Ω dst act π V) :
    |U-V| ≤ min 1 ((coeff h K : R)*d/2) := by
  have a := peak_bounds hs hπ hu
  have b := peak_bounds ht hπ hv
  have f := peak_oneway hs ht ha hπ hf hu hv
  have g := peak_oneway ht hs ha hπ hb hv hu
  refine le_min (abs_le.mpr ⟨?_,?_⟩) (abs_le.mpr ⟨?_,f⟩)
  · linarith only [a.1,b.2]
  · linarith only [a.2,b.1]
  · linarith only [g]

/-- The fixed-policy estimate passes to attained minima. -/
theorem optimum_stability {u v : (I → R) → R} {π' : I → R}
    (hs : ∀ t, Normal Ω (src t)) (ht : ∀ t, Normal Ω (dst t))
    (ha : ∀ i, #(act i) ≤ K) (hf : Repair Ω h d src dst) (hb : Repair Ω h d dst src)
    (hu : ∀ w, Prob w → Peak Ω src act w (u w)) (hv : ∀ w, Prob w → Peak Ω dst act w (v w))
    (hπ : Prob π) (hπ' : Prob π') (hmin : ∀ w, Prob w → u π ≤ u w)
    (hmin' : ∀ w, Prob w → v π' ≤ v w) :
    |u π - v π'| ≤ min 1 ((coeff h K : R)*d/2) := by
  have h1 := abs_le.mp (stability hs ht ha hπ hf hb (hu π hπ) (hv π hπ))
  have h2 := abs_le.mp (stability hs ht ha hπ' hf hb (hu π' hπ') (hv π' hπ'))
  exact abs_le.mpr ⟨h1.1.trans (sub_le_sub le_rfl (hmin' π hπ)),
    (sub_le_sub (hmin π' hπ') le_rfl).trans h2.2⟩

#print axioms hit_iff
#print axioms count_length
#print axioms count_budget
#print axioms full_sub
#print axioms full_count
#print axioms inner
#print axioms local_direction
#print axioms no_turn
#print axioms monotone_path
#print axioms rising_between
#print axioms one_unpaired
#print axioms pair_around_miss
#print axioms rising_swing
#print axioms falling_pair
#print axioms path_bound
#print axioms path_amplitude
#print axioms singleton_length
#print axioms singleton_bound
#print axioms touches_inside
#print axioms touches_end
#print axioms long_bound
#print axioms neighbor_two
#print axioms long_uniform
#print axioms dual_touches
#print axioms double_bound
#print axioms zero_drift
#print axioms full_finite
#print axioms counterexample
#print axioms net_arcs
#print axioms calibrated
#print axioms tally_value
#print axioms flow_value
#print axioms mark_count
#print axioms flow_score
#print axioms conserved
#print axioms cancellation
#print axioms endpoint_average
#print axioms summed_bound
#print axioms comparison_bound
#print axioms gain_mix
#print axioms expectation_le
#print axioms gain_bound
#print axioms score_bounds
#print axioms peak_bounds
#print axioms peak_oneway
#print axioms stability
#print axioms optimum_stability

end PathStability
end
