import IsolatedGain
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Field.Basic

/-! Exact single-pass regret, forced isolation, and three-tail-state dynamic programming. -/

namespace Packing

open Finset IsolatedGain
open scoped Classical

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {M W : Weights R} {z : ℤ → R} {X Y : Set ℤ} {n m : ℕ}

/-- Bonus weights vanish outside the interior of the zero-based document. -/
def Interior (n : ℕ) (z : ℤ → R) : Prop :=
  ∀ i, (i ≤ 0 ∨ (n : ℤ) ≤ i+1) → z i = 0

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem signed_inside (hm : Inside n M) (hz : Interior n z) :
    Inside n (update M z) := by
  constructor
  · intro i hi
    simp only [update,hm.single i hi,hz i (by omega),add_zero]
  · intro i hi
    simp only [update,hm.pair i hi,hz i (by omega),hz (i+1) (by omega),add_zero,sub_zero]
  · intro i hi
    simp only [update,hm.triple i hi,hz i hi,add_zero]

/- No pair-capacity hypothesis is needed for this signed table identity. -/
omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem signed_score (M : Weights R) (hz : Interior n z) (X : Set ℤ) :
    score n (update M z) X = score n M X + ∑ t ∈ range n, gain z X t := by
  have he : score n (update M z) X - score n M X = ∑ t ∈ range n, gain z X t := by
    rw [score,score,← Finset.sum_sub_distrib]
    calc
      _ = ∑ t ∈ range n, (gain z X t + (boundary z X t - boundary z X (↑(t+1)))) := by
        apply Finset.sum_congr rfl
        intro t _
        simp only [Int.natCast_add,Int.natCast_one,row_change]
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_range_sub' (fun t : ℕ => boundary z X t)]
        simp [boundary,hz 0 (by omega),hz n (by omega)]
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp he

theorem score_nonneg (hn : Nonneg M) (n : ℕ) (X : Set ℤ) : 0 ≤ score n M X := by
  have hb (i : ℤ) : (0 : R) ≤ bit X i := by
    unfold bit
    split <;> simp
  apply Finset.sum_nonneg
  intro i _
  exact add_nonneg (add_nonneg (mul_nonneg (hn i).1 (hb _))
    (mul_nonneg (mul_nonneg (hn i).2.1 (hb _)) (hb _)))
    (mul_nonneg (mul_nonneg (mul_nonneg (hn i).2.2 (hb _)) (hb _)) (hb _))

def total (n : ℕ) (M : Weights R) : R :=
  ∑ t ∈ range n, (M.single t + M.pair t + M.triple t)

theorem score_le_total (hn : Nonneg M) (n : ℕ) (X : Set ℤ) :
    score n M X ≤ total n M := by
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hs,hp,ht⟩ := hn (i : ℤ)
  by_cases h : (i : ℤ) ∈ X <;> by_cases h₁ : (i : ℤ)-1 ∈ X <;>
    by_cases h₂ : (i : ℤ)+1 ∈ X <;> simp [row,bit,h,h₁,h₂] <;> linarith

theorem signed_score_nonneg (hn : Nonneg M) (hz : Interior n z)
    (hp : ∀ i, 0 ≤ z i) (X : Set ℤ) : 0 ≤ score n (update M z) X := by
  rw [signed_score M hz]
  apply add_nonneg (score_nonneg hn n X)
  apply Finset.sum_nonneg
  intro i _
  unfold gain
  split
  · exact hp _
  · exact le_rfl

/-- Terms from a pair and triple ending at the same physical position. -/
noncomputable def carry (M : Weights R) (X : Set ℤ) (i : ℤ) : R :=
  M.pair (i-1) * bit X (i-1) * bit X i +
    M.triple (i-1) * bit X (i-2) * bit X (i-1) * bit X i

noncomputable def ending (M : Weights R) (X : Set ℤ) (i : ℤ) : R :=
  M.single i * bit X i + carry M X i

noncomputable def prefixScore (m : ℕ) (M : Weights R) (X : Set ℤ) : R :=
  ∑ t ∈ range m, ending M X t

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem row_ending (M : Weights R) (X : Set ℤ) (i : ℤ) :
    row M X i = ending M X i + (carry M X (i+1) - carry M X i) := by
  simp only [row,ending,carry,add_sub_cancel_right,show i+1-2 = i-1 by omega]
  ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem score_eq_prefix (hm : Inside n M) (X : Set ℤ) :
    score n M X = prefixScore n M X := by
  calc
    _ = ∑ t ∈ range n, (ending M X t + (carry M X (↑(t+1)) - carry M X t)) := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [Int.natCast_add,Int.natCast_one,row_ending]
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_range_sub (fun t : ℕ => carry M X t)]
      simp [prefixScore,carry,hm.pair (-1) (by omega),hm.triple (-1) (by omega),
        hm.pair (n-1) (by omega),hm.triple (n-1) (by omega)]

def cut (m : ℕ) (X : Set ℤ) : Set ℤ := {i | i < (m : ℤ) ∧ i ∈ X}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem bit_cut (X : Set ℤ) {i : ℤ} (hi : i < (m : ℤ)) :
    bit (R := R) (cut m X) i = bit X i := by
  simp [bit,cut,hi]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem prefix_eq_cut (hm : Inside n M) (hle : m ≤ n) (X : Set ℤ) :
    prefixScore m M X = score n M (cut m X) := by
  rw [score_eq_prefix hm]
  calc
    _ = prefixScore m M (cut m X) := by
      apply Finset.sum_congr rfl
      intro t ht
      have hi := mem_range.mp ht
      simp only [ending,carry,bit_cut X (m := m) (i := t) (by omega),
        bit_cut X (m := m) (i := t-1) (by omega),bit_cut X (m := m) (i := t-2) (by omega)]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono hle)
      intro t _ ht
      have hi : ¬ (t : ℤ) < m := by
        rw [mem_range] at ht
        omega
      have h0 : bit (R := R) (cut m X) t = 0 := by simp [bit,cut,hi]
      simp [ending,carry,h0]

theorem signed_prefix_nonneg (hn : Nonneg M) (hm : Inside n M) (hz : Interior n z)
    (hp : ∀ i, 0 ≤ z i) (hle : m ≤ n) (X : Set ℤ) :
    0 ≤ prefixScore m (update M z) X := by
  rw [prefix_eq_cut (signed_inside hm hz) hle]
  exact signed_score_nonneg hn hz hp _

section Oracle

variable {K : Finset (Set ℤ)}

noncomputable def bonus (M : Weights R) (X : Set ℤ) (i : ℤ) : R :=
  if Isolated X i then 0 else min (M.pair (i-1)) (M.pair i)

noncomputable def rival (M : Weights R) (X : Set ℤ) : Weights R :=
  update M (bonus M X)

omit [IsStrictOrderedRing R] in
theorem bonus_nonneg (hn : Nonneg M) (X : Set ℤ) (i : ℤ) : 0 ≤ bonus M X i := by
  unfold bonus
  split
  · exact le_rfl
  · exact le_min (hn _).2.1 (hn _).2.1

omit [IsStrictOrderedRing R] in
theorem bonus_interior (hn : Nonneg M) (hm : Inside n M) (X : Set ℤ) :
    Interior n (bonus M X) := by
  intro i hi
  apply le_antisymm _ (bonus_nonneg hn X i)
  unfold bonus
  split
  · exact le_rfl
  · rcases hi with h|h
    · exact (min_le_left _ _).trans (hm.pair (i-1) (by omega)).le
    · exact (min_le_right _ _).trans (hm.pair i (by omega)).le

omit [IsStrictOrderedRing R] in
theorem bonus_identity (M : Weights R) (X Y : Set ℤ) (i : ℤ) :
    gain (bonus M X) Y i = best M.pair Y X i := by
  by_cases hx : Isolated X i <;> by_cases hy : Isolated Y i <;>
    simp [gain,bonus,best,Advantage,hx,hy]

omit [IsStrictOrderedRing R] in
theorem rival_score (hn : Nonneg M) (hm : Inside n M) (X Y : Set ℤ) :
    score n (rival M X) Y - score n M X = gap n M Y X + envelope n M.pair Y X := by
  unfold rival
  rw [signed_score M (bonus_interior hn hm X)]
  simp only [bonus_identity,gap,envelope]
  ring

theorem rival_prefix_nonneg (hn : Nonneg M) (hm : Inside n M) (hle : m ≤ n) (X Y : Set ℤ) :
    0 ≤ prefixScore m (rival M X) Y :=
  signed_prefix_nonneg hn hm (bonus_interior hn hm X) (bonus_nonneg hn X) hle Y

/-- A single maximization of the signed rival table both upper-bounds and attains
the maximum gap over every admissible opponent and every compatible distribution. -/
theorem one_pass (hn : Nonneg M) (hm : Inside n M) (hc : Canonical M)
    (X : Set ℤ) (hy : Y ∈ K) (hmax : ∀ V ∈ K, score n (rival M X) V ≤ score n (rival M X) Y) :
    (∀ V ∈ K, ∀ W, Compatible n M W →
      gap n W V X ≤ score n (rival M X) Y - score n M X) ∧
    (∃ V ∈ K, ∃ W, Compatible n M W ∧
      gap n W V X = score n (rival M X) Y - score n M X) := by
  constructor
  · intro V hv W hw
    have h := (gap_bounds hm hc hw V X).2
    rw [← rival_score hn hm X V] at h
    exact h.trans (sub_le_sub (hmax V hv) le_rfl)
  · rw [rival_score hn hm X Y]
    exact ⟨Y,hy,gap_maximum hn hm Y X⟩

noncomputable def regret (n : ℕ) (M : Weights R) (K : Finset (Set ℤ))
    (hk : K.Nonempty) (X : Set ℤ) : R :=
  K.sup' hk fun V => gap n M V X + envelope n M.pair V X

theorem regret_eq (hn : Nonneg M) (hm : Inside n M) (X : Set ℤ) (hk : K.Nonempty)
    (hy : Y ∈ K) (hmax : ∀ V ∈ K, score n (rival M X) V ≤ score n (rival M X) Y) :
    regret n M K hk X = score n (rival M X) Y - score n M X := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro V hv
    rw [← rival_score hn hm X V]
    exact sub_le_sub (hmax V hv) le_rfl
  · rw [rival_score hn hm X Y]
    exact Finset.le_sup' (fun V => gap n M V X + envelope n M.pair V X) hy

end Oracle

section Forced

variable {T : Finset ℕ} {p : R} {K : Finset (Set ℤ)}

def Inner (n : ℕ) (T : Finset ℕ) : Prop := ∀ i ∈ T, 0 < i ∧ i+1 < n

def Forced (T : Finset ℕ) (X : Set ℤ) : Prop := ∀ i ∈ T, Isolated X i

noncomputable def force (T : Finset ℕ) (p : R) (i : ℤ) : R :=
  if 0 ≤ i ∧ i.toNat ∈ T then p else 0

noncomputable def forcedTable (M : Weights R) (T : Finset ℕ) (p : R) : Weights R :=
  update M (force T p)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem force_interior (h : Inner n T) (p : R) : Interior n (force T p) := by
  intro i hi
  apply ite_eq_right
  rintro ⟨h0,hT⟩
  obtain ⟨hl,hr⟩ := h _ hT
  omega

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem forced_score (M : Weights R) (h : Inner n T) (p : R) (X : Set ℤ) :
    score n (forcedTable M T p) X =
      score n M X + ((T.filter fun i : ℕ => Isolated X i).card : R) * p := by
  unfold forcedTable
  rw [signed_score M (force_interior h p)]
  congr 1
  let D := T.filter fun i : ℕ => Isolated X i
  have hs : D ⊆ range n := by
    intro i hi
    have hr := (h i (mem_filter.mp hi).1).2
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ i ∈ D, gain (force T p) X i := by
      symm
      apply Finset.sum_subset hs
      intro i _ hi
      by_cases hh : Isolated X i
      · have ht : i ∉ T := fun hiT => hi (mem_filter.mpr ⟨hiT,hh⟩)
        simp [gain,force,hh,ht]
      · simp [gain,hh]
    _ = ∑ _i ∈ D, p := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨ht,hh⟩ := mem_filter.mp hi
      simp [gain,force,hh,ht]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem forced_full (M : Weights R) (h : Inner n T) (p : R) (hf : Forced T X) :
    score n (forcedTable M T p) X = score n M X + (T.card : R) * p := by
  rw [forced_score M h,Finset.filter_true_of_mem hf]

theorem force_threshold (hn : Nonneg M) (h : Inner n T) (hp : total n M < p) (X : Set ℤ) :
    (T.card : R) * p ≤ score n (forcedTable M T p) X ↔ Forced T X := by
  constructor
  · intro ht
    by_contra hf
    let D := T.filter fun i : ℕ => Isolated X i
    have hc : D.card < T.card := by
      apply lt_of_le_of_ne (Finset.card_filter_le _ _)
      exact fun he => hf (Finset.card_filter_eq_iff.mp he)
    have hcast : (D.card : R) + 1 ≤ (T.card : R) := by
      exact_mod_cast (show D.card + 1 ≤ T.card from hc)
    have hs := score_le_total hn n X
    have hp0 := ((score_nonneg hn n X).trans hs).trans hp.le
    have hmul := mul_le_mul_of_nonneg_right hcast hp0
    rw [forced_score M h] at ht
    change (T.card : R) * p ≤ score n M X + (D.card : R) * p at ht
    linarith only [ht,hmul,hs,hp]
  · intro hf
    rw [forced_full M h p hf]
    exact le_add_of_nonneg_left (score_nonneg hn n X)

theorem forced_solver (hn : Nonneg M) (h : Inner n T) (hp : total n M < p)
    (hx : X ∈ K) (hmax : ∀ Y ∈ K, score n (forcedTable M T p) Y ≤ score n (forcedTable M T p) X) :
    ((∃ Y ∈ K, Forced T Y) ↔ (T.card : R) * p ≤ score n (forcedTable M T p) X) ∧
    ((∃ Y ∈ K, Forced T Y) → Forced T X ∧ ∀ Y ∈ K, Forced T Y → score n M Y ≤ score n M X) := by
  have hforce : (∃ Y ∈ K, Forced T Y) → Forced T X := by
    rintro ⟨Y,hy,hf⟩
    exact (force_threshold hn h hp X).mp (((force_threshold hn h hp Y).mpr hf).trans (hmax Y hy))
  constructor
  · exact ⟨fun he => (force_threshold hn h hp X).mpr (hforce he),
      fun ht => ⟨X,hx,(force_threshold hn h hp X).mp ht⟩⟩
  · intro he
    refine ⟨hforce he,?_⟩
    intro Y hy hf
    have hcmp := hmax Y hy
    rw [forced_full M h p hf,forced_full M h p (hforce he)] at hcmp
    exact le_of_add_le_add_right hcmp

end Forced

section DynamicProgramming

/-- For the previous suffix of selected positions the value 2 means at least two. -/
structure Key where
  count : ℕ
  cost : ℕ
  tail : Fin 3

structure Cell (R : Type*) where
  key : Key
  value : R

variable {c : ℕ → ℕ} {k b : ℕ} {u v w : Cell R} {D : Finset (Cell R)}

def Clean (X : Set ℤ) : Prop := ∀ i ∈ X, 0 ≤ i

noncomputable def indexAt (m : ℕ) (c : ℕ → ℕ) (X : Set ℤ) : Key where
  count := ∑ t ∈ range m, if (t : ℤ) ∈ X then 1 else 0
  cost := ∑ t ∈ range m, if (t : ℤ) ∈ X then c t else 0
  tail := if (m : ℤ)-1 ∈ X then (if (m : ℤ)-2 ∈ X then 2 else 1) else 0

noncomputable def observed (m : ℕ) (M : Weights R) (c : ℕ → ℕ) (X : Set ℤ) : Cell R :=
  ⟨indexAt m c X,prefixScore m M X⟩

def origin (R : Type*) [Zero R] : Cell R := ⟨⟨0,0,0⟩,0⟩

def increment (M : Weights R) (m : ℕ) (q : Fin 3) : R :=
  M.single m + (if q = 0 then 0 else M.pair (m-1)) +
    (if q = 2 then M.triple (m-1) else 0)

def step (M : Weights R) (c : ℕ → ℕ) (m : ℕ) (take : Bool) (u : Cell R) : Cell R :=
  if take then
    ⟨⟨u.key.count+1,u.key.cost+c m,if u.key.tail = 0 then 1 else 2⟩,
      u.value + increment M m u.key.tail⟩
  else ⟨⟨u.key.count,u.key.cost,0⟩,u.value⟩

noncomputable def decision (X : Set ℤ) (m : ℕ) : Bool := decide ((m : ℤ) ∈ X)

def assign (X : Set ℤ) (m : ℕ) (take : Bool) : Set ℤ :=
  {i | if i = (m : ℤ) then take = true else i ∈ X}

def Fits (k b : ℕ) (u : Cell R) : Prop := u.key.count ≤ k ∧ u.key.cost ≤ b

def Dominates (v u : Cell R) : Prop := v.key = u.key ∧ u.value ≤ v.value

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem observed_start (M : Weights R) (c : ℕ → ℕ) (h : Clean X) :
    observed 0 M c X = origin R := by
  have hh : (-1 : ℤ) ∉ X := fun hi => (by omega : ¬ (0 : ℤ) ≤ -1) (h _ hi)
  simp [observed,indexAt,prefixScore,origin,hh]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem observed_next (M : Weights R) (c : ℕ → ℕ) (X : Set ℤ) (m : ℕ) :
    observed (m+1) M c X = step M c m (decision X m) (observed m M c X) := by
  by_cases h : (m : ℤ) ∈ X <;> by_cases h1 : (m : ℤ)-1 ∈ X <;>
    by_cases h2 : (m : ℤ)-2 ∈ X <;>
    simp [observed,indexAt,prefixScore,Finset.sum_range_succ,ending,carry,bit,
      step,decision,increment,show (m : ℤ)+1-2 = (m : ℤ)-1 by omega,h,h1,h2,add_assoc]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem observed_congr (M : Weights R) (c : ℕ → ℕ)
    (h : ∀ i, i < (m : ℤ) → (i ∈ X ↔ i ∈ Y)) :
    observed m M c X = observed m M c Y := by
  have hkey : indexAt m c X = indexAt m c Y := by
    unfold indexAt
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hlt := mem_range.mp hi
      rw [h i (by omega)]
    · apply Finset.sum_congr rfl
      intro i hi
      have hlt := mem_range.mp hi
      rw [h i (by omega)]
    · rw [h _ (by omega),h _ (by omega)]
  have hv : prefixScore m M X = prefixScore m M Y := by
    apply Finset.sum_congr rfl
    intro i hi
    have hlt := mem_range.mp hi
    simp only [ending,carry,bit,h i (by omega),h ((i : ℤ)-1) (by omega),h ((i : ℤ)-2) (by omega)]
  rw [observed,observed,hkey,hv]

theorem assign_clean (h : Clean X) (m : ℕ) (take : Bool) : Clean (assign X m take) := by
  intro i hi
  by_cases he : i = (m : ℤ)
  · omega
  · exact h i (by simpa [assign,he] using hi)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem step_reachable (M : Weights R) (c : ℕ → ℕ) (m : ℕ) (take : Bool) (X : Set ℤ) :
    observed (m+1) M c (assign X m take) = step M c m take (observed m M c X) := by
  have hd : decision (assign X m take) m = take := by cases take <;> simp [decision,assign]
  rw [observed_next,hd]
  have ho : observed m M c (assign X m take) = observed m M c X := by
    apply observed_congr
    intro i hi
    simp [assign,hi.ne]
  rw [ho]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem step_fits (take : Bool) (h : Fits k b (step M c m take u)) : Fits k b u := by
  cases take <;> simp [step,Fits] at h ⊢ <;> omega

theorem dominates_step (M : Weights R) (c : ℕ → ℕ) (m : ℕ) (take : Bool)
    (h : Dominates v u) : Dominates (step M c m take v) (step M c m take u) := by
  obtain ⟨hk,hv⟩ := h
  cases take <;> simp only [Dominates,step,Bool.false_eq_true,ite_false,ite_true,hk]
  · exact ⟨trivial,hv⟩
  · exact ⟨trivial,add_le_add_left hv _⟩

noncomputable def proposals (M : Weights R) (c : ℕ → ℕ) (k b m : ℕ) (D : Finset (Cell R)) :
    Finset (Cell R) :=
  ((D.image (step M c m false)) ∪ (D.image (step M c m true))).filter (Fits k b)

noncomputable def keepBest (D : Finset (Cell R)) : Finset (Cell R) :=
  D.filter fun u => ∀ v ∈ D, v.key = u.key → v.value ≤ u.value

noncomputable def layer (M : Weights R) (c : ℕ → ℕ) (k b : ℕ) : ℕ → Finset (Cell R)
  | 0 => {origin R}
  | m+1 => keepBest (proposals M c k b m (layer M c k b m))

def Admissible (m : ℕ) (c : ℕ → ℕ) (k b : ℕ) (X : Set ℤ) : Prop :=
  Clean X ∧ (indexAt m c X).count ≤ k ∧ (indexAt m c X).cost ≤ b

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem proposal_iff :
    v ∈ proposals M c k b m D ↔ (∃ u ∈ D, ∃ take, step M c m take u = v) ∧ Fits k b v := by
  rw [proposals,mem_filter,mem_union,mem_image,mem_image]
  constructor
  · rintro ⟨(⟨u,hu,he⟩|⟨u,hu,he⟩),hf⟩
    · exact ⟨⟨u,hu,false,he⟩,hf⟩
    · exact ⟨⟨u,hu,true,he⟩,hf⟩
  · rintro ⟨⟨u,hu,(_|_),he⟩,hf⟩
    · exact ⟨Or.inl ⟨u,hu,he⟩,hf⟩
    · exact ⟨Or.inr ⟨u,hu,he⟩,hf⟩

omit [CommRing R] [IsStrictOrderedRing R] in
theorem kept_dominates (hu : u ∈ D) : ∃ v ∈ keepBest D, Dominates v u := by
  let V := D.filter fun v => v.key = u.key
  have huv : u ∈ V := mem_filter.mpr ⟨hu,rfl⟩
  obtain ⟨v,hv,hmax⟩ := V.exists_max_image Cell.value ⟨u,huv⟩
  obtain ⟨hvd,hkey⟩ := mem_filter.mp hv
  refine ⟨v,mem_filter.mpr ⟨hvd,?_⟩,hkey,hmax u huv⟩
  intro w hw hwv
  exact hmax w (mem_filter.mpr ⟨hw,hwv.trans hkey⟩)

omit [IsStrictOrderedRing R] in
theorem layer_reachable (hu : u ∈ layer M c k b m) :
    ∃ X, Admissible m c k b X ∧ observed m M c X = u := by
  induction m generalizing u with
  | zero =>
    rw [layer,mem_singleton] at hu
    subst u
    have hc : Clean ∅ := by simp [Clean]
    exact ⟨∅,by simp [Admissible,hc,indexAt],observed_start M c hc⟩
  | succ m ih =>
    rw [layer] at hu
    obtain ⟨⟨v,hv,take,rfl⟩,hf⟩ := proposal_iff.mp (mem_filter.mp hu).1
    obtain ⟨X,hx,rfl⟩ := ih hv
    have he := step_reachable M c m take X
    rw [← he] at hf
    exact ⟨assign X m take,⟨assign_clean hx.1 m take,hf⟩,he⟩

theorem layer_dominates (M : Weights R) (hx : Admissible m c k b X) :
    ∃ v ∈ layer M c k b m, Dominates v (observed m M c X) := by
  induction m with
  | zero =>
    rw [layer,observed_start M c hx.1]
    exact ⟨origin R,mem_singleton.mpr rfl,rfl,le_rfl⟩
  | succ m ih =>
    have hf : Fits k b (observed (m+1) M c X) := hx.2
    rw [observed_next] at hf
    obtain ⟨v,hv,hdom⟩ := ih ⟨hx.1,step_fits _ hf⟩
    have hs := dominates_step M c m (decision X m) hdom
    have hfit : Fits k b (step M c m (decision X m) v) := by
      unfold Fits
      rw [hs.1]
      exact hf
    have hprop := proposal_iff.mpr ⟨⟨v,hv,decision X m,rfl⟩,hfit⟩
    obtain ⟨w,hw,hwv⟩ := kept_dominates hprop
    rw [layer,observed_next]
    exact ⟨w,hw,hwv.1.trans hs.1,hs.2.trans hwv.2⟩

omit [IsStrictOrderedRing R] in
theorem layer_same_key (hu : u ∈ layer M c k b m) (hv : v ∈ layer M c k b m)
    (he : v.key = u.key) : v.value ≤ u.value := by
  cases m with
  | zero =>
    rw [layer,mem_singleton] at hu hv
    rw [hu,hv]
  | succ m =>
    rw [layer] at hu hv
    exact (mem_filter.mp hu).2 v (mem_filter.mp hv).1 he

theorem state_optimal (hu : u ∈ layer M c k b m) (hx : Admissible m c k b X)
    (he : indexAt m c X = u.key) : prefixScore m M X ≤ u.value := by
  obtain ⟨v,hv,hd⟩ := layer_dominates M hx
  exact hd.2.trans (layer_same_key hu hv (hd.1.trans he))

theorem dynamic_max (M : Weights R) (c : ℕ → ℕ) (k b m : ℕ) :
    ∃ X, Admissible m c k b X ∧ observed m M c X ∈ layer M c k b m ∧
      ∀ Y, Admissible m c k b Y → prefixScore m M Y ≤ prefixScore m M X := by
  have h0 : Admissible m c k b ∅ := by simp [Admissible,Clean,indexAt]
  obtain ⟨v,hv,_⟩ := layer_dominates M h0
  obtain ⟨u,hu,hbest⟩ := (layer M c k b m).exists_max_image Cell.value ⟨v,hv⟩
  obtain ⟨X,hx,rfl⟩ := layer_reachable hu
  refine ⟨X,hx,hu,?_⟩
  intro Y hy
  obtain ⟨w,hw,hdom⟩ := layer_dominates M hy
  exact hdom.2.trans (hbest w hw)

theorem layer_nonneg (hn : Nonneg M) (hm : Inside n M) (hz : Interior n z)
    (hp : ∀ i, 0 ≤ z i) (hle : m ≤ n) (hu : u ∈ layer (update M z) c k b m) :
    0 ≤ u.value := by
  obtain ⟨X,_,rfl⟩ := layer_reachable hu
  exact signed_prefix_nonneg hn hm hz hp hle X

/-- The representative may be truncated to the document without affecting any state. -/
theorem packed_max (hm : Inside n M) (c : ℕ → ℕ) (k b : ℕ) :
    ∃ X, Admissible n c k b X ∧ (∀ i ∈ X, i < (n : ℤ)) ∧
      observed n M c X ∈ layer M c k b n ∧
      ∀ Y, Admissible n c k b Y → score n M Y ≤ score n M X := by
  obtain ⟨X,hx,hmem,hmax⟩ := dynamic_max M c k b n
  have he : observed n M c (cut n X) = observed n M c X := by
    apply observed_congr
    intro i hi
    simp [cut,hi]
  have hk : indexAt n c (cut n X) = indexAt n c X := congrArg Cell.key he
  have hv : prefixScore n M (cut n X) = prefixScore n M X := congrArg Cell.value he
  refine ⟨cut n X,?_,fun _ hi => hi.1,he.symm ▸ hmem,?_⟩
  · refine ⟨fun i hi => hx.1 i hi.2,?_⟩
    rw [hk]
    exact hx.2
  · intro Y hy
    rw [score_eq_prefix hm,score_eq_prefix hm,hv]
    exact hmax Y hy

/-- The terminal DP value on one signed table is an attainable worst-case regret
after subtracting the reference candidate's base score. -/
theorem packed_regret (hn : Nonneg M) (hm : Inside n M) (hc : Canonical M)
    (c : ℕ → ℕ) (k b : ℕ) (X : Set ℤ) :
    ∃ Y, Admissible n c k b Y ∧ (∀ i ∈ Y, i < (n : ℤ)) ∧
      observed n (rival M X) c Y ∈ layer (rival M X) c k b n ∧
      (∀ V, Admissible n c k b V → ∀ W, Compatible n M W →
        gap n W V X ≤ score n (rival M X) Y - score n M X) ∧
      (∃ W, Compatible n M W ∧ gap n W Y X = score n (rival M X) Y - score n M X) := by
  have hi : Inside n (rival M X) := signed_inside hm (bonus_interior hn hm X)
  obtain ⟨Y,hy,hdoc,hmem,hmax⟩ := packed_max hi c k b
  refine ⟨Y,hy,hdoc,hmem,?_,?_⟩
  · intro V hv W hw
    have h := (gap_bounds hm hc hw V X).2
    rw [← rival_score hn hm X V] at h
    exact h.trans (sub_le_sub (hmax V hv) le_rfl)
  · rw [rival_score hn hm X Y]
    exact gap_maximum hn hm Y X

theorem packed_forced {T : Finset ℕ} {p : R} (hn : Nonneg M) (hm : Inside n M)
    (h : Inner n T) (hp : total n M < p) (c : ℕ → ℕ) (k b : ℕ) :
    ∃ X, Admissible n c k b X ∧ (∀ i ∈ X, i < (n : ℤ)) ∧
      observed n (forcedTable M T p) c X ∈ layer (forcedTable M T p) c k b n ∧
      ((∃ Y, Admissible n c k b Y ∧ Forced T Y) ↔
        (T.card : R) * p ≤ score n (forcedTable M T p) X) ∧
      ((∃ Y, Admissible n c k b Y ∧ Forced T Y) →
        Forced T X ∧ ∀ Y, Admissible n c k b Y → Forced T Y → score n M Y ≤ score n M X) := by
  have hi : Inside n (forcedTable M T p) := signed_inside hm (force_interior h p)
  obtain ⟨X,hx,hdoc,hmem,hmax⟩ := packed_max hi c k b
  have hforce : (∃ Y, Admissible n c k b Y ∧ Forced T Y) → Forced T X := by
    rintro ⟨Y,hy,hf⟩
    exact (force_threshold hn h hp X).mp (((force_threshold hn h hp Y).mpr hf).trans (hmax Y hy))
  refine ⟨X,hx,hdoc,hmem,?_,?_⟩
  · exact ⟨fun he => (force_threshold hn h hp X).mpr (hforce he),
      fun ht => ⟨X,hx,(force_threshold hn h hp X).mp ht⟩⟩
  · intro he
    refine ⟨hforce he,?_⟩
    intro Y hy hf
    have hcmp := hmax Y hy
    rw [forced_full M h p hf,forced_full M h p (hforce he)] at hcmp
    exact le_of_add_le_add_right hcmp

end DynamicProgramming

#print axioms signed_inside
#print axioms signed_score
#print axioms score_nonneg
#print axioms score_le_total
#print axioms signed_score_nonneg
#print axioms row_ending
#print axioms score_eq_prefix
#print axioms bit_cut
#print axioms prefix_eq_cut
#print axioms signed_prefix_nonneg
#print axioms bonus_nonneg
#print axioms bonus_interior
#print axioms bonus_identity
#print axioms rival_score
#print axioms rival_prefix_nonneg
#print axioms one_pass
#print axioms regret_eq
#print axioms force_interior
#print axioms forced_score
#print axioms forced_full
#print axioms force_threshold
#print axioms forced_solver
#print axioms observed_start
#print axioms observed_next
#print axioms observed_congr
#print axioms assign_clean
#print axioms step_reachable
#print axioms step_fits
#print axioms dominates_step
#print axioms proposal_iff
#print axioms kept_dominates
#print axioms layer_reachable
#print axioms layer_dominates
#print axioms layer_same_key
#print axioms state_optimal
#print axioms dynamic_max
#print axioms layer_nonneg
#print axioms packed_max
#print axioms packed_regret
#print axioms packed_forced

end Packing
