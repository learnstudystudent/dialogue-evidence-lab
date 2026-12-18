import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A five-position width boundary for row-wise interchange of maxima and expectations.
The support, marginals, and budget are imposed on actual tables and subsets. -/

namespace WidthBoundary

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {h i j : ℕ} {X Y : Finset ℕ}

def doc : Finset ℕ := {1,2,3,4,5}
def starts : Finset ℕ := {1,2,4}
def ends : Finset ℕ := {2,4,5}

abbrev Table (R : Type*) := ℕ → ℕ → R

structure Valid (h : ℕ) (W : Table R) : Prop where
  pos : ∀ i j, 0 ≤ W i j
  shape : ∀ i j, ¬ (1 ≤ i ∧ i ≤ j ∧ j ≤ 5 ∧ j+1 ≤ i+h) → W i j = 0
  row : ∀ i, ∑ j ∈ doc, W i j = if i ∈ starts then 1 else 0
  col : ∀ j, ∑ i ∈ doc, W i j = if j ∈ ends then 1 else 0

variable {W : Table R} {a b c d : R}

theorem inactive_row (hw : Valid h W) (hi : i ∉ starts) (j : ℕ) : W i j = 0 := by
  by_cases hj : j ∈ doc
  · have he := hw.row i
    rw [ite_eq_right hi] at he
    exact le_antisymm ((Finset.single_le_sum (fun k _ => hw.pos i k) hj).trans_eq he)
      (hw.pos i j)
  · simp [doc] at hj
    exact hw.shape _ _ (by omega)

theorem inactive_col (hw : Valid h W) (hj : j ∉ ends) (i : ℕ) : W i j = 0 := by
  by_cases hi : i ∈ doc
  · have he := hw.col j
    rw [ite_eq_right hj] at he
    exact le_antisymm ((Finset.single_le_sum (f := fun k => W k j)
      (fun k _ => hw.pos k j) hi).trans_eq he) (hw.pos i j)
  · simp [doc] at hi
    exact hw.shape _ _ (by omega)

/-- Coefficients correspond to the four matching tables A,B,C,D. -/
def comb (a b c d : R) : Table R := fun i j =>
  if i = 1 then (if j = 2 then a+b else if j = 4 then c else if j = 5 then d else 0)
  else if i = 2 then (if j = 2 then c+d else if j = 4 then a else if j = 5 then b else 0)
  else if i = 4 then (if j = 4 then b+d else if j = 5 then a+c else 0)
  else 0

structure Mix (h : ℕ) (a b c d : R) : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hd : 0 ≤ d
  unit : a+b+c+d = 1
  width : h < 5 → d = 0

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem comb_inactive_row (a b c d : R) (hi : i ∉ starts) (j : ℕ) :
    comb a b c d i j = 0 := by
  simp only [starts,mem_insert,mem_singleton,not_or] at hi
  simp [comb,hi.1,hi.2.1,hi.2.2]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem comb_inactive_col (a b c d : R) (hj : j ∉ ends) (i : ℕ) :
    comb a b c d i j = 0 := by
  simp only [ends,mem_insert,mem_singleton,not_or] at hj
  simp [comb,hj.1,hj.2.1,hj.2.2]

theorem valid_comb (hh : 4 ≤ h) (hm : Mix h a b c d) : Valid h (comb a b c d) := by
  constructor
  · intro i j
    unfold comb
    split_ifs <;> first | exact le_rfl | linarith only [hm.ha,hm.hb,hm.hc,hm.hd]
  · intro i j hij
    unfold comb
    split_ifs <;> first | rfl | exact hm.width (by omega) | omega
  · intro i
    by_cases hi : i ∈ starts
    · simp only [starts,mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> norm_num [starts,doc,comb] <;> linarith only [hm.unit]
    · simp [comb_inactive_row _ _ _ _ hi,hi]
  · intro j
    by_cases hj : j ∈ ends
    · simp only [ends,mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl <;> norm_num [ends,doc,comb] <;> linarith only [hm.unit]
    · simp [comb_inactive_col _ _ _ _ hj,hj]

theorem decompose (hw : Valid h W) :
    Mix h (W 2 4) (W 2 5) (W 1 4) (W 1 5) ∧
      W = comb (W 2 4) (W 2 5) (W 1 4) (W 1 5) := by
  have c1 := inactive_col hw (j := 1) (by simp [ends])
  have c3 := inactive_col hw (j := 3) (by simp [ends])
  have r3 := inactive_row hw (i := 3) (by simp [starts])
  have r5 := inactive_row hw (i := 5) (by simp [starts])
  have z42 := hw.shape 4 2 (by omega)
  have h1 := hw.row 1
  have h2 := hw.row 2
  have h4 := hw.row 4
  have k2 := hw.col 2
  have k4 := hw.col 4
  norm_num [doc,starts,ends,c1,c3,r3,r5,z42] at h1 h2 h4 k2 k4
  constructor
  · refine ⟨hw.pos _ _,hw.pos _ _,hw.pos _ _,hw.pos _ _,?_,?_⟩
    · linarith only [h1,h2,k2]
    · intro hh
      exact hw.shape _ _ (by omega)
  · funext i j
    by_cases hi : i ∈ starts
    · by_cases hj : j ∈ ends
      · simp only [starts,ends,mem_insert,mem_singleton] at hi hj
        rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
          norm_num [comb,z42] <;> linarith only [h1,h2,h4,k2,k4]
      · rw [inactive_col hw hj,comb_inactive_col _ _ _ _ hj]
    · rw [inactive_row hw hi,comb_inactive_row _ _ _ _ hi]

theorem valid_iff (hh : 4 ≤ h) :
    Valid h W ↔ ∃ a b c d, Mix h a b c d ∧ W = comb a b c d := by
  constructor
  · intro hw
    exact ⟨_,_,_,_,decompose hw⟩
  · rintro ⟨a,b,c,d,hm,rfl⟩
    exact valid_comb hh hm

def top (h : ℕ) : Finset ℕ := if h < 5 then {2,4} else {2,3,4}
def budget (h : ℕ) : ℕ := if h < 5 then 2 else 3
def cost (h i : ℕ) : ℕ := if i ∈ top h then 1 else budget h + 1

def Allowed (h : ℕ) (X : Finset ℕ) : Prop :=
  X ⊆ doc ∧ X.card ≤ budget h ∧ ∑ i ∈ X, cost h i ≤ budget h

theorem top_allowed (h : ℕ) : Allowed h (top h) := by
  by_cases hh : h < 5 <;> norm_num [Allowed,cost,budget,top,hh,doc] <;> decide

theorem allowed_iff : Allowed h X ↔ X ⊆ top h := by
  constructor
  · intro hx i hi
    have hle : cost h i ≤ budget h :=
      (Finset.single_le_sum (f := cost h) (fun k _ => Nat.zero_le _) hi).trans hx.2.2
    by_contra hm
    simp [cost,hm] at hle
  · intro hx
    have ht := top_allowed h
    exact ⟨hx.trans ht.1,(card_le_card hx).trans ht.2.1,
      (Finset.sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => Nat.zero_le _)).trans ht.2.2⟩

/-- Positions are inclusive. A cell pays only if every position is taken. -/
def cover (W : Table R) (Y : Finset ℕ) : R :=
  ∑ i ∈ doc, ∑ j ∈ doc, if Icc i j ⊆ Y then W i j else 0

theorem cover_active (hw : Valid h W) (Y : Finset ℕ) :
    cover W Y = ∑ i ∈ starts, ∑ j ∈ ends, if Icc i j ⊆ Y then W i j else 0 := by
  unfold cover
  symm
  calc
    _ = ∑ i ∈ starts, ∑ j ∈ doc, if Icc i j ⊆ Y then W i j else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_subset (show ends ⊆ doc by decide)
      intro j _ hj
      simp [inactive_col hw hj]
    _ = _ := by
      apply Finset.sum_subset (show starts ⊆ doc by decide)
      intro i _ hi
      simp [inactive_row hw hi]

theorem cover_mono (hw : Valid h W) (hxy : X ⊆ Y) : cover W X ≤ cover W Y := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hx : Icc i j ⊆ X
  · rw [ite_eq_left hx,ite_eq_left (hx.trans hxy)]
  · rw [ite_eq_right hx]
    split
    · exact hw.pos i j
    · exact le_rfl

theorem cover_empty (hw : Valid h W) : cover W ∅ = 0 := by
  rw [cover_active hw]
  have hz := hw.shape 4 2 (by omega)
  simp +decide [starts,ends,hz]

theorem cover_two (hw : Valid h W) : cover W {2} = W 2 2 := by
  rw [cover_active hw]
  have hz := hw.shape 4 2 (by omega)
  simp +decide [starts,ends,hz]

theorem cover_four (hw : Valid h W) : cover W {4} = W 4 4 := by
  rw [cover_active hw]
  have hz := hw.shape 4 2 (by omega)
  simp +decide [starts,ends,hz]

theorem cover_both (hw : Valid h W) : cover W {2,4} = W 2 2 + W 4 4 := by
  rw [cover_active hw]
  have hz := hw.shape 4 2 (by omega)
  simp +decide [starts,ends,hz]

theorem cover_three (hw : Valid h W) : cover W {2,3,4} = W 2 2 + W 2 4 + W 4 4 := by
  rw [cover_active hw]
  have hz := hw.shape 4 2 (by omega)
  simp +decide [starts,ends,hz]

/-- Every rival is bounded, and the designated full-budget rival attains the bound. -/
def Sharp (h : ℕ) (f : Table R → R) (r : R) : Prop :=
  (∀ W, Valid h W → ∀ Y, Allowed h Y → cover W Y - f W ≤ r) ∧
  ∃ W, Valid h W ∧ cover W (top h) - f W = r

def play (X : Finset ℕ) (W : Table R) : R := cover W X
def half (X Y : Finset ℕ) (W : Table R) : R := (cover W X + cover W Y) / 2

theorem sharp_from_mix (hh : 4 ≤ h) (f : Table R → R) (r : R)
    (hm : Mix h a b c d)
    (hu : ∀ a b c d, Mix h a b c d → cover (comb a b c d) (top h) - f (comb a b c d) ≤ r)
    (he : cover (comb a b c d) (top h) - f (comb a b c d) = r) :
    Sharp h f r := by
  refine ⟨?_,_,valid_comb hh hm,he⟩
  intro W hw Y hy
  apply le_trans (sub_le_sub (cover_mono hw (allowed_iff.mp hy)) le_rfl)
  obtain ⟨w,x,y,z,hv,rfl⟩ := (valid_iff hh).mp hw
  exact hu w x y z hv

theorem profile4 (hm : Mix 4 a b c d) :
    cover (comb a b c d) (top 4) - play {2} (comb a b c d) = b ∧
    cover (comb a b c d) (top 4) - play {4} (comb a b c d) = c ∧
    cover (comb a b c d) (top 4) - half {2} {4} (comb a b c d) = (b+c)/2 := by
  have hw := valid_comb (by decide) hm
  rw [show top 4 = {2,4} by decide,play,play,half,cover_both hw,cover_two hw,cover_four hw]
  norm_num [comb,hm.width (by decide)]
  ring

theorem profile5 (hh : 5 ≤ h) (hm : Mix h a b c d) :
    cover (comb a b c d) (top h) - play ∅ (comb a b c d) = 1+d ∧
    cover (comb a b c d) (top h) - play {2,4} (comb a b c d) = a ∧
    cover (comb a b c d) (top h) - half ∅ {2,4} (comb a b c d) = 1-(b+c)/2 := by
  have hw := valid_comb (by omega) hm
  rw [show top h = {2,3,4} by simp [top,not_lt.mpr hh],play,play,half,
    cover_three hw,cover_empty hw,cover_both hw]
  norm_num [comb]
  constructor
  · linarith only [hm.unit]
  · linarith only [hm.unit]

theorem cornerA (h : ℕ) : Mix h (1 : R) 0 0 0 :=
  ⟨zero_le_one,le_rfl,le_rfl,le_rfl,by simp,fun _ => rfl⟩

theorem cornerB (h : ℕ) : Mix h (0 : R) 1 0 0 :=
  ⟨le_rfl,zero_le_one,le_rfl,le_rfl,by simp,fun _ => rfl⟩

theorem cornerC (h : ℕ) : Mix h (0 : R) 0 1 0 :=
  ⟨le_rfl,le_rfl,zero_le_one,le_rfl,by simp,fun _ => rfl⟩

theorem cornerD (hh : 5 ≤ h) : Mix h (0 : R) 0 0 1 :=
  ⟨le_rfl,le_rfl,le_rfl,zero_le_one,by simp,fun he => False.elim ((not_lt.mpr hh) he)⟩

theorem four_two : Sharp 4 (play {2}) (1 : R) := by
  apply sharp_from_mix (by decide) _ _ (cornerB 4)
  · intro a b c d hm
    rw [(profile4 hm).1]
    linarith only [hm.unit,hm.ha,hm.hc,hm.hd]
  · exact (profile4 (cornerB 4)).1

theorem four_four : Sharp 4 (play {4}) (1 : R) := by
  apply sharp_from_mix (by decide) _ _ (cornerC 4)
  · intro a b c d hm
    rw [(profile4 hm).2.1]
    linarith only [hm.unit,hm.ha,hm.hb,hm.hd]
  · exact (profile4 (cornerC 4)).2.1

theorem four_secret : Sharp 4 (half {2} {4}) ((1 : R)/2) := by
  apply sharp_from_mix (by decide) _ _ (cornerB 4)
  · intro a b c d hm
    rw [(profile4 hm).2.2]
    linarith only [hm.unit,hm.ha,hm.hd]
  · simpa using (profile4 (cornerB (R := R) 4)).2.2

theorem five_empty (hh : 5 ≤ h) : Sharp h (play ∅) (2 : R) := by
  apply sharp_from_mix (by omega) _ _ (cornerD hh)
  · intro a b c d hm
    rw [(profile5 hh hm).1]
    linarith only [hm.unit,hm.ha,hm.hb,hm.hc]
  · rw [(profile5 hh (cornerD hh)).1]
    norm_num

theorem five_both (hh : 5 ≤ h) : Sharp h (play {2,4}) (1 : R) := by
  apply sharp_from_mix (by omega) _ _ (cornerA h)
  · intro a b c d hm
    rw [(profile5 hh hm).2.1]
    linarith only [hm.unit,hm.hb,hm.hc,hm.hd]
  · exact (profile5 hh (cornerA h)).2.1

theorem five_secret (hh : 5 ≤ h) : Sharp h (half ∅ {2,4}) (1 : R) := by
  apply sharp_from_mix (by omega) _ _ (cornerA h)
  · intro a b c d hm
    rw [(profile5 hh hm).2.2]
    linarith only [hm.hb,hm.hc]
  · simpa using (profile5 hh (cornerA (R := R) h)).2.2

/- The discrepancy has the same exact shape at every width h ≥ 4. -/
def coin (p : R) (X Z : Finset ℕ) (W : Table R) : R :=
  p * cover W X + (1-p) * cover W Z

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem coin_linear (p : R) (X Z Y : Finset ℕ) (W : Table R) :
    cover W Y - coin p X Z W =
      p * (cover W Y - play X W) + (1-p) * (cover W Y - play Z W) := by
  unfold coin play
  ring

variable {p : R}

theorem coin_cap (hp : 0 ≤ p) {s t : R} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t ≤ 1) :
    p*s+(1-p)*t ≤ max p (1-p) := by
  calc
    _ ≤ max p (1-p)*s + max p (1-p)*t :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)
    _ = max p (1-p) * (s+t) := (mul_add _ _ _).symm
    _ ≤ max p (1-p) * 1 := mul_le_mul_of_nonneg_left hst (hp.trans (le_max_left _ _))
    _ = _ := mul_one _

theorem four_weighted (hp : 0 ≤ p) : Sharp 4 (coin p {2} {4}) (max p (1-p)) := by
  have hu (a b c d : R) (hm : Mix 4 a b c d) :
      cover (comb a b c d) (top 4) - coin p {2} {4} (comb a b c d) ≤ max p (1-p) := by
    rw [coin_linear,(profile4 hm).1,(profile4 hm).2.1]
    exact coin_cap hp hm.hb hm.hc (by linarith only [hm.ha,hm.hd,hm.unit])
  rcases le_total (1-p) p with hl|hr
  · apply sharp_from_mix (by decide) _ _ (cornerB 4) hu
    rw [coin_linear,(profile4 (cornerB 4)).1,(profile4 (cornerB 4)).2.1,max_eq_left hl]
    ring
  · apply sharp_from_mix (by decide) _ _ (cornerC 4) hu
    rw [coin_linear,(profile4 (cornerC 4)).1,(profile4 (cornerC 4)).2.1,max_eq_right hr]
    ring

theorem five_weighted (hh : 5 ≤ h) (hp : 0 ≤ p) :
    Sharp h (coin p ∅ {2,4}) (p + max p (1-p)) := by
  have hu (a b c d : R) (hm : Mix h a b c d) :
      cover (comb a b c d) (top h) - coin p ∅ {2,4} (comb a b c d) ≤ p + max p (1-p) := by
    rw [coin_linear,(profile5 hh hm).1,(profile5 hh hm).2.1]
    have he := coin_cap hp hm.hd hm.ha (by linarith only [hm.hb,hm.hc,hm.unit])
    linarith only [he]
  rcases le_total (1-p) p with hl|hr
  · apply sharp_from_mix (by omega) _ _ (cornerD hh) hu
    rw [coin_linear,(profile5 hh (cornerD hh)).1,(profile5 hh (cornerD hh)).2.1,max_eq_left hl]
    ring
  · apply sharp_from_mix (by omega) _ _ (cornerA h) hu
    rw [coin_linear,(profile5 hh (cornerA h)).1,(profile5 hh (cornerA h)).2.1,max_eq_right hr]
    ring

omit [IsStrictOrderedRing R] in
theorem gap_identity (p : R) : 1 - max p (1-p) = min p (1-p) := by
  rcases le_total (1-p) p with hl|hr
  · rw [max_eq_left hl,min_eq_right hl]
  · rw [max_eq_right hr,min_eq_left hr]
    ring

def Failure (h : ℕ) (p : R) (X Z : Finset ℕ) (x z r : R) : Prop :=
  Allowed h X ∧ Allowed h Z ∧ Sharp h (play X) x ∧ Sharp h (play Z) z ∧
  Sharp h (coin p X Z) r ∧ p*x+(1-p)*z-r = min p (1-p) ∧ r < p*x+(1-p)*z ∧
  ∀ W, Valid h W → ∀ Y, Allowed h Y →
    ¬ (cover W Y - play X W = x ∧ cover W Y - play Z W = z)

theorem failure_of_gap {Z : Finset ℕ} {x z r : R}
    (hp : 0 < p) (hp' : p < 1) (hx : Allowed h X) (hz : Allowed h Z)
    (u : Sharp h (play X) x) (v : Sharp h (play Z) z) (w : Sharp h (coin p X Z) r)
    (he : p*x+(1-p)*z-r = min p (1-p)) : Failure h p X Z x z r := by
  have hlt : r < p*x+(1-p)*z := sub_pos.mp (he.trans_gt (lt_min hp (sub_pos.mpr hp')))
  refine ⟨hx,hz,u,v,w,he,hlt,?_⟩
  intro W hw Y hy hs
  have hu := w.1 W hw Y hy
  rw [coin_linear,hs.1,hs.2] at hu
  exact hlt.not_ge hu

theorem boundary4 (hp : 0 < p) (hp' : p < 1) :
    Failure 4 p {2} {4} 1 1 (max p (1-p)) := by
  apply failure_of_gap hp hp' (allowed_iff.mpr (by decide)) (allowed_iff.mpr (by decide))
    four_two four_four (four_weighted hp.le)
  linarith only [gap_identity p]

theorem boundary5 (hh : 5 ≤ h) (hp : 0 < p) (hp' : p < 1) :
    Failure h p ∅ {2,4} 2 1 (p + max p (1-p)) := by
  have ht : top h = {2,3,4} := by simp [top,not_lt.mpr hh]
  have h0 : Allowed h ∅ := allowed_iff.mpr (by simp)
  have h24 : Allowed h {2,4} := allowed_iff.mpr (by rw [ht]; decide)
  apply failure_of_gap hp hp' h0 h24 (five_empty hh) (five_both hh) (five_weighted hh hp.le)
  linarith only [gap_identity p]

/-- One pair of defenses works for every nondegenerate bias at each width. -/
theorem boundary (hh : 4 ≤ h) :
    ∃ X Z : Finset ℕ, ∀ p : R, 0 < p → p < 1 → ∃ x z r, Failure h p X Z x z r := by
  rcases hh.eq_or_lt with he|hl
  · subst h
    exact ⟨{2},{4},fun _ hp hp' => ⟨_,_,_,boundary4 hp hp'⟩⟩
  · exact ⟨∅,{2,4},fun _ hp hp' => ⟨_,_,_,boundary5 hl hp hp'⟩⟩

omit [IsStrictOrderedRing R] in
theorem total_mass (hw : Valid h W) : (∑ i ∈ doc, ∑ j ∈ doc, W i j) = 3 := by
  simp only [hw.row]
  norm_num [doc,starts]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem combination (a b c d : R) (i j : ℕ) :
    comb a b c d i j =
      a * comb 1 0 0 0 i j + b * comb 0 1 0 0 i j +
      c * comb 0 0 1 0 i j + d * comb 0 0 0 1 i j := by
  by_cases hi : i ∈ starts
  · by_cases hj : j ∈ ends
    · simp only [starts,ends,mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> norm_num [comb]
    · simp [comb_inactive_col _ _ _ _ hj]
  · simp [comb_inactive_row _ _ _ _ hi]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem unique_coefficients {a' b' c' d' : R} (he : comb a b c d = comb a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have h (i j : ℕ) := congrFun (congrFun he i) j
  have ha := h 2 4
  have hb := h 2 5
  have hc := h 1 4
  have hd := h 1 5
  norm_num [comb] at ha hb hc hd
  exact ⟨ha,hb,hc,hd⟩

#print axioms inactive_row
#print axioms inactive_col
#print axioms comb_inactive_row
#print axioms comb_inactive_col
#print axioms valid_comb
#print axioms decompose
#print axioms valid_iff
#print axioms top_allowed
#print axioms allowed_iff
#print axioms cover_active
#print axioms cover_mono
#print axioms cover_empty
#print axioms cover_two
#print axioms cover_four
#print axioms cover_both
#print axioms cover_three
#print axioms sharp_from_mix
#print axioms profile4
#print axioms profile5
#print axioms cornerA
#print axioms cornerB
#print axioms cornerC
#print axioms cornerD
#print axioms four_two
#print axioms four_four
#print axioms four_secret
#print axioms five_empty
#print axioms five_both
#print axioms five_secret
#print axioms coin_linear
#print axioms coin_cap
#print axioms four_weighted
#print axioms five_weighted
#print axioms gap_identity
#print axioms failure_of_gap
#print axioms boundary4
#print axioms boundary5
#print axioms boundary
#print axioms total_mass
#print axioms combination
#print axioms unique_coefficients

end WidthBoundary
