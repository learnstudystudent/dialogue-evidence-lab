import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-! Minimal evidence groups that are closed intervals in one ordered document. -/

namespace IntervalCode

open Finset

abbrev Seg := ℕ × ℕ
abbrev Family := Finset Seg
abbrev Marks := Finset ℕ × Finset ℕ

variable {F G : Family} {x y : Seg} {S : Finset ℕ}

/-- Intervals are closed, nonempty, and lie in the same document. -/
def Valid (F : Family) : Prop := ∀ x ∈ F, x.1 ≤ x.2

/-- An interval containing another member must be that same member. -/
def Reduced (F : Family) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x.1 ≤ y.1 → y.2 ≤ x.2 → x = y

def marks (F : Family) : Marks := (F.image Prod.fst, F.image Prod.snd)

/-- Zero-based rank when a belongs to T. -/
def before (T : Finset ℕ) (a : ℕ) : ℕ := (T.filter (· < a)).card

def through (T : Finset ℕ) (b : ℕ) : ℕ := (T.filter (· ≤ b)).card

/-- Specification by a finite product. An implementation can zip two sorted lists. -/
def decode (c : Marks) : Family :=
  (c.1 ×ˢ c.2).filter fun x => before c.1 x.1 = before c.2 x.2

theorem same_order (h : Reduced F) (hx : x ∈ F) (hy : y ∈ F) :
    x.1 < y.1 ↔ x.2 < y.2 := by
  constructor
  · intro hl
    apply lt_of_not_ge
    intro hr
    exact hl.ne (congrArg Prod.fst (h x hx y hy hl.le hr))
  · intro hr
    apply lt_of_not_ge
    intro hl
    exact hr.ne (congrArg Prod.snd (h y hy x hx hl hr.le).symm)

theorem left_unique (h : Reduced F) : Set.InjOn Prod.fst (↑F : Set Seg) := by
  intro x hx y hy he
  rcases le_total x.2 y.2 with hr | hr
  · exact (h y hy x hx he.ge hr).symm
  · exact h x hx y hy he.le hr

theorem right_unique (h : Reduced F) : Set.InjOn Prod.snd (↑F : Set Seg) := by
  intro x hx y hy he
  rcases le_total x.1 y.1 with hl | hl
  · exact h x hx y hy hl he.ge
  · exact (h y hy x hx hl he.le).symm

theorem image_count {f : Seg → ℕ} (hf : Set.InjOn f (↑F : Set Seg))
    (p : ℕ → Prop) [DecidablePred p] :
    ((F.image f).filter p).card = (F.filter fun z => p (f z)).card := by
  rw [Finset.filter_image]
  apply Finset.card_image_iff.mpr
  intro x hx y hy he
  exact hf (mem_filter.mp hx).1 (mem_filter.mp hy).1 he

theorem same_rank (h : Reduced F) (hx : x ∈ F) :
    before (marks F).1 x.1 = before (marks F).2 x.2 := by
  unfold before marks
  rw [image_count (left_unique h), image_count (right_unique h)]
  exact congrArg Finset.card (Finset.filter_congr fun _ hz => same_order h hz hx)

theorem before_lt {a b : ℕ} (ha : a ∈ S) (hab : a < b) :
    before S a < before S b := by
  apply Finset.card_lt_card
  constructor
  · intro z hz
    obtain ⟨hz, hza⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz, lt_trans hza hab⟩
  · intro h
    exact (lt_irrefl a) (mem_filter.mp (h (mem_filter.mpr ⟨ha, hab⟩))).2

theorem decode_marks (h : Reduced F) : decode (marks F) = F := by
  ext x
  rw [decode, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨hl,hr⟩,he⟩
    obtain ⟨y,hy,hyx⟩ := mem_image.mp hl
    have hy' : y.1 = x.1 := hyx
    have he' := same_rank h hy
    rw [hy'] at he'
    have hs : before (marks F).2 y.2 = before (marks F).2 x.2 := he'.symm.trans he
    have hyend : y.2 ∈ (marks F).2 := mem_image.mpr ⟨y,hy,rfl⟩
    have hright : y.2 = x.2 := by
      rcases lt_trichotomy y.2 x.2 with hlt | heq | hgt
      · exact False.elim ((before_lt hyend hlt).ne hs)
      · exact heq
      · exact False.elim ((before_lt hr hgt).ne hs.symm)
    exact (Prod.ext hy' hright : y = x) ▸ hy
  · intro hx
    exact ⟨⟨mem_image.mpr ⟨x,hx,rfl⟩, mem_image.mpr ⟨x,hx,rfl⟩⟩, same_rank h hx⟩

theorem marks_injective (hF : Reduced F) (hG : Reduced G)
    (hl : F.image Prod.fst = G.image Prod.fst)
    (hr : F.image Prod.snd = G.image Prod.snd) : F = G := by
  have he : marks F = marks G := Prod.ext hl hr
  calc
    F = decode (marks F) := (decode_marks hF).symm
    _ = decode (marks G) := congrArg decode he
    _ = G := decode_marks hG

/-- Some complete group is contained in [a,b]. -/
def Hit (F : Family) (a b : ℕ) : Prop := ∃ x ∈ F, a ≤ x.1 ∧ x.2 ≤ b

/-- Exact number of reduced groups inside a block. Subtraction is truncated at zero. -/
theorem count_inside (h : Reduced F) (a b : ℕ) :
    (F.filter fun z => a ≤ z.1 ∧ z.2 ≤ b).card =
      through (marks F).2 b - before (marks F).1 a := by
  unfold before through marks
  rw [image_count (right_unique h), image_count (left_unique h)]
  let A := F.filter fun z => z.1 < a
  let B := F.filter fun z => z.2 ≤ b
  have diff : (F.filter fun z => a ≤ z.1 ∧ z.2 ≤ b) = B \ A := by
    ext z
    rw [mem_filter, mem_sdiff, mem_filter, mem_filter]
    constructor
    · rintro ⟨hz,haz,hzb⟩
      exact ⟨⟨hz,hzb⟩,fun bad => not_lt_of_ge haz bad.2⟩
    · rintro ⟨⟨hz,hzb⟩,hn⟩
      exact ⟨hz,le_of_not_gt fun hza => hn ⟨hz,hza⟩,hzb⟩
  rw [diff]
  by_cases hh : Hit F a b
  · obtain ⟨x,hx,hax,hxb⟩ := hh
    apply Finset.card_sdiff_of_subset
    intro z hz
    obtain ⟨hz,hza⟩ := mem_filter.mp hz
    have hzx := (same_order h hz hx).mp (lt_of_lt_of_le hza hax)
    exact mem_filter.mpr ⟨hz, hzx.le.trans hxb⟩
  · have hba : B ⊆ A := by
      intro z hz
      obtain ⟨hz,hzb⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz, lt_of_not_ge fun haz => hh ⟨z,hz,haz,hzb⟩⟩
    rw [sdiff_eq_empty_iff_subset.mpr hba, card_empty]
    exact (Nat.sub_eq_zero_of_le (card_le_card hba)).symm

theorem hit_iff (h : Reduced F) (a b : ℕ) :
    Hit F a b ↔ before (marks F).1 a < through (marks F).2 b := by
  have hpos (p q : ℕ) : 0 < q - p ↔ p < q := by omega
  rw [← hpos, ← count_inside h, Finset.card_pos]
  constructor
  · rintro ⟨x,hx,hax,hxb⟩
    exact ⟨x,mem_filter.mpr ⟨hx,hax,hxb⟩⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,mem_filter.mp hx⟩

/-- Keep exactly the members with no proper subinterval in F. -/
def minima (F : Family) : Family :=
  F.filter fun x => ∀ y ∈ F, x.1 ≤ y.1 → y.2 ≤ x.2 → x = y

def encode (F : Family) : Marks := marks (minima F)

theorem minima_subset : minima F ⊆ F := filter_subset _ _

theorem minima_reduced (F : Family) : Reduced (minima F) := by
  intro x hx y hy
  exact (mem_filter.mp hx).2 y (minima_subset hy)

theorem minima_valid (hv : Valid F) : Valid (minima F) := by
  intro x hx
  exact hv x (minima_subset hx)

theorem decode_encode (F : Family) : decode (encode F) = minima F :=
  decode_marks (minima_reduced F)

/-- A shortest interval among all members inside [a,b] must be minimal. -/
theorem minima_hit (hv : Valid F) (a b : ℕ) :
    Hit F a b ↔ Hit (minima F) a b := by
  constructor
  · rintro ⟨x,hx,hax,hxb⟩
    let T := F.filter fun z => a ≤ z.1 ∧ z.2 ≤ b
    have ht : T.Nonempty := ⟨x,mem_filter.mpr ⟨hx,hax,hxb⟩⟩
    obtain ⟨z,hz,short⟩ := T.exists_min_image (fun z => z.2 - z.1) ht
    obtain ⟨hzF,haz,hzb⟩ := mem_filter.mp hz
    refine ⟨z,mem_filter.mpr ⟨hzF,?_⟩,haz,hzb⟩
    intro y hy hzy hyz
    have hyt : y ∈ T := mem_filter.mpr ⟨hy,haz.trans hzy,hyz.trans hzb⟩
    have hshort : z.2 - z.1 ≤ y.2 - y.1 := short y hyt
    have hyv := hv y hy
    apply Prod.ext <;> omega
  · rintro ⟨x,hx,hax,hxb⟩
    exact ⟨x,minima_subset hx,hax,hxb⟩

theorem encoded_hit (hv : Valid F) (a b : ℕ) :
    Hit F a b ↔ before (encode F).1 a < through (encode F).2 b :=
  (minima_hit hv a b).trans (hit_iff (minima_reduced F) a b)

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

/-- Original all-positions semantics for an arbitrary, possibly disconnected candidate. -/
def Complete (F : Family) (S : Finset ℕ) : Prop :=
  ∃ x ∈ F, Finset.Icc x.1 x.2 ⊆ S

theorem complete_iff_run (hv : Valid F) (S : Finset ℕ) :
    Complete F S ↔ ∃ z, Run S z ∧ Hit F z.1 z.2 := by
  constructor
  · rintro ⟨x,hx,hs⟩
    obtain ⟨z,hz,hzx,hxz⟩ := extend_run (S := S) (x := x) ⟨hv x hx,hs⟩
    exact ⟨z,hz,x,hx,hzx,hxz⟩
  · rintro ⟨z,hz,x,hx,hzx,hxz⟩
    refine ⟨x,hx,?_⟩
    intro i hi
    obtain ⟨hl,hr⟩ := mem_Icc.mp hi
    exact hz.1.2 (mem_Icc.mpr ⟨hzx.trans hl,hr.trans hxz⟩)

theorem complete_minima (hv : Valid F) (S : Finset ℕ) :
    Complete F S ↔ Complete (minima F) S := by
  rw [complete_iff_run hv, complete_iff_run (minima_valid hv)]
  exact exists_congr fun z => and_congr_right fun _ => minima_hit hv z.1 z.2

theorem complete_iff_counts (hv : Valid F) (S : Finset ℕ) :
    Complete F S ↔ ∃ z, Run S z ∧ before (encode F).1 z.1 < through (encode F).2 z.2 := by
  rw [complete_iff_run hv]
  exact exists_congr fun z => and_congr_right fun _ => encoded_hit hv z.1 z.2

theorem hit_iff_complete (hv : Valid F) (a b : ℕ) :
    Hit F a b ↔ Complete F (Finset.Icc a b) := by
  constructor
  · rintro ⟨x,hx,hax,hxb⟩
    refine ⟨x,hx,?_⟩
    intro i hi
    obtain ⟨hl,hr⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨hax.trans hl,hr.trans hxb⟩
  · rintro ⟨x,hx,hsub⟩
    have hvx := hv x hx
    exact ⟨x,hx,(mem_Icc.mp (hsub (mem_Icc.mpr ⟨le_rfl,hvx⟩))).1,
      (mem_Icc.mp (hsub (mem_Icc.mpr ⟨hvx,le_rfl⟩))).2⟩

theorem minima_subset_of_same_hits (hv : Valid F) (hw : Valid G)
    (he : ∀ S, Complete F S ↔ Complete G S) : minima F ⊆ minima G := by
  have hs (a b : ℕ) : Hit (minima F) a b ↔ Hit (minima G) a b :=
    (minima_hit hv a b).symm.trans ((hit_iff_complete hv a b).trans
      ((he _).trans ((hit_iff_complete hw a b).symm.trans (minima_hit hw a b))))
  intro x hx
  obtain ⟨y,hy,hxy,hyx⟩ := (hs x.1 x.2).mp ⟨x,hx,le_rfl,le_rfl⟩
  obtain ⟨z,hz,hyz,hzy⟩ := (hs y.1 y.2).mpr ⟨y,hy,le_rfl,le_rfl⟩
  have heq := minima_reduced F x hx z hz (hxy.trans hyz) (hzy.trans hyx)
  subst z
  have e : y = x := Prod.ext (le_antisymm hyz hxy) (le_antisymm hyx hzy)
  exact e ▸ hy

/-- The code identifies precisely the equivalence classes of complete-group queries. -/
theorem encode_eq_iff (hv : Valid F) (hw : Valid G) :
    encode F = encode G ↔ ∀ S, Complete F S ↔ Complete G S := by
  constructor
  · intro he S
    rw [complete_iff_counts hv, complete_iff_counts hw, he]
  · intro he
    have hmin : minima F = minima G :=
      Finset.Subset.antisymm (minima_subset_of_same_hits hv hw he)
        (minima_subset_of_same_hits hw hv fun S => (he S).symm)
    exact congrArg marks hmin

#print axioms same_order
#print axioms left_unique
#print axioms right_unique
#print axioms image_count
#print axioms same_rank
#print axioms before_lt
#print axioms decode_marks
#print axioms marks_injective
#print axioms count_inside
#print axioms hit_iff
#print axioms minima_subset
#print axioms minima_reduced
#print axioms minima_valid
#print axioms decode_encode
#print axioms minima_hit
#print axioms encoded_hit
#print axioms block_endpoints
#print axioms extend_run
#print axioms complete_iff_run
#print axioms complete_minima
#print axioms complete_iff_counts
#print axioms hit_iff_complete
#print axioms minima_subset_of_same_hits
#print axioms encode_eq_iff

end IntervalCode
