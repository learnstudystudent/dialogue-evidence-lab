import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-! Complete-group queries on a downward-closed domain and integer interval profiles. -/

namespace VisibleRoof

open Finset

section Witnesses

variable {α : Type*}

/-- A family may have infinitely many members. Each query and each witness is finite. -/
abbrev Family (α : Type*) := Finset α → Prop

def Down (A : Family α) : Prop :=
  ∀ ⦃x y : Finset α⦄, y ⊆ x → A x → A y

def Hit (F : Family α) (x : Finset α) : Prop :=
  ∃ g, F g ∧ g ⊆ x

def Visible (A F : Family α) : Family α :=
  fun g => A g ∧ F g ∧ ∀ h, F h → h ⊆ g → h = g

def Same (A F G : Family α) : Prop :=
  ∀ x, A x → (Hit F x ↔ Hit G x)

variable {A F G : Family α} {x : Finset α}

/-- A shortest witness among the subsets of x is globally inclusion-minimal. -/
theorem hit_visible (hd : Down A) (ha : A x) :
    Hit F x ↔ Hit (Visible A F) x := by
  classical
  constructor
  · rintro ⟨g,hg,hgx⟩
    let T := x.powerset.filter F
    have ht : T.Nonempty := ⟨g,mem_filter.mpr ⟨mem_powerset.mpr hgx,hg⟩⟩
    obtain ⟨y,hy,hmin⟩ := T.exists_min_image Finset.card ht
    obtain ⟨hyx,hyF⟩ := mem_filter.mp hy
    have hs := mem_powerset.mp hyx
    refine ⟨y,⟨hd hs ha,hyF,?_⟩,hs⟩
    intro z hz hzy
    have hzt : z ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (hzy.trans hs),hz⟩
    exact Finset.eq_of_subset_of_card_le hzy (hmin z hzt)
  · rintro ⟨g,hg,hgx⟩
    exact ⟨g,hg.2.1,hgx⟩

/-- The visible groups are precisely the minimal positive responses on the allowed domain. -/
theorem visible_iff_min_positive (hd : Down A) :
    Visible A F x ↔ A x ∧ Hit F x ∧ ∀ y, y ⊆ x → A y → Hit F y → y = x := by
  constructor
  · rintro ⟨ha,hf,hmin⟩
    refine ⟨ha,⟨x,hf,Subset.rfl⟩,?_⟩
    rintro y hy _ ⟨z,hz,hzy⟩
    have he := hmin z hz (hzy.trans hy)
    exact Finset.Subset.antisymm hy (he ▸ hzy)
  · rintro ⟨ha,⟨g,hg,hgx⟩,hmin⟩
    have he := hmin g hgx (hd hgx ha) ⟨g,hg,Subset.rfl⟩
    refine ⟨ha,he ▸ hg,?_⟩
    intro y hy hyx
    exact hmin y hyx (hd hyx ha) ⟨y,hy,Subset.rfl⟩

theorem visible_transfer (hd : Down A) (he : Same A F G)
    (hx : Visible A F x) : Visible A G x := by
  obtain ⟨ha,hh,hmin⟩ := (visible_iff_min_positive hd).mp hx
  refine (visible_iff_min_positive hd).mpr ⟨ha,(he x ha).mp hh,?_⟩
  intro y hy hay hgy
  exact hmin y hy hay ((he y hay).mpr hgy)

theorem same_iff_visible (hd : Down A) :
    Same A F G ↔ Visible A F = Visible A G := by
  constructor
  · intro he
    funext x
    exact propext ⟨visible_transfer hd he,
      visible_transfer hd (F := G) (G := F) (fun y hy => (he y hy).symm)⟩
  · intro he x ha
    rw [hit_visible (F := F) hd ha, hit_visible (F := G) hd ha, he]

/-- Every exact alternative family must contain the visible groups. -/
theorem visible_required (hd : Down A) (he : Same A F G)
    (hx : Visible A F x) : G x :=
  (visible_transfer hd he hx).2.1

/-- Exact representability by witnesses of any required shape P. -/
theorem representable_iff (hd : Down A) (P : Family α) :
    (∃ G, Same A F G ∧ ∀ g, G g → P g) ↔ ∀ g, Visible A F g → P g := by
  constructor
  · rintro ⟨G,he,hp⟩ g hg
    exact hp g (visible_required hd he hg)
  · intro hp
    exact ⟨Visible A F,fun _ ha => hit_visible hd ha,hp⟩

/-- Any monotone cost, including partially ordered vector costs, induces a down-set. -/
theorem same_under_budget {β : Type*} [Preorder β] (cost : Finset α → β)
    (hc : Monotone cost) (b : β) :
    Same (fun g => cost g ≤ b) F G ↔
      Visible (fun g => cost g ≤ b) F = Visible (fun g => cost g ≤ b) G := by
  apply same_iff_visible
  intro x y hyx hx
  exact le_trans (hc hyx) hx

end Witnesses

section Profiles

abbrev Seg := ℕ × ℕ
abbrev Intervals := Finset Seg

def Legal (n : ℕ) (x : Seg) : Prop :=
  1 ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ n

structure Antichain (n : ℕ) (F : Intervals) : Prop where
  legal : ∀ x ∈ F, Legal n x
  reduced : ∀ x ∈ F, ∀ y ∈ F, x.1 ≤ y.1 → y.2 ≤ x.2 → x = y

/-- Extend a length-n profile constantly beyond n, to obtain literal function equality. -/
structure Profile (n : ℕ) (e : ℕ → ℕ) : Prop where
  zero : e 0 = 0
  mono : Monotone e
  floor : ∀ i, min i n - 1 ≤ e i
  top : ∀ i, e i ≤ n
  clamp : ∀ i, e i = e (min i n)

def roof (n : ℕ) (F : Intervals) (i : ℕ) : ℕ :=
  max (min i n - 1) ((F.filter fun x => x.1 ≤ min i n).sup Prod.snd)

def jumps (n : ℕ) (e : ℕ → ℕ) : Intervals :=
  ((range (n+1)).filter fun i => 1 ≤ i ∧ i ≤ e i ∧ e (i-1) < e i).image
    (fun i => (i, e i))

variable {n i j b : ℕ} {F : Intervals} {x y : Seg} {e : ℕ → ℕ}

theorem roof_le (hf : min i n - 1 ≤ b)
    (hs : ∀ x ∈ F, x.1 ≤ min i n → x.2 ≤ b) : roof n F i ≤ b := by
  apply max_le hf
  apply Finset.sup_le
  intro x hx
  obtain ⟨hx,hl⟩ := mem_filter.mp hx
  exact hs x hx hl

theorem roof_floor (n : ℕ) (F : Intervals) (i : ℕ) : min i n - 1 ≤ roof n F i :=
  le_max_left _ _

theorem endpoint_le_roof (hx : x ∈ F) (hi : x.1 ≤ min i n) :
    x.2 ≤ roof n F i := by
  exact le_trans (Finset.le_sup (f := Prod.snd) (mem_filter.mpr ⟨hx,hi⟩))
    (le_max_right _ _)

theorem roof_mono (n : ℕ) (F : Intervals) : Monotone (roof n F) := by
  intro i j hij
  apply roof_le
  · have h := roof_floor n F j
    omega
  · intro x hx hl
    exact endpoint_le_roof hx (by omega)

theorem roof_profile (h : Antichain n F) : Profile n (roof n F) := by
  constructor
  · apply Nat.eq_zero_of_le_zero
    apply roof_le (by omega)
    intro x hx hl
    have hl' := (h.legal x hx).1
    omega
  · exact roof_mono n F
  · exact roof_floor n F
  · intro i
    exact roof_le (by omega) (fun x hx _ => (h.legal x hx).2.2)
  · intro i
    simp only [roof, min_assoc, min_self]

theorem mem_jumps :
    x ∈ jumps n e ↔ 1 ≤ x.1 ∧ x.1 ≤ n ∧ x.1 ≤ e x.1 ∧
        e (x.1-1) < e x.1 ∧ x.2 = e x.1 := by
  rw [jumps, mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨hr,h1,h2,h3⟩ := mem_filter.mp hi
    exact ⟨h1,Nat.le_of_lt_succ (mem_range.mp hr),h2,h3,rfl⟩
  · rintro ⟨h1,hn,h2,h3,he⟩
    exact ⟨x.1,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hn),h1,h2,h3⟩,
      Prod.ext rfl he.symm⟩

theorem jumps_antichain (h : Profile n e) : Antichain n (jumps n e) := by
  constructor
  · intro x hx
    obtain ⟨h1,_,h2,_,he⟩ := mem_jumps.mp hx
    exact ⟨h1,h2.trans he.ge,he.le.trans (h.top _)⟩
  · intro x hx y hy hxy hyx
    obtain ⟨_,_,_,_,hex⟩ := mem_jumps.mp hx
    obtain ⟨_,_,_,hj,hey⟩ := mem_jumps.mp hy
    have hel : x.1 = y.1 := by
      by_contra hne
      have hle := h.mono (show x.1 ≤ y.1-1 by omega)
      omega
    exact Prod.ext hel (hex.trans ((congrArg e hel).trans hey.symm))

theorem roof_at_member (h : Antichain n F) (hx : x ∈ F) :
    roof n F x.1 = x.2 ∧ roof n F (x.1 - 1) < x.2 := by
  obtain ⟨h1,h2,h3⟩ := h.legal x hx
  constructor
  · apply le_antisymm _ (endpoint_le_roof hx (by omega))
    apply roof_le (by omega)
    intro y hy hl
    by_contra hn
    have he := h.reduced y hy x hx (by omega) (by omega)
    exact hn (congrArg Prod.snd he).le
  · have hu : roof n F (x.1 - 1) ≤ x.2 - 1 := by
      apply roof_le (by omega)
      intro y hy hl
      by_contra hn
      have he := h.reduced y hy x hx (by omega) (by omega)
      have he' : y.1 = x.1 := congrArg Prod.fst he
      omega
    omega

/-- Every genuine jump above the default floor has a witness starting at that index. -/
theorem jumps_subset_roof (n : ℕ) (F : Intervals) : jumps n (roof n F) ⊆ F := by
  intro x hx
  obtain ⟨h1,hn,hr,hj,he⟩ := mem_jumps.mp hx
  by_contra hm
  have hu : roof n F x.1 ≤ x.2 - 1 := by
    apply roof_le (by omega)
    intro y hy hl
    have he' := endpoint_le_roof hy hl
    by_cases hlt : y.1 < x.1
    · have hprev := endpoint_le_roof hy (show y.1 ≤ min (x.1 - 1) n by omega)
      omega
    · by_contra hbad
      have hyx : y = x := Prod.ext (by omega) (by omega)
      exact hm (hyx ▸ hy)
  omega

theorem jumps_roof (h : Antichain n F) : jumps n (roof n F) = F := by
  apply Finset.Subset.antisymm (jumps_subset_roof n F)
  intro x hx
  obtain ⟨h1,h2,h3⟩ := h.legal x hx
  obtain ⟨he,hj⟩ := roof_at_member h hx
  exact mem_jumps.mpr ⟨h1,h2.trans h3,h2.trans he.ge,hj.trans_eq he.symm,he.symm⟩

theorem roof_jumps (h : Profile n e) : roof n (jumps n e) = e := by
  have lower : ∀ i, i ≤ n → e i ≤ roof n (jumps n e) i := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [h.zero]
      exact Nat.zero_le _
    | succ i ih =>
      intro hn
      by_cases hf : e (i+1) < i+1
      · have hl := roof_floor n (jumps n e) (i+1)
        omega
      by_cases hj : e i < e (i+1)
      · have hx : (i+1, e (i+1)) ∈ jumps n e :=
          mem_jumps.mpr ⟨Nat.succ_pos _,hn,le_of_not_gt hf,hj,rfl⟩
        exact endpoint_le_roof hx (show i+1 ≤ min (i+1) n by omega)
      · exact le_trans (le_of_not_gt hj)
          ((ih (by omega)).trans ((roof_mono n (jumps n e)) (Nat.le_succ i)))
  funext i
  apply le_antisymm
  · apply roof_le (h.floor i)
    intro x hx hl
    exact (mem_jumps.mp hx).2.2.2.2.le.trans (h.mono (by omega))
  · exact (h.clamp i).le.trans
      ((lower (min i n) (min_le_right _ _)).trans
        (roof_mono n (jumps n e) (min_le_left _ _)))

def profileEquiv (n : ℕ) : {F : Intervals // Antichain n F} ≃ {e : ℕ → ℕ // Profile n e} where
  toFun F := ⟨roof n F.val, roof_profile F.property⟩
  invFun e := ⟨jumps n e.val, jumps_antichain e.property⟩
  left_inv F := Subtype.ext (jumps_roof F.property)
  right_inv e := Subtype.ext (roof_jumps e.property)

end Profiles

section Caps

variable {A : Family ℕ} {n i j r : ℕ} {F : Intervals} {e : ℕ → ℕ}

/-- The greatest permitted right endpoint at i, with floor i - 1 for a missing singleton. -/
noncomputable def cap (n : ℕ) (A : Family ℕ) (i : ℕ) : ℕ := by
  classical
  exact max (i - 1)
    (((range (n+1)).filter fun r => i ≤ r ∧ A (Icc i r)).sup id)

theorem cap_floor (n : ℕ) (A : Family ℕ) (i : ℕ) : i - 1 ≤ cap n A i := by
  unfold cap
  exact le_max_left _ _

theorem le_cap (hl : i ≤ r) (hr : r ≤ n) (ha : A (Icc i r)) :
    r ≤ cap n A i := by
  classical
  unfold cap
  apply le_trans _ (le_max_right _ _)
  exact Finset.le_sup (f := id)
    (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hr),hl,ha⟩)

theorem cap_mono (n : ℕ) (hd : Down A) : Monotone (cap n A) := by
  classical
  intro i j hij
  have hf := cap_floor n A j
  change max _ _ ≤ cap n A j
  apply max_le (by omega)
  apply Finset.sup_le
  intro r hr
  obtain ⟨hrn,_,ha⟩ := mem_filter.mp hr
  change r ≤ cap n A j
  by_cases hjr : j ≤ r
  · apply le_cap hjr (Nat.le_of_lt_succ (mem_range.mp hrn))
    refine hd ?_ ha
    intro k hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨hij.trans hl,hu⟩
  · omega

theorem allowed_iff_cap (hd : Down A) (h1 : 1 ≤ i) (hl : i ≤ r) (hr : r ≤ n) :
    A (Icc i r) ↔ r ≤ cap n A i := by
  classical
  refine ⟨le_cap hl hr,?_⟩
  intro he
  by_contra hn
  have hu : cap n A i ≤ r - 1 := by
    unfold cap
    apply max_le (by omega)
    apply Finset.sup_le
    intro k hk
    obtain ⟨_,_,ha⟩ := mem_filter.mp hk
    change k ≤ r - 1
    by_contra hk'
    apply hn
    refine hd ?_ ha
    intro t ht
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp ht
    exact mem_Icc.mpr ⟨hlo,by omega⟩
  omega

def Allowed (A : Family ℕ) (F : Intervals) : Prop :=
  ∀ x ∈ F, A (Icc x.1 x.2)

def Bounded (n : ℕ) (A : Family ℕ) (e : ℕ → ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → e i ≤ cap n A i

theorem allowed_iff_bounded (hd : Down A) (h : Antichain n F) :
    Allowed A F ↔ Bounded n A (roof n F) := by
  constructor
  · intro ha i _ _
    apply roof_le
    · have hf := cap_floor n A i
      omega
    · intro x hx hl
      obtain ⟨_,hs,he⟩ := h.legal x hx
      exact (le_cap hs he (ha x hx)).trans (cap_mono n hd (by omega))
  · intro hb x hx
    obtain ⟨h1,hl,hr⟩ := h.legal x hx
    apply (allowed_iff_cap hd h1 hl hr).mpr
    exact (roof_at_member h hx).1.ge.trans (hb x.1 h1 (hl.trans hr))

theorem jumps_allowed (hd : Down A) (h : Profile n e) (hb : Bounded n A e) :
    Allowed A (jumps n e) := by
  apply (allowed_iff_bounded hd (jumps_antichain h)).mpr
  rw [roof_jumps h]
  exact hb

def boundedEquiv (n : ℕ) (A : Family ℕ) (hd : Down A) :
    {F : Intervals // Antichain n F ∧ Allowed A F} ≃
      {e : ℕ → ℕ // Profile n e ∧ Bounded n A e} where
  toFun F := ⟨roof n F.val,roof_profile F.property.1,
    (allowed_iff_bounded hd F.property.1).mp F.property.2⟩
  invFun e := ⟨jumps n e.val,jumps_antichain e.property.1,
    jumps_allowed hd e.property.1 e.property.2⟩
  left_inv F := Subtype.ext (jumps_roof F.property.1)
  right_inv e := Subtype.ext (roof_jumps e.property.1)

end Caps

section Semantics

variable {A F G : Family ℕ} {n : ℕ} {x y : Seg} {e : ℕ → ℕ} {T : Intervals}

def Span (n : ℕ) (g : Finset ℕ) : Prop :=
  ∃ x, Legal n x ∧ g = Icc x.1 x.2

def Shaped (n : ℕ) (A F : Family ℕ) : Prop :=
  ∀ g, Visible A F g → Span n g

def asFamily (T : Intervals) : Family ℕ :=
  fun g => ∃ x ∈ T, g = Icc x.1 x.2

noncomputable def visibleIntervals (n : ℕ) (A F : Family ℕ) : Intervals := by
  classical
  exact ((range (n+1)) ×ˢ (range (n+1))).filter
    (fun x => Legal n x ∧ Visible A F (Icc x.1 x.2))

noncomputable def encode (n : ℕ) (A F : Family ℕ) : ℕ → ℕ :=
  roof n (visibleIntervals n A F)

def decode (n : ℕ) (e : ℕ → ℕ) : Family ℕ := asFamily (jumps n e)

theorem interval_subset (hx : Legal n x) :
    Icc x.1 x.2 ⊆ Icc y.1 y.2 ↔ y.1 ≤ x.1 ∧ x.2 ≤ y.2 := by
  constructor
  · intro hs
    exact ⟨(mem_Icc.mp (hs (mem_Icc.mpr ⟨le_rfl,hx.2.1⟩))).1,
      (mem_Icc.mp (hs (mem_Icc.mpr ⟨hx.2.1,le_rfl⟩))).2⟩
  · rintro ⟨hl,hr⟩ k hk
    obtain ⟨ha,hb⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨hl.trans ha,hb.trans hr⟩

theorem interval_eq (hx : Legal n x) (hy : Legal n y)
    (he : Icc x.1 x.2 = Icc y.1 y.2) : x = y := by
  obtain ⟨h1,h2⟩ := (interval_subset hx (y := y)).mp he.subset
  obtain ⟨h3,h4⟩ := (interval_subset hy (y := x)).mp he.symm.subset
  exact Prod.ext (le_antisymm h3 h1) (le_antisymm h2 h4)

theorem mem_visibleIntervals :
    x ∈ visibleIntervals n A F ↔ Legal n x ∧ Visible A F (Icc x.1 x.2) := by
  classical
  rw [visibleIntervals, mem_filter]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  obtain ⟨_,hl,hr⟩ := h.1
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hl.trans hr)),
    mem_range.mpr (Nat.lt_succ_of_le hr)⟩

theorem visible_antichain (n : ℕ) (A F : Family ℕ) :
    Antichain n (visibleIntervals n A F) := by
  constructor
  · exact fun _ hx => (mem_visibleIntervals.mp hx).1
  · intro x hx y hy hl hr
    obtain ⟨hx',vx⟩ := mem_visibleIntervals.mp hx
    obtain ⟨hy',vy⟩ := mem_visibleIntervals.mp hy
    have hs := (interval_subset hy' (y := x)).mpr ⟨hl,hr⟩
    exact (interval_eq hy' hx' (vx.2.2 _ vy.2.1 hs)).symm

theorem visible_allowed (n : ℕ) (A F : Family ℕ) :
    Allowed A (visibleIntervals n A F) :=
  fun _ hx => (mem_visibleIntervals.mp hx).2.1

theorem encode_profile (n : ℕ) (F : Family ℕ) (hd : Down A) :
    Profile n (encode n A F) ∧ Bounded n A (encode n A F) :=
  ⟨roof_profile (visible_antichain n A F),
    (allowed_iff_bounded hd (visible_antichain n A F)).mp (visible_allowed n A F)⟩

theorem decode_encode (hs : Shaped n A F) : decode n (encode n A F) = Visible A F := by
  unfold decode encode
  rw [jumps_roof (visible_antichain n A F)]
  funext g
  apply propext
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (mem_visibleIntervals.mp hx).2
  · intro hg
    obtain ⟨x,hx,rfl⟩ := hs g hg
    exact ⟨x,mem_visibleIntervals.mpr ⟨hx,hg⟩,rfl⟩

/-- Even if an input contains arbitrary hidden groups, the shape condition is exact. -/
theorem exact_iff_shaped (hd : Down A) :
    Same A F (decode n (encode n A F)) ↔ Shaped n A F := by
  constructor
  · intro he g hg
    obtain ⟨x,hx,hg'⟩ := visible_required hd he hg
    exact ⟨x,(jumps_antichain (encode_profile n F hd).1).legal x hx,hg'⟩
  · intro hs
    rw [decode_encode hs]
    exact fun _ ha => hit_visible hd ha

theorem same_iff_encode (hd : Down A) (hf : Shaped n A F) (hg : Shaped n A G) :
    Same A F G ↔ encode n A F = encode n A G := by
  rw [same_iff_visible hd]
  constructor
  · intro he
    have hvi : visibleIntervals n A F = visibleIntervals n A G := by
      ext x
      rw [mem_visibleIntervals,mem_visibleIntervals,he]
    exact congrArg (roof n) hvi
  · intro he
    rw [← decode_encode hf,← decode_encode hg,he]

theorem visible_asFamily (ht : Antichain n T) (ha : Allowed A T) :
    visibleIntervals n A (asFamily T) = T := by
  ext x
  rw [mem_visibleIntervals]
  constructor
  · rintro ⟨hx,_,⟨y,hy,he⟩,_⟩
    exact (interval_eq hx (ht.legal y hy) he).symm ▸ hy
  · intro hx
    refine ⟨ht.legal x hx,ha x hx,⟨x,hx,rfl⟩,?_⟩
    rintro g ⟨y,hy,rfl⟩ hs
    obtain ⟨hl,hr⟩ := (interval_subset (ht.legal y hy) (y := x)).mp hs
    rw [ht.reduced x hx y hy hl hr]

theorem decode_shaped (A : Family ℕ) (hp : Profile n e) :
    Shaped n A (decode n e) := by
  intro g hg
  obtain ⟨x,hx,he⟩ := hg.2.1
  exact ⟨x,(jumps_antichain hp).legal x hx,he⟩

theorem encode_decode (hd : Down A) (hp : Profile n e) (hb : Bounded n A e) :
    encode n A (decode n e) = e := by
  unfold encode decode
  rw [visible_asFamily (jumps_antichain hp) (jumps_allowed hd hp hb),roof_jumps hp]

/-- Exactly the representable query semantics have a unique bounded profile. -/
theorem unique_profile_iff (hd : Down A) :
    (∃! e, Profile n e ∧ Bounded n A e ∧ Same A F (decode n e)) ↔ Shaped n A F := by
  constructor
  · rintro ⟨e,⟨hp,_,he⟩,_⟩ g hg
    obtain ⟨x,hx,hg'⟩ := visible_required hd he hg
    exact ⟨x,(jumps_antichain hp).legal x hx,hg'⟩
  · intro hs
    obtain ⟨hp,hb⟩ := encode_profile n F hd
    refine ⟨encode n A F,⟨hp,hb,(exact_iff_shaped hd).mpr hs⟩,?_⟩
    rintro e ⟨he,hbe,hsame⟩
    have heq := (same_iff_encode hd hs (decode_shaped A he)).mp hsame
    exact (encode_decode hd he hbe).symm.trans heq.symm

end Semantics

section Counterexample

/-- An exact top-two domain hides singleton groups, although a pair can distinguish them. -/
theorem non_down_counterexample :
    ∃ A F G : Family ℕ, ¬ Down A ∧ Visible A F = Visible A G ∧ ¬ Same A F G := by
  let A : Family ℕ := fun x => x.card = 2
  let F : Family ℕ := fun x => x = {1}
  let G : Family ℕ := fun x => x = {3}
  have hs : ({1} : Finset ℕ) ⊆ {1,2} := by decide
  have ha2 : A {1,2} := by unfold A; decide
  have h1 : ¬ A {1} := by unfold A; decide
  have h3 : ¬ A {3} := by unfold A; decide
  refine ⟨A,F,G,fun hd => h1 (hd hs ha2),?_,?_⟩
  · funext x
    apply propext
    constructor
    · rintro ⟨ha,hf,_⟩
      exact False.elim (h1 ((show x = {1} from hf) ▸ ha))
    · rintro ⟨ha,hg,_⟩
      exact False.elim (h3 ((show x = {3} from hg) ▸ ha))
  · intro he
    obtain ⟨g,hg,hgs⟩ := (he {1,2} ha2).mp ⟨{1},rfl,hs⟩
    have hn : ¬ ({3} : Finset ℕ) ⊆ {1,2} := by decide
    exact hn ((show g = {3} from hg) ▸ hgs)

end Counterexample

section Padding

variable {α : Type*} [DecidableEq α] {k : ℕ} {x y P : Finset α} {F G : Family α}

def Irrelevant (P : Finset α) (F : Family α) : Prop :=
  ∀ g, F g → Disjoint g P

theorem pad_query (hp : k ≤ P.card) (hx : x.card ≤ k) :
    ∃ y, x ⊆ y ∧ y ⊆ x ∪ P ∧ y.card = k :=
  Finset.exists_subsuperset_card_eq Finset.subset_union_left hx
    (hp.trans (Finset.card_le_card Finset.subset_union_right))

theorem padded_hit (hf : Irrelevant P F) (hxy : x ⊆ y) (hy : y ⊆ x ∪ P) :
    Hit F y ↔ Hit F x := by
  constructor
  · rintro ⟨g,hg,hgy⟩
    refine ⟨g,hg,?_⟩
    intro t ht
    exact (mem_union.mp (hy (hgy ht))).resolve_right (Finset.disjoint_left.mp (hf g hg) ht)
  · rintro ⟨g,hg,hgx⟩
    exact ⟨g,hg,hgx.trans hxy⟩

/-- The same irrelevant pool works for both hypotheses, even if x already uses some of it. -/
theorem exact_k_iff_at_most (hp : k ≤ P.card) (hf : Irrelevant P F) (hg : Irrelevant P G) :
    Same (fun x => x.card = k) F G ↔ Same (fun x => x.card ≤ k) F G := by
  constructor
  · intro he x hx
    obtain ⟨y,hxy,hy,hk⟩ := pad_query hp hx
    exact (padded_hit hf hxy hy).symm.trans ((he y hk).trans (padded_hit hg hxy hy))
  · intro he x hx
    exact he x (le_of_eq hx)

theorem exact_k_iff_visible (hp : k ≤ P.card) (hf : Irrelevant P F) (hg : Irrelevant P G) :
    Same (fun x => x.card = k) F G ↔
      Visible (fun x => x.card ≤ k) F = Visible (fun x => x.card ≤ k) G := by
  rw [exact_k_iff_at_most hp hf hg]
  exact same_iff_visible fun _ _ hxy hy => le_trans (Finset.card_le_card hxy) hy

end Padding

#print axioms hit_visible
#print axioms visible_iff_min_positive
#print axioms visible_transfer
#print axioms same_iff_visible
#print axioms visible_required
#print axioms representable_iff
#print axioms same_under_budget
#print axioms roof_le
#print axioms roof_floor
#print axioms endpoint_le_roof
#print axioms roof_mono
#print axioms roof_profile
#print axioms mem_jumps
#print axioms jumps_antichain
#print axioms roof_at_member
#print axioms jumps_subset_roof
#print axioms jumps_roof
#print axioms roof_jumps
#print axioms cap_floor
#print axioms le_cap
#print axioms cap_mono
#print axioms allowed_iff_cap
#print axioms allowed_iff_bounded
#print axioms jumps_allowed
#print axioms interval_subset
#print axioms interval_eq
#print axioms mem_visibleIntervals
#print axioms visible_antichain
#print axioms visible_allowed
#print axioms encode_profile
#print axioms decode_encode
#print axioms exact_iff_shaped
#print axioms same_iff_encode
#print axioms visible_asFamily
#print axioms decode_shaped
#print axioms encode_decode
#print axioms unique_profile_iff
#print axioms non_down_counterexample
#print axioms pad_query
#print axioms padded_hit
#print axioms exact_k_iff_at_most
#print axioms exact_k_iff_visible
#print axioms profileEquiv
#print axioms boundedEquiv

end VisibleRoof
