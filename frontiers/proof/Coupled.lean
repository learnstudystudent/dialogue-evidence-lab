import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic

/-! Sharp bounds for a shared family of evidence groups. -/
namespace Coupled

open Finset

variable {α : Type*} {U G : Finset α} {F : Finset (Finset α)} {s t : ℕ}
variable {a b : α → ℕ}

/-- Coverage, no outside items, and a size floor. Supersets may be redundant. -/
structure Legal (U : Finset α) (s : ℕ) (F : Finset (Finset α)) : Prop where
  cover : ∀ i ∈ U, ∃ g ∈ F, i ∈ g
  inside : ∀ g ∈ F, g ⊆ U
  large : ∀ g ∈ F, s ≤ g.card

theorem Legal.nonempty (h : Legal U s F) (hU : U.Nonempty) : F.Nonempty := by
  obtain ⟨i, hi⟩ := hU
  obtain ⟨g, hg, _⟩ := h.cover i hi
  exact ⟨g, hg⟩

/-- The empty-family value is unused for a legal instance with nonempty universe. -/
noncomputable def hit (F : Finset (Finset α)) (r : α → ℕ) : ℕ :=
  if h : F.Nonempty then F.inf' h (fun g => g.sup r) else 0

theorem first_group (h : F.Nonempty) (r : α → ℕ) :
    ∃ g ∈ F, hit F r = g.sup r := by
  rw [hit, dite_eq_left h]
  exact exists_mem_eq_inf' h _

theorem hit_le (hg : G ∈ F) (r : α → ℕ) : hit F r ≤ G.sup r := by
  rw [hit, dite_eq_left (show F.Nonempty from ⟨G, hg⟩)]
  exact inf'_le (fun g => g.sup r) hg

theorem peak_item (hG : G.Nonempty) (r : α → ℕ) :
    ∃ i ∈ G, G.sup r = r i := by
  obtain ⟨i, hi, hm⟩ := G.exists_max_image r hG
  exact ⟨i, hi, le_antisymm (Finset.sup_le hm) (le_sup hi)⟩

theorem hit_item (hs : 0 < s) (hU : U.Nonempty) (hF : Legal U s F) (r : α → ℕ) :
    ∃ i ∈ U, hit F r = r i := by
  obtain ⟨g, hg, eg⟩ := first_group (hF.nonempty hU) r
  obtain ⟨i, hi, ei⟩ := peak_item (card_pos.mp (hs.trans_le (hF.large g hg))) r
  exact ⟨i, hF.inside g hg hi, eg.trans ei⟩

/-- Multiplicities of tied ranks count distinct items. -/
def through (U : Finset α) (r : α → ℕ) (t : ℕ) : Finset α :=
  U.filter fun i => r i ≤ t

theorem through_mono (r : α → ℕ) {x y : ℕ} (h : x ≤ y) :
    through U r x ⊆ through U r y := by
  intro i hi
  obtain ⟨hiU,hi'⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hiU, hi'.trans h⟩

theorem enough (r : α → ℕ) (h : s ≤ U.card) :
    ∃ t, s ≤ (through U r t).card := by
  refine ⟨U.sup r, h.trans (card_le_card ?_)⟩
  intro i hi
  exact mem_filter.mpr ⟨hi, le_sup hi⟩

/-- The least threshold containing at least s members of U, one-based for s > 0. -/
noncomputable def cutoff (r : α → ℕ) (h : s ≤ U.card) : ℕ :=
  Nat.find (enough r h)

theorem cutoff_le_iff (r : α → ℕ) (h : s ≤ U.card) (t : ℕ) :
    cutoff r h ≤ t ↔ s ≤ (through U r t).card := by
  constructor
  · intro hle
    exact (Nat.find_spec (enough r h)).trans (card_le_card (through_mono r hle))
  · exact Nat.find_min' (enough r h)

theorem cutoff_item (r : α → ℕ) (hs : 0 < s) (h : s ≤ U.card) :
    ∃ i ∈ U, cutoff r h = r i := by
  have hh := (cutoff_le_iff r h _).mp le_rfl
  obtain ⟨i,hi,hm⟩ := (through U r (cutoff r h)).exists_max_image r
    (card_pos.mp (hs.trans_le hh))
  obtain ⟨hiU,hi'⟩ := mem_filter.mp hi
  refine ⟨i, hiU, le_antisymm ((cutoff_le_iff r h _).mpr (hh.trans (card_le_card ?_))) hi'⟩
  intro j hj
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1, hm j hj⟩

theorem floor_le (r : α → ℕ) (h : s ≤ U.card) (hsub : G ⊆ U) (hg : s ≤ G.card) :
    cutoff r h ≤ G.sup r := by
  refine (cutoff_le_iff r h _).mpr (hg.trans (card_le_card ?_))
  intro i hi
  exact mem_filter.mpr ⟨hsub hi, le_sup hi⟩

/-- Pick a size-s witness around a prescribed item, with no tie-breaking assumption. -/
theorem support (r : α → ℕ) (hs : 0 < s) (h : s ≤ U.card) {i : α} (hi : i ∈ U) :
    ∃ g : Finset α, i ∈ g ∧ g ⊆ U ∧ g.card = s ∧ g.sup r ≤ max (r i) (cutoff r h) := by
  classical
  let t := max (r i) (cutoff r h)
  have hi' : ({i} : Finset α) ⊆ through U r t :=
    singleton_subset_iff.mpr (mem_filter.mpr ⟨hi, le_max_left _ _⟩)
  have hs' : ({i} : Finset α).card ≤ s := by rw [card_singleton]; exact hs
  have ht : s ≤ (through U r t).card := (cutoff_le_iff r h t).mp (le_max_right _ _)
  obtain ⟨g, h₁, h₂, h₃⟩ := exists_subsuperset_card_eq hi' hs' ht
  exact ⟨g, singleton_subset_iff.mp h₁, fun _ hj => (mem_filter.mp (h₂ hj)).1, h₃,
    Finset.sup_le (fun _ hj => (mem_filter.mp (h₂ hj)).2)⟩

theorem clipped_item (r : α → ℕ) (hs : 0 < s) (h : s ≤ U.card) {i : α} (hi : i ∈ U) :
    ∃ j ∈ U, max (r i) (cutoff r h) = r j := by
  rcases le_total (r i) (cutoff r h) with hle | hle
  · rw [max_eq_right hle]
    exact cutoff_item r hs h
  · exact ⟨i, hi, max_eq_left hle⟩

variable {K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- No utility values outside the observed ranks are needed. -/
def DecreasingOn (U : Finset α) (r : α → ℕ) (w : ℕ → K) : Prop :=
  ∀ {x y : ℕ}, (∃ i ∈ U, x = r i) → (∃ i ∈ U, y = r i) → x ≤ y → w y ≤ w x

noncomputable def gap (a b : α → ℕ) (w : ℕ → K) (F : Finset (Finset α)) : K :=
  w (hit F a) - w (hit F b)

noncomputable def value (a b : α → ℕ) (w : ℕ → K) (h : s ≤ U.card) (i : α) : K :=
  w (max (a i) (cutoff a h)) - w (b i)

noncomputable def bound (a b : α → ℕ) (w : ℕ → K) (hs : 0 < s) (h : s ≤ U.card) : K :=
  U.sup' (card_pos.mp (hs.trans_le h)) (value a b w h)

variable {w : ℕ → K}

/-- For a shared family, an item of the first completed group under a bounds both scores. -/
theorem upper (hs : 0 < s) (h : s ≤ U.card) (ha : DecreasingOn U a w) (hb : DecreasingOn U b w)
    (hF : Legal U s F) : gap a b w F ≤ bound a b w hs h := by
  have hU := card_pos.mp (hs.trans_le h)
  obtain ⟨g,hg,eg⟩ := first_group (hF.nonempty hU) a
  obtain ⟨i,hi,ei⟩ := peak_item (card_pos.mp (hs.trans_le (hF.large g hg))) b
  have hiU := hF.inside g hg hi
  have hA : max (a i) (cutoff a h) ≤ hit F a := by
    rw [eg]
    exact max_le (le_sup hi) (floor_le a h (hF.inside g hg) (hF.large g hg))
  have hB : hit F b ≤ b i := (hit_le hg b).trans_eq ei
  apply le_trans _ (Finset.le_sup' (value a b w h) hiU)
  exact sub_le_sub (ha (clipped_item a hs h hiU) (hit_item hs hU hF a) hA)
    (hb (hit_item hs hU hF b) ⟨i, hiU, rfl⟩ hB)

variable [DecidableEq α]

theorem pair_legal (h : s ≤ U.card) (hsub : G ⊆ U) (hg : G.card = s) :
    Legal U s {G, U} := by
  refine ⟨fun i hi => ⟨U, by simp, hi⟩, ?_, ?_⟩
  · intro g hmem
    rcases mem_insert.mp hmem with rfl | hmem
    · exact hsub
    · rw [mem_singleton.mp hmem]
  · intro g hmem
    rcases mem_insert.mp hmem with rfl | hmem
    · exact hg.ge
    · rw [mem_singleton.mp hmem]
      exact h

/-- Any size-s support containing i and meeting its clipped cutoff is a witness for i. -/
theorem pair_lower (hs : 0 < s) (h : s ≤ U.card) (ha : DecreasingOn U a w)
    (hb : DecreasingOn U b w) {i : α} (hi : i ∈ G) (hsub : G ⊆ U) (hg : G.card = s)
    (hclip : G.sup a ≤ max (a i) (cutoff a h)) :
    value a b w h i ≤ gap a b w {G, U} := by
  have hF := pair_legal h hsub hg
  have hU := card_pos.mp (hs.trans_le h)
  have hA := (hit_le (show G ∈ ({G,U} : Finset (Finset α)) by simp) a).trans hclip
  have hB : b i ≤ hit {G,U} b := by
    obtain ⟨g, hm, eg⟩ := first_group (hF.nonempty hU) b
    rw [eg]
    apply le_sup
    rcases mem_insert.mp hm with rfl | hm
    · exact hi
    · rw [mem_singleton.mp hm]
      exact hsub hi
  exact sub_le_sub (ha (hit_item hs hU hF a) (clipped_item a hs h (hsub hi)) hA)
    (hb ⟨i, hsub hi, rfl⟩ (hit_item hs hU hF b) hB)

theorem attained (hs : 0 < s) (h : s ≤ U.card) (ha : DecreasingOn U a w)
    (hb : DecreasingOn U b w) :
    ∃ G : Finset α, G ⊆ U ∧ G.card = s ∧ Legal U s {G,U} ∧
      gap a b w {G,U} = bound a b w hs h := by
  obtain ⟨i,hi,ei⟩ := exists_mem_eq_sup' (card_pos.mp (hs.trans_le h)) (value a b w h)
  obtain ⟨G,hg,hsu,he,hc⟩ := support a hs h hi
  have hF := pair_legal h hsu he
  refine ⟨G,hsu,he,hF,le_antisymm (upper hs h ha hb hF) ?_⟩
  exact ei.trans_le (pair_lower hs h ha hb hg hsu he hc)

/-- Set of possible gaps. Set exactSize to true to additionally require a size-s row. -/
def possible (U : Finset α) (s : ℕ) (a b : α → ℕ) (w : ℕ → K) (exactSize : Bool) : Set K :=
  {x | ∃ F, Legal U s F ∧ (exactSize = true → ∃ g ∈ F, g.card = s) ∧ x = gap a b w F}

/-- Both group-size regimes have the same exact maximum, never an independent-family bound. -/
theorem sharp (hs : 0 < s) (h : s ≤ U.card) (ha : DecreasingOn U a w)
    (hb : DecreasingOn U b w) (exactSize : Bool) :
    IsGreatest (possible U s a b w exactSize) (bound a b w hs h) := by
  classical
  constructor
  · obtain ⟨G,_,he,hF,eg⟩ := attained hs h ha hb
    exact ⟨{G,U}, hF, fun _ => ⟨G, by simp, he⟩, eg.symm⟩
  · rintro x ⟨F,hF,_,rfl⟩
    exact upper hs h ha hb hF

theorem sharp_real {v : ℕ → ℝ} (hs : 0 < s) (h : s ≤ U.card)
    (ha : DecreasingOn U a v) (hb : DecreasingOn U b v) (exactSize : Bool) :
    IsGreatest (possible U s a b v exactSize) (bound a b v hs h) :=
  sharp hs h ha hb exactSize

/-- Two positive pairs and their two negative swaps cannot be separated by one additive score. -/
theorem swap_obstruction (x₁ x₂ x₃ x₄ τ : ℝ) (p : τ ≤ x₁ + x₂) (q : τ ≤ x₃ + x₄)
    (r : x₁ + x₃ < τ) (t : x₂ + x₄ < τ) : False := by
  have h := add_le_add p q
  rw [add_add_add_comm x₁ x₂ x₃ x₄] at h
  exact (not_lt_of_ge h) (add_lt_add r t)

#print axioms cutoff_le_iff
#print axioms upper
#print axioms pair_lower
#print axioms attained
#print axioms sharp
#print axioms sharp_real
#print axioms swap_obstruction

end Coupled
