import Mathlib.Data.Finset.Card

/-! A shared evidence family with no least group under inclusion. -/
namespace ZeroMask
open Finset
variable {α : Type*}
variable {U X Y G H : Finset α} {F : Finset (Finset α)}

/-- The family covers exactly U. Supersets may be redundant. -/
structure Legal (U : Finset α) (F : Finset (Finset α)) : Prop where
  nonempty : F.Nonempty
  inside : ∀ g ∈ F, g ⊆ U
  inhabited : ∀ g ∈ F, g.Nonempty
  cover : ∀ i ∈ U, ∃ g ∈ F, i ∈ g

def Hit (F : Finset (Finset α)) (X : Finset α) : Prop := ∃ g ∈ F, g ⊆ X

/-- Zero is interpreted as absence of a least group, not absence of minimal groups. -/
def NoLeast (F : Finset (Finset α)) : Prop := ∀ g ∈ F, ∃ h ∈ F, ¬g ⊆ h

def Wins (U X Y : Finset α) (F : Finset (Finset α)) : Prop :=
  Legal U F ∧ NoLeast F ∧ Hit F X ∧ ¬Hit F Y

variable [DecidableEq α]

def Test (U X Y : Finset α) : Prop :=
  (X \ Y).Nonempty ∧ (2 ≤ (U \ Y).card ∨ (2 ≤ X.card ∧ 3 ≤ U.card))

theorem necessary (h : Wins U X Y F) : Test U X Y := by
  obtain ⟨hf,hz,⟨g,hg,hgx⟩,hy⟩ := h
  have outside : ∀ k ∈ F, ∃ j ∈ k, j ∉ Y :=
    fun k hk => Finset.not_subset.mp fun hky => hy ⟨k,hk,hky⟩
  obtain ⟨i,hig,hiy⟩ := outside g hg
  refine ⟨⟨i,mem_sdiff.mpr ⟨hgx hig,hiy⟩⟩, ?_⟩
  by_cases htwo : 2 ≤ (U \ Y).card
  · exact Or.inl htwo
  right
  -- Only one page is missing from Y. It must be present in every group.
  have hi : i ∈ U \ Y := mem_sdiff.mpr ⟨hf.inside g hg hig,hiy⟩
  have shared : ∀ k ∈ F, i ∈ k := by
    intro k hk
    obtain ⟨j,hjk,hjy⟩ := outside k hk
    have hj : j ∈ U \ Y := mem_sdiff.mpr ⟨hf.inside k hk hjk,hjy⟩
    have heq : i = j := by
      by_contra hne
      exact htwo (Finset.one_lt_card.mpr ⟨i,hi,j,hj,hne⟩)
    exact heq.symm ▸ hjk
  -- A group must contain something else, or it would be least.
  have large : ∀ k ∈ F, 2 ≤ k.card := by
    intro k hk
    obtain ⟨l,hl,hn⟩ := hz k hk
    obtain ⟨j,hjk,hjl⟩ := Finset.not_subset.mp hn
    refine Finset.one_lt_card.mpr ⟨i,shared k hk,j,hjk,?_⟩
    intro heq
    exact hjl (heq ▸ shared l hl)
  -- The counterexample to g being least is a proper subset of U.
  obtain ⟨k,hk,hn⟩ := hz g hg
  have hproper : k ⊂ U := ⟨hf.inside k hk,fun huk => hn ((hf.inside g hg).trans huk)⟩
  exact ⟨(large g hg).trans (card_le_card hgx), Nat.lt_of_le_of_lt (large k hk) (card_lt_card hproper)⟩

/-- Two incomparable groups, each escaping Y, plus U to ensure coverage. -/
theorem certify (hg : G ⊆ U) (hh : H ⊆ U) (hx : G ⊆ X) (hgy : ¬G ⊆ Y)
    (hhy : ¬H ⊆ Y) (hgh : ¬G ⊆ H) (hhg : ¬H ⊆ G) :
    Wins U X Y {G,H,U} := by
  let F : Finset (Finset α) := {G,H,U}
  have g : G ∈ F := by simp [F]
  have h : H ∈ F := by simp [F]
  have u : U ∈ F := by simp [F]
  have casesF : ∀ k ∈ F, k = G ∨ k = H ∨ k = U := by
    simp only [F,mem_insert,mem_singleton]
    exact fun _ hk => hk
  have miss : ∀ k ∈ F, ¬k ⊆ Y := by
    intro k hk
    rcases casesF k hk with rfl | rfl | rfl
    · exact hgy
    · exact hhy
    · exact fun hu => hgy (hg.trans hu)
  refine ⟨⟨⟨U,u⟩, ?_, ?_, fun i hi => ⟨U,u,hi⟩⟩, ?_, ⟨G,g,hx⟩, ?_⟩
  · intro k hk
    rcases casesF k hk with rfl | rfl | rfl
    · exact hg
    · exact hh
    · exact Subset.rfl
  · intro k hk
    obtain ⟨i,hi,_⟩ := Finset.not_subset.mp (miss k hk)
    exact ⟨i,hi⟩
  · intro k hk
    rcases casesF k hk with rfl | rfl | rfl
    · exact ⟨H,h,hgh⟩
    · exact ⟨G,g,hhg⟩
    · exact ⟨H,h,fun huh => hgh (hg.trans huh)⟩
  · rintro ⟨k,hk,hky⟩
    exact miss k hk hky

theorem sufficient (hx : X ⊆ U) (ht : Test U X Y) :
    ∃ F, Wins U X Y F := by
  obtain ⟨⟨i,hi⟩,hcase⟩ := ht
  obtain ⟨hix,hiy⟩ := mem_sdiff.mp hi
  have hiu := hx hix
  rcases hcase with htwo | ⟨hlarge,hthree⟩
  · obtain ⟨j,hj,hji⟩ := Finset.exists_mem_ne htwo i
    obtain ⟨hju,hjy⟩ := mem_sdiff.mp hj
    refine ⟨_,certify (G := {i}) (H := {j}) (singleton_subset_iff.mpr hiu)
      (singleton_subset_iff.mpr hju) (singleton_subset_iff.mpr hix) ?_ ?_ ?_ ?_⟩
    · exact fun hs => hiy (singleton_subset_iff.mp hs)
    · exact fun hs => hjy (singleton_subset_iff.mp hs)
    · exact fun hs => hji.symm (mem_singleton.mp (singleton_subset_iff.mp hs))
    · exact fun hs => hji (mem_singleton.mp (singleton_subset_iff.mp hs))
  · obtain ⟨a,hax,hai⟩ := Finset.exists_mem_ne hlarge i
    have hpair : ({i,a} : Finset α).card = 2 := card_pair_eq_two_iff.mpr hai.symm
    have hlt : ({i,a} : Finset α).card < U.card := by rw [hpair]; exact hthree
    obtain ⟨b,hb⟩ := sdiff_nonempty_of_card_lt_card hlt
    obtain ⟨hbu,hbout⟩ := mem_sdiff.mp hb
    have hgx : ({i,a} : Finset α) ⊆ X :=
      insert_subset hix (singleton_subset_iff.mpr hax)
    have hhu : ({i,b} : Finset α) ⊆ U :=
      insert_subset hiu (singleton_subset_iff.mpr hbu)
    refine ⟨_, certify (hgx.trans hx) hhu hgx ?_ ?_ ?_ ?_⟩
    · exact fun hs => hiy (hs (mem_insert_self _ _))
    · exact fun hs => hiy (hs (mem_insert_self _ _))
    · intro hs
      have ha : a ∈ ({i,b} : Finset α) := hs (by simp)
      rcases mem_insert.mp ha with heq | ha'
      · exact hai heq
      · apply hbout
        rw [← mem_singleton.mp ha']
        simp
    · exact fun hs => hbout (hs (by simp))

theorem joint_iff (hx : X ⊆ U) :
    (∃ F, Wins U X Y F) ↔ Test U X Y :=
  ⟨fun ⟨_,h⟩ => necessary h, sufficient hx⟩

#print axioms necessary
#print axioms certify
#print axioms sufficient
#print axioms joint_iff

end ZeroMask
