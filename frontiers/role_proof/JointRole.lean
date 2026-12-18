import Mathlib.Data.Finset.Card

/-! Existence of one common evidence family separating X from Y, with exact role information. -/
namespace JointRole

open Finset
variable {α : Type*}
variable {U M P X Y G : Finset α} {F : Finset (Finset α)}

structure Legal (U : Finset α) (F : Finset (Finset α)) : Prop where
  inside : ∀ g ∈ F, g ⊆ U
  nonempty : ∀ g ∈ F, g.Nonempty
  cover : ∀ i ∈ U, ∃ g ∈ F, i ∈ g

def Hit (F : Finset (Finset α)) (X : Finset α) : Prop := ∃ g ∈ F, g ⊆ X

def Wins (U X Y : Finset α) (F : Finset (Finset α)) : Prop :=
  Legal U F ∧ Hit F X ∧ ¬Hit F Y

theorem certify (hu : U ∈ F) (hx : X ∈ F) (hin : ∀ g ∈ F, g ⊆ U)
    (out : ∀ g ∈ F, ¬g ⊆ Y) : Wins U X Y F := by
  refine ⟨⟨hin, ?_, fun i hi => ⟨U, hu, hi⟩⟩, ⟨X,hx,Subset.rfl⟩, ?_⟩
  · intro g hg
    obtain ⟨i,hi,_⟩ := Finset.not_subset.mp (out g hg)
    exact ⟨i,hi⟩
  · rintro ⟨g,hg,h⟩
    exact out g hg h

variable [DecidableEq α]

theorem Wins.difference (h : Wins U X Y F) : (X \ Y).Nonempty := by
  obtain ⟨g,hg,hs⟩ := h.2.1
  exact sdiff_nonempty.mpr fun hxy => h.2.2 ⟨g,hg,hs.trans hxy⟩

/-- The marked pages are exactly the intersection, including the reverse inclusion. -/
def Common (M : Finset α) (F : Finset (Finset α)) : Prop :=
  ∀ i, i ∈ M ↔ ∀ g ∈ F, i ∈ g

def CommonTest (U M X Y : Finset α) : Prop :=
  M ⊆ X ∧ (X \ Y).Nonempty ∧ (¬M ⊆ Y ∨ 2 ≤ (U \ Y).card)

theorem necessary (h : Wins U X Y F) (hm : Common M F) : CommonTest U M X Y := by
  obtain ⟨g,hg,hs⟩ := h.2.1
  refine ⟨fun i hi => hs ((hm i).mp hi g hg), h.difference, ?_⟩
  by_cases hmy : M ⊆ Y
  · right
    obtain ⟨i,hig,hiy⟩ := Finset.not_subset.mp (show ¬g ⊆ Y from fun hy => h.2.2 ⟨g,hg,hy⟩)
    have hi : i ∈ U \ Y := mem_sdiff.mpr ⟨h.1.inside g hg hig, hiy⟩
    apply Finset.one_lt_card.mpr
    by_contra hbad
    apply hiy
    apply hmy
    apply (hm i).mpr
    intro g' hg'
    obtain ⟨j,hjg,hjy⟩ := Finset.not_subset.mp (show ¬g' ⊆ Y from fun hy => h.2.2 ⟨g',hg',hy⟩)
    have hj : j ∈ U \ Y := mem_sdiff.mpr ⟨h.1.inside g' hg' hjg, hjy⟩
    have heq : i = j := by
      by_contra hne
      exact hbad ⟨i,hi,j,hj,hne⟩
    exact heq.symm ▸ hjg
  · exact Or.inl hmy

/-- Keep U, X, and an omitted-page witness for every unmarked page. -/
def witness (U M X : Finset α) : Finset (Finset α) :=
  insert U (insert X ((U \ M).image fun j => U.erase j))

theorem witness_mem :
    G ∈ witness U M X ↔ G = U ∨ G = X ∨ ∃ j ∈ U \ M, U.erase j = G := by
  simp only [witness, mem_insert, mem_image]

theorem witness_works (hx : X ⊆ U) (hc : CommonTest U M X Y) :
    Wins U X Y (witness U M X) ∧ Common M (witness U M X) := by
  obtain ⟨hm,hd,ht⟩ := hc
  have hu : U ∈ witness U M X := witness_mem.mpr (Or.inl rfl)
  have hM : ∀ g ∈ witness U M X, M ⊆ g := by
    intro g hg
    rcases witness_mem.mp hg with rfl | rfl | ⟨j,hj,rfl⟩
    · exact hm.trans hx
    · exact hm
    · intro i hi
      refine mem_erase.mpr ⟨?_, hx (hm hi)⟩
      intro e
      exact (mem_sdiff.mp hj).2 (e ▸ hi)
  constructor
  · apply certify hu (witness_mem.mpr (Or.inr (Or.inl rfl)))
    · intro g hg
      rcases witness_mem.mp hg with rfl | rfl | ⟨j,_,rfl⟩
      · exact Subset.rfl
      · exact hx
      · exact erase_subset j U
    · intro g hg hgY
      rcases ht with hn | ht
      · exact hn ((hM g hg).trans hgY)
      rcases witness_mem.mp hg with rfl | rfl | ⟨j,_,rfl⟩
      · exact sdiff_nonempty.mp hd (hx.trans hgY)
      · exact sdiff_nonempty.mp hd hgY
      · obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp ht
        have same : ∀ i ∈ U \ Y, i = j := by
          intro i hi
          by_contra hij
          exact (mem_sdiff.mp hi).2 (hgY (mem_erase.mpr ⟨hij,(mem_sdiff.mp hi).1⟩))
        exact hab ((same a ha).trans (same b hb).symm)
  · intro i
    refine ⟨fun hi g hg => hM g hg hi, ?_⟩
    intro hall
    by_contra hnot
    have hi : i ∈ U \ M := mem_sdiff.mpr ⟨hall U hu,hnot⟩
    have he : U.erase i ∈ witness U M X := witness_mem.mpr (Or.inr (Or.inr ⟨i,hi,rfl⟩))
    exact notMem_erase i U (hall _ he)

theorem joint_iff (hx : X ⊆ U) :
    (∃ F, Wins U X Y F ∧ Common M F) ↔ CommonTest U M X Y := by
  constructor
  · rintro ⟨F,h,hM⟩
    exact necessary h hM
  · intro ht
    exact ⟨_,witness_works hx ht⟩

/-- Exactly the pages for which the singleton is a group. No intersection is prescribed. -/
def Singles (P : Finset α) (F : Finset (Finset α)) : Prop :=
  ∀ i, i ∈ P ↔ ({i} : Finset α) ∈ F

def SingleTest (U P X Y : Finset α) : Prop :=
  (X \ Y).Nonempty ∧ Y ≠ U ∧ Y ∩ P = ∅ ∧ (2 ≤ X.card ∨ (X ∩ P).Nonempty)

theorem single_necessary (h : Wins U X Y F) (hp : Singles P F) : SingleTest U P X Y := by
  obtain ⟨g,hg,hs⟩ := h.2.1
  refine ⟨h.difference, ?_, ?_, ?_⟩
  · rintro rfl
    exact h.2.2 ⟨g,hg,h.1.inside g hg⟩
  · ext i
    constructor
    · intro hi
      obtain ⟨hy,hp'⟩ := mem_inter.mp hi
      exact (h.2.2 ⟨{i},(hp i).mp hp',singleton_subset_iff.mpr hy⟩).elim
    · exact fun hi => (notMem_empty i hi).elim
  · by_cases hc : 2 ≤ X.card
    · exact Or.inl hc
    right
    have hg₀ := card_pos.mpr (h.1.nonempty g hg)
    have hg₁ := card_le_card hs
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show g.card = 1 by omega)
    exact ⟨i,mem_inter.mpr ⟨singleton_subset_iff.mp hs,(hp i).mpr hg⟩⟩

/-- Including X is harmless even when it already contains a sufficient page.
If X is a singleton, the criterion guarantees that its page belongs to P. -/
def singleWitness (U P X : Finset α) : Finset (Finset α) :=
  insert U (insert X (P.image fun i => ({i} : Finset α)))

theorem singleWitness_mem :
    G ∈ singleWitness U P X ↔ G = U ∨ G = X ∨ ∃ i ∈ P, ({i} : Finset α) = G := by
  simp only [singleWitness, mem_insert, mem_image]

theorem singleWitness_works (hx : X ⊆ U) (hp : P ⊆ U) (hone : U.card = 1 → P = U)
    (ht : SingleTest U P X Y) : Wins U X Y (singleWitness U P X) ∧ Singles P (singleWitness U P X) := by
  obtain ⟨hd,_,hdis,hsize⟩ := ht
  constructor
  · apply certify (singleWitness_mem.mpr (Or.inl rfl)) (singleWitness_mem.mpr (Or.inr (Or.inl rfl)))
    · intro g hg
      rcases singleWitness_mem.mp hg with rfl | rfl | ⟨i,hi,rfl⟩
      · exact Subset.rfl
      · exact hx
      · exact singleton_subset_iff.mpr (hp hi)
    · intro g hg hgy
      rcases singleWitness_mem.mp hg with rfl | rfl | ⟨i,hi,rfl⟩
      · exact sdiff_nonempty.mp hd (hx.trans hgy)
      · exact sdiff_nonempty.mp hd hgy
      · have hmem : i ∈ Y ∩ P := mem_inter.mpr ⟨singleton_subset_iff.mp hgy,hi⟩
        rw [hdis] at hmem
        exact notMem_empty i hmem
  · intro i
    constructor
    · intro hi
      exact singleWitness_mem.mpr (Or.inr (Or.inr ⟨i,hi,rfl⟩))
    · intro hi
      rcases singleWitness_mem.mp hi with he | he | ⟨j,hj,he⟩
      · rw [hone (by rw [← he,card_singleton]), ← he]
        exact mem_singleton_self i
      · rcases hsize with hsize | ⟨j,hj⟩
        · rw [← he,card_singleton] at hsize
          omega
        · obtain ⟨hjx,hjp⟩ := mem_inter.mp hj
          rw [← he] at hjx
          exact (mem_singleton.mp hjx) ▸ hjp
      · have hji : j = i := by simpa using he
        exact hji ▸ hj

theorem single_joint_iff (hx : X ⊆ U) (hp : P ⊆ U) (hone : U.card = 1 → P = U) :
    (∃ F, Wins U X Y F ∧ Singles P F) ↔ SingleTest U P X Y := by
  constructor
  · rintro ⟨F,h,hP⟩
    exact single_necessary h hP
  · intro ht
    exact ⟨_,singleWitness_works hx hp hone ht⟩

#print axioms single_necessary
#print axioms singleWitness_works
#print axioms single_joint_iff
#print axioms necessary
#print axioms witness_works
#print axioms joint_iff

end JointRole
