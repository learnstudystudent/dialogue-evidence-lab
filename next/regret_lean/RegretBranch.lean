import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Rat

/-! Complete branching and a midpoint guarantee for finite minimax-regret selection. -/

namespace RegretBranch

open Finset

variable {α ι R : Type*} [DecidableEq ι] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

structure Game (α ι R : Type*) where
  reward : α → R
  features : α → Finset ι
  weight : ι → R

namespace Game

variable (G : Game α ι R) {S T J : Finset ι} {x y x₀ y₀ : α} {B : R}

def Nonneg : Prop := ∀ i, 0 ≤ G.weight i

def mass (S : Finset ι) : R := ∑ i ∈ S, G.weight i

def extra (y x : α) : Finset ι := G.features y \ G.features x

def gap (y x : α) : R := G.reward y - G.reward x + G.mass (G.extra y x)

def mid (x : α) : R := G.reward x + G.mass (G.features x) / 2

def Leads (T : Finset ι) (x₀ : α) : Prop :=
  T ⊆ G.features x₀ ∧ ∀ x, T ⊆ G.features x → G.reward x ≤ G.reward x₀

omit [DecidableEq ι] in
theorem mass_mono (hn : G.Nonneg) (h : S ⊆ T) : G.mass S ≤ G.mass T :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hn i)

omit [DecidableEq ι] in
theorem mass_nonneg (hn : G.Nonneg) (S : Finset ι) : 0 ≤ G.mass S :=
  Finset.sum_nonneg fun i _ => hn i

omit [DecidableEq ι] [IsStrictOrderedRing R] in
theorem mass_pos_witness (hn : G.Nonneg) (hp : 0 < G.mass S) :
    ∃ i ∈ S, 0 < G.weight i := by
  by_contra h
  have hz : G.mass S = 0 := Finset.sum_eq_zero fun i hi =>
    le_antisymm (le_of_not_gt fun hpos => h ⟨i,hi,hpos⟩) (hn i)
  exact hp.ne hz.symm

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem mass_split (S T : Finset ι) :
    G.mass (S \ T) + G.mass (S ∩ T) = G.mass S := by
  have hd : Disjoint (S \ T) (S ∩ T) := by
    apply Finset.disjoint_left.mpr
    intro i hi h
    exact (mem_sdiff.mp hi).2 (mem_inter.mp h).2
  unfold mass
  rw [← Finset.sum_union hd,sdiff_union_inter]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem mass_union_diff (S T : Finset ι) :
    G.mass (S \ T) + G.mass T = G.mass (S ∪ T) := by
  unfold mass
  rw [← Finset.sum_union Finset.sdiff_disjoint,sdiff_union_self_eq_union]

theorem mass_union_le (hn : G.Nonneg) (S T : Finset ι) :
    G.mass (S ∪ T) ≤ G.mass S + G.mass T := by
  rw [← G.mass_union_diff]
  exact add_le_add_left (G.mass_mono hn sdiff_subset) _

variable [Fintype α]

omit [Field R] [IsStrictOrderedRing R] in
theorem leader_exists (h : ∃ x, T ⊆ G.features x) : ∃ x₀, G.Leads T x₀ := by
  obtain ⟨x,hx⟩ := h
  let V := univ.filter fun y => T ⊆ G.features y
  have hv : V.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨x₀,hx₀,hbest⟩ := V.exists_max_image G.reward hv
  exact ⟨x₀,(mem_filter.mp hx₀).2,fun y hy => hbest y (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩

variable [Nonempty α]

def regret (x : α) : R :=
  univ.sup' univ_nonempty fun y => G.gap y x

omit [IsStrictOrderedRing R] in
theorem gap_le (y x : α) : G.gap y x ≤ G.regret x :=
  Finset.le_sup' (fun y => G.gap y x) (mem_univ y)

omit [IsStrictOrderedRing R] in
theorem witness (x : α) : ∃ y, G.regret x = G.gap y x := by
  obtain ⟨y,_,he⟩ := Finset.exists_mem_eq_sup' univ_nonempty (fun y => G.gap y x)
  exact ⟨y,he⟩

omit [IsStrictOrderedRing R] in
theorem regret_nonneg (x : α) : 0 ≤ G.regret x := by
  have h := G.gap_le x x
  simpa [gap,extra,mass] using h

/-- Even fixing the old worst opponent gives a lower bound on the new regret. -/
theorem saving_bound (hn : G.Nonneg) (hw : G.regret x₀ = G.gap y₀ x₀) (x : α) :
    G.regret x₀ - G.regret x + (G.reward x₀ - G.reward x) ≤
      G.mass (G.extra y₀ x₀ ∩ G.features x) := by
  have hs : G.extra y₀ x₀ \ G.features x ⊆ G.extra y₀ x := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,hb⟩
  have hpart := G.mass_split (G.extra y₀ x₀) (G.features x)
  have hm := G.mass_mono hn hs
  have hx := G.gap_le y₀ x
  unfold gap at hw hx
  linarith only [hw,hpart,hm,hx]

theorem required_mass (hn : G.Nonneg) (hl : G.Leads T x₀)
    (hw : G.regret x₀ = G.gap y₀ x₀) (hx : T ⊆ G.features x) (hb : G.regret x < B) :
    G.regret x₀ - B < G.mass (G.extra y₀ x₀ ∩ G.features x) := by
  linarith only [G.saving_bound hn hw x,hl.2 x hx,hb]

/-- The retained set J may omit up to the entire non-improvement margin. -/
theorem branch_restricted (hn : G.Nonneg) (hl : G.Leads T x₀)
    (hw : G.regret x₀ = G.gap y₀ x₀) (hj : J ⊆ G.extra y₀ x₀)
    (ho : G.mass (G.extra y₀ x₀ \ J) ≤ G.regret x₀ - B)
    (hx : T ⊆ G.features x) (hb : G.regret x < B) :
    ∃ i ∈ J, 0 < G.weight i ∧ i ∉ T ∧ insert i T ⊆ G.features x := by
  let D := G.extra y₀ x₀ ∩ G.features x
  have hr : G.regret x₀ - B < G.mass D := G.required_mass hn hl hw hx hb
  have hsub : D \ J ⊆ G.extra y₀ x₀ \ J := by
    intro i hi
    obtain ⟨ha,hb'⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨(mem_inter.mp ha).1,hb'⟩
  have hpos : 0 < G.mass (D ∩ J) := by
    linarith only [G.mass_mono hn hsub,G.mass_split D J,hr,ho]
  obtain ⟨i,hi,hi'⟩ := G.mass_pos_witness hn hpos
  obtain ⟨hd,hij⟩ := mem_inter.mp hi
  have hiT : i ∉ T := fun h => (mem_sdiff.mp (hj hij)).2 (hl.1 h)
  exact ⟨i,hij,hi',hiT,insert_subset_iff.mpr ⟨(mem_inter.mp hd).2,hx⟩⟩

theorem branch_all (hn : G.Nonneg) (hl : G.Leads T x₀)
    (hw : G.regret x₀ = G.gap y₀ x₀) (hB : B ≤ G.regret x₀)
    (hx : T ⊆ G.features x) (hb : G.regret x < B) :
    ∃ i ∈ G.extra y₀ x₀, 0 < G.weight i ∧ i ∉ T ∧ insert i T ⊆ G.features x := by
  apply G.branch_restricted hn hl hw (Subset.rfl) _ hx hb
  simpa [mass] using sub_nonneg.mpr hB

theorem branch_iff (hn : G.Nonneg) (hl : G.Leads T x₀)
    (hw : G.regret x₀ = G.gap y₀ x₀) (hj : J ⊆ G.extra y₀ x₀)
    (ho : G.mass (G.extra y₀ x₀ \ J) ≤ G.regret x₀ - B) :
    (∃ x, T ⊆ G.features x ∧ G.regret x < B) ↔
    ∃ i ∈ J, 0 < G.weight i ∧ T ⊂ insert i T ∧
      ∃ x, insert i T ⊆ G.features x ∧ G.regret x < B := by
  constructor
  · rintro ⟨x,hx,hb⟩
    obtain ⟨i,hi,hp,hnt,hix⟩ := G.branch_restricted hn hl hw hj ho hx hb
    exact ⟨i,hi,hp,ssubset_insert hnt,x,hix,hb⟩
  · rintro ⟨i,_,_,_,x,hx,hb⟩
    exact ⟨x,(insert_subset_iff.mp hx).2,hb⟩

theorem prune (hn : G.Nonneg) (hl : G.Leads T x₀)
    (hw : G.regret x₀ = G.gap y₀ x₀)
    (ho : G.mass (G.extra y₀ x₀) ≤ G.regret x₀ - B) :
    ∀ x, T ⊆ G.features x → B ≤ G.regret x := by
  intro x hx
  by_contra! hb
  have hr := G.required_mass hn hl hw hx hb
  exact (not_le_of_gt hr) ((G.mass_mono hn inter_subset_left).trans ho)

/- The triangle bound written with unions, so no metric structure is needed. -/
omit [Fintype α] [Nonempty α] in
theorem triangle_mass (hn : G.Nonneg) (A C D : Finset ι) :
    G.mass (A \ C) + G.mass C ≤
      G.mass (A \ D) + G.mass D + G.mass (C \ D) := by
  have hs : A ∪ C ⊆ A ∪ D ∪ (C \ D) := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl h)))
    · by_cases hd : i ∈ D
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hd)))
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨h,hd⟩))
  rw [G.mass_union_diff,G.mass_union_diff]
  exact (G.mass_mono hn hs).trans (G.mass_union_le hn _ _)

omit [Fintype α] [Nonempty α] in
theorem midpoint_triangle (hn : G.Nonneg) (c x y : α) :
    G.gap y c + 2 * (G.mid c - G.mid x) ≤ G.gap y x + G.gap c x := by
  have ht := G.triangle_mass hn (G.features y) (G.features c) (G.features x)
  unfold gap extra mid
  linarith only [ht]

/-- The midpoint inequality holds for every center, even before maximizing its midpoint. -/
theorem midpoint_bound (hn : G.Nonneg) (c x : α) :
    G.regret c + 2 * (G.mid c - G.mid x) ≤ 2 * G.regret x := by
  obtain ⟨y,hy⟩ := G.witness c
  linarith only [G.midpoint_triangle hn c x y,hy,G.gap_le y x,G.gap_le c x]

theorem midpoint_factor_two (hn : G.Nonneg) (c : α) (hc : ∀ x, G.mid x ≤ G.mid c) (x : α) :
    G.regret c ≤ 2 * G.regret x := by
  linarith only [G.midpoint_bound hn c x,hc x]

theorem midpoint_exists (hn : G.Nonneg) :
    ∃ c, (∀ x, G.mid x ≤ G.mid c) ∧
      (∀ x, G.regret c + 2 * (G.mid c - G.mid x) ≤ 2 * G.regret x) ∧
      (∀ x, G.regret c ≤ 2 * G.regret x) := by
  obtain ⟨c,_,hc⟩ := univ.exists_max_image G.mid univ_nonempty
  have hm : ∀ x, G.mid x ≤ G.mid c := fun x => hc x (mem_univ x)
  exact ⟨c,hm,G.midpoint_bound hn c,G.midpoint_factor_two hn c hm⟩

/-- A second pruning test, given any upper bound on the node's midpoint. -/
theorem midpoint_prune (hn : G.Nonneg) (c : α) (M : R)
    (hm : ∀ x, T ⊆ G.features x → G.mid x ≤ M)
    (hp : 2 * B ≤ G.regret c + 2 * (G.mid c - M)) :
    ∀ x, T ⊆ G.features x → B ≤ G.regret x := by
  intro x hx
  linarith only [G.midpoint_bound hn c x,hm x hx,hp]

/-- Any opponent and any reward ceiling suffice if they already certify a positive margin. -/
theorem branch_with_ceiling (hn : G.Nonneg) (h₀ : T ⊆ G.features x₀)
    (U : R) (hu : ∀ x, T ⊆ G.features x → G.reward x ≤ U)
    (hj : J ⊆ G.extra y₀ x₀)
    (ho : G.mass (G.extra y₀ x₀ \ J) ≤
      G.reward y₀ - U + G.mass (G.extra y₀ x₀) - B)
    (hx : T ⊆ G.features x) (hb : G.regret x < B) :
    ∃ i ∈ J, 0 < G.weight i ∧ i ∉ T ∧ insert i T ⊆ G.features x := by
  let D := G.extra y₀ x₀
  have hsub : D \ G.features x ⊆ G.extra y₀ x := by
    intro i hi
    obtain ⟨ha,hb'⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,hb'⟩
  have hrest : (D ∩ G.features x) \ J ⊆ D \ J := by
    intro i hi
    obtain ⟨ha,hb'⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨(mem_inter.mp ha).1,hb'⟩
  have hgap := G.gap_le y₀ x
  unfold gap at hgap
  change G.mass (D \ J) ≤ G.reward y₀ - U + G.mass D - B at ho
  have hp : 0 < G.mass ((D ∩ G.features x) ∩ J) := by
    linarith only [G.mass_mono hn hsub,G.mass_mono hn hrest,G.mass_split D (G.features x),
      G.mass_split (D ∩ G.features x) J,hu x hx,ho,hgap,hb]
  obtain ⟨i,hi,hi'⟩ := G.mass_pos_witness hn hp
  obtain ⟨hd,hij⟩ := mem_inter.mp hi
  exact ⟨i,hij,hi',fun h => (mem_sdiff.mp (hj hij)).2 (h₀ h),
    insert_subset_iff.mpr ⟨(mem_inter.mp hd).2,hx⟩⟩

omit [IsStrictOrderedRing R] in
theorem regret_of_opponent (x y : α) (h : ∀ z, G.gap z x ≤ G.gap y x) :
    G.regret x = G.gap y x := by
  apply le_antisymm _ (G.gap_le y x)
  exact Finset.sup'_le _ _ fun z _ => h z

/-- A three-action family. The middle action minimizes regret for small positive eps. -/
def exampleGame (eps : ℚ) : Game (Fin 3) ℕ ℚ where
  reward i := if i = 0 then 2 + eps else if i = 1 then 1 else 0
  features i := if i = 0 then ∅ else if i = 1 then {1} else {1,3}
  weight _ := 2

theorem example_nonneg (eps : ℚ) : (exampleGame eps).Nonneg := by
  intro i
  norm_num [exampleGame]

theorem example_mid_unique (eps : ℚ) (he : 0 < eps) :
    ∀ i, i ≠ (0 : Fin 3) → (exampleGame eps).mid i < (exampleGame eps).mid 0 := by
  intro i hi
  fin_cases i <;> norm_num [exampleGame,mid,mass] at * <;> linarith

theorem example_regrets (eps : ℚ) (he : 0 < eps) (he' : eps < 1/2) :
    (exampleGame eps).regret 0 = 2 - eps ∧
    (exampleGame eps).regret 1 = 1 + eps ∧
    (exampleGame eps).regret 2 = 2 + eps := by
  have hd1 : ({1,3} : Finset ℕ) \ {1} = {3} := by decide
  have hd2 : ({1} : Finset ℕ) \ {1,3} = ∅ := by decide
  have h0 := (exampleGame eps).regret_of_opponent 0 2 (by
    intro z
    fin_cases z <;> norm_num [exampleGame,gap,extra,mass,hd1,hd2] <;> linarith)
  have h1 := (exampleGame eps).regret_of_opponent 1 0 (by
    intro z
    fin_cases z <;> norm_num [exampleGame,gap,extra,mass,hd1,hd2] <;> linarith)
  have h2 := (exampleGame eps).regret_of_opponent 2 0 (by
    intro z
    fin_cases z <;> norm_num [exampleGame,gap,extra,mass,hd1,hd2] <;> linarith)
  rw [h0,h1,h2]
  norm_num [exampleGame,gap,extra,mass,hd1,hd2]
  repeat' first | constructor | linarith

/-- No uniform factor below two holds, even with a unique midpoint maximizer. -/
theorem factor_sharp (q : ℚ) (hq : q < 2) :
    ∃ H : Game (Fin 3) ℕ ℚ, H.Nonneg ∧
      (∀ i, i ≠ (0 : Fin 3) → H.mid i < H.mid 0) ∧
      (∀ i, H.regret 1 ≤ H.regret i) ∧ q * H.regret 1 < H.regret 0 := by
  let eps := min (1/4 : ℚ) ((2-q)/4)
  have he : 0 < eps := lt_min (by norm_num) (by linarith)
  have he' : eps < 1/2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht : eps ≤ (2-q)/4 := min_le_right _ _
  obtain ⟨h0,h1,h2⟩ := example_regrets eps he he'
  refine ⟨exampleGame eps,example_nonneg eps,example_mid_unique eps he,?_,?_⟩
  · intro i
    fin_cases i <;> simp [h0,h1,h2]
    linarith
  · rw [h0,h1]
    linarith only [mul_lt_mul_of_pos_right hq he,ht,he]

end Game

#print axioms Game.mass_mono
#print axioms Game.mass_nonneg
#print axioms Game.mass_pos_witness
#print axioms Game.mass_split
#print axioms Game.mass_union_diff
#print axioms Game.mass_union_le
#print axioms Game.leader_exists
#print axioms Game.gap_le
#print axioms Game.witness
#print axioms Game.regret_nonneg
#print axioms Game.saving_bound
#print axioms Game.required_mass
#print axioms Game.branch_restricted
#print axioms Game.branch_all
#print axioms Game.branch_iff
#print axioms Game.prune
#print axioms Game.triangle_mass
#print axioms Game.midpoint_triangle
#print axioms Game.midpoint_bound
#print axioms Game.midpoint_factor_two
#print axioms Game.midpoint_exists
#print axioms Game.midpoint_prune
#print axioms Game.branch_with_ceiling
#print axioms Game.regret_of_opponent
#print axioms Game.example_nonneg
#print axioms Game.example_mid_unique
#print axioms Game.example_regrets
#print axioms Game.factor_sharp

end RegretBranch
