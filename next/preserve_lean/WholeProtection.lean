import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Whole-paragraph preservation. A paragraph may be any finite set of sentence IDs.
Section 1 needs no disjointness. Section 2 proves exact packing for disjoint units.
-/

noncomputable section
open Finset
open scoped Classical
namespace WholeProtect

variable {I S : Type*}

/-- All sentences belonging to at least one of the chosen paragraphs. -/
def expand (B : I → Finset S) (G : Finset I) : Finset S := G.biUnion B

/-- A family of alternative references contains at least one nonempty group. -/
def Admissible (F : Finset I → Prop) : Prop :=
  (∃ G, F G) ∧ ∀ G, F G → G.Nonempty

def Hit (B : I → Finset S) (X : Finset S) (F : Finset I → Prop) : Prop :=
  ∃ G, F G ∧ expand B G ⊆ X

def Safe (B : I → Finset S) (X Y : Finset S) : Prop :=
  ∀ F, Admissible F → Hit B X F → Hit B Y F

variable {B : I → Finset S} {X Y A : Finset S} {G J L : Finset I}

theorem expand_singleton (B : I → Finset S) (i : I) : expand B {i} = B i := by
  simp [expand]

/-- Quantification over all possibly observed reference families is essential. -/
theorem safe_pointwise : Safe B X Y ↔ ∀ i, B i ⊆ X → B i ⊆ Y := by
  constructor
  · intro h i hi
    let F : Finset I → Prop := fun G => G = {i}
    have hf : Admissible F := by
      refine ⟨⟨{i},rfl⟩, ?_⟩
      intro G hg
      change G = {i} at hg
      rw [hg]
      exact singleton_nonempty _
    have hx : Hit B X F := ⟨{i},rfl,by rw [expand_singleton]; exact hi⟩
    obtain ⟨G,hg,hsub⟩ := h F hf hx
    change G = {i} at hg
    rwa [hg,expand_singleton] at hsub
  · rintro h F _ ⟨G,hg,hx⟩
    exact ⟨G,hg,biUnion_subset.mpr fun i hi => h i (biUnion_subset.mp hx i hi)⟩

variable [Fintype I]

def complete (B : I → Finset S) (X : Finset S) : Finset I :=
  univ.filter fun i => B i ⊆ X

theorem mem_complete {i : I} : i ∈ complete B X ↔ B i ⊆ X := by
  simp [complete]

theorem expand_subset : expand B G ⊆ X ↔ G ⊆ complete B X := by
  constructor
  · exact fun h i hi => mem_complete.mpr (biUnion_subset.mp h i hi)
  · exact fun h => biUnion_subset.mpr fun i hi => mem_complete.mp (h hi)

theorem complete_mono (h : X ⊆ Y) : complete B X ⊆ complete B Y :=
  fun _ hi => mem_complete.mpr ((mem_complete.mp hi).trans h)

theorem safe_iff : Safe B X Y ↔ complete B X ⊆ complete B Y := by
  rw [safe_pointwise]
  exact ⟨fun h i hi => mem_complete.mpr (h i (mem_complete.mp hi)),
         fun h _ hi => mem_complete.mp (h (mem_complete.mpr hi))⟩

theorem lock_subset (B : I → Finset S) (X : Finset S) :
    expand B (complete B X) ⊆ X := expand_subset.mpr Subset.rfl

theorem safe_iff_lock : Safe B X Y ↔ expand B (complete B X) ⊆ Y := by
  rw [safe_iff, expand_subset]

theorem safe_mono_predicate {P : Finset I → Prop}
    (hm : ∀ a b, a ⊆ b → P a → P b) (h : Safe B X Y) :
    P (complete B X) → P (complete B Y) :=
  hm _ _ (safe_iff.mp h)

theorem projection_exact (B : I → Finset S) (X : Finset S) :
    complete B (expand B (complete B X)) = complete B X :=
  Finset.Subset.antisymm (complete_mono (lock_subset B X)) (expand_subset.mp Subset.rfl)

theorem projection_hits (B : I → Finset S) (X : Finset S) (F : Finset I → Prop) :
    Hit B (expand B (complete B X)) F ↔ Hit B X F := by
  simp only [Hit, expand_subset, projection_exact]

/-- The reduction to additive item costs requires disjoint nonempty blocks.
    It need not cover sentences belonging to no admissible paragraph. -/
structure Blocks (B : I → Finset S) : Prop where
  live : ∀ i, (B i).Nonempty
  apart : ∀ i j, i ≠ j → Disjoint (B i) (B j)

theorem complete_expand (h : Blocks B) (G : Finset I) :
    complete B (expand B G) = G := by
  apply Finset.Subset.antisymm _ (expand_subset.mp Subset.rfl)
  intro i hi
  obtain ⟨s,hs⟩ := h.live i
  obtain ⟨j,hj,hjs⟩ := mem_biUnion.mp (mem_complete.mp hi hs)
  by_cases e : i = j
  · exact e.symm ▸ hj
  · exact False.elim (disjoint_left.mp (h.apart i j e) hs hjs)

omit [Fintype I] in
theorem expand_cost (h : Blocks B) (c : S → ℕ) (G : Finset I) :
    ∑ s ∈ expand B G, c s = ∑ i ∈ G, ∑ s ∈ B i, c s :=
  sum_biUnion (fun i _ j _ ne => h.apart i j ne)

omit [Fintype I] in
theorem expand_size (h : Blocks B) (G : Finset I) :
    (expand B G).card = ∑ i ∈ G, (B i).card :=
  card_biUnion (fun i _ j _ ne => h.apart i j ne)


/-- Any two nonnegative additive integer fees. The first may count sentences. -/
structure Budget (α : Type*) where
  pool : Finset α
  size : α → ℕ
  price : α → ℕ
  k : ℕ
  w : ℕ

def Fits {α : Type*} (p : Budget α) (y : Finset α) : Prop :=
  y ⊆ p.pool ∧ (∑ i ∈ y, p.size i) ≤ p.k ∧ (∑ i ∈ y, p.price i) ≤ p.w

def asItems (p : Budget S) (B : I → Finset S) : Budget I where
  pool := complete B p.pool
  size := fun i => ∑ s ∈ B i, p.size s
  price := fun i => ∑ s ∈ B i, p.price s
  k := p.k
  w := p.w

def remainder {α : Type*} (p : Budget α) (z : Finset α) : Budget α where
  pool := p.pool \ z
  size := p.size
  price := p.price
  k := p.k - ∑ i ∈ z, p.size i
  w := p.w - ∑ i ∈ z, p.price i

def task (p : Budget S) (B : I → Finset S) (X : Finset S) : Budget I :=
  remainder (asItems p B) (complete B X)

def repair (B : I → Finset S) (X : Finset S) (G : Finset I) : Finset S :=
  expand B (complete B X ∪ G)

def score {α : Type*} (v : α → ℕ) (g : Finset α) : ℕ :=
  ∑ i ∈ g, v i

def Best {α : Type*} (p : Budget α) (v : α → ℕ) (g : Finset α) : Prop :=
  Fits p g ∧ ∀ u, Fits p u → score v u ≤ score v g

def ProtectedBest (p : Budget S) (B : I → Finset S) (v : I → ℕ)
    (X Y : Finset S) : Prop :=
  Fits p Y ∧ Safe B X Y ∧ ∀ Z, Fits p Z → Safe B X Z →
    score v (complete B Z) ≤ score v (complete B Y)

variable {p : Budget S} {v : I → ℕ}

theorem fits_expand (h : Blocks B) (p : Budget S) (G : Finset I) :
    Fits p (expand B G) ↔ Fits (asItems p B) G := by
  unfold Fits
  rw [expand_subset, expand_cost h, expand_cost h]
  rfl

theorem fits_project (h : Blocks B) (hx : Fits p X) :
    Fits (asItems p B) (complete B X) := by
  apply (fits_expand h p _).mp
  have sub := lock_subset B X
  exact ⟨sub.trans hx.1,(sum_le_sum_of_subset sub).trans hx.2.1,
    (sum_le_sum_of_subset sub).trans hx.2.2⟩

theorem best_exists {α : Type*} (a : Budget α) (f : α → ℕ) :
    ∃ g, Best a f g := by
  let choices := a.pool.powerset.filter (Fits a)
  have base : Fits a ∅ := by simp [Fits]
  have nonempty : choices.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),base⟩⟩
  obtain ⟨g,hg,hmax⟩ := choices.exists_max_image (score f) nonempty
  exact ⟨g,(mem_filter.mp hg).2,fun u hu => hmax u
    (mem_filter.mpr ⟨mem_powerset.mpr hu.1,hu⟩)⟩

theorem fits_remainder {α : Type*} {a : Budget α} {z q : Finset α}
    (hz : Fits a z) :
    Fits (remainder a z) q ↔ Disjoint z q ∧ Fits a (z ∪ q) := by
  obtain ⟨sub,sz,wz⟩ := hz
  change q ⊆ a.pool \ z ∧ (∑ i ∈ q, a.size i) ≤ a.k - ∑ i ∈ z, a.size i ∧
    (∑ i ∈ q, a.price i) ≤ a.w - ∑ i ∈ z, a.price i ↔ _
  constructor
  · rintro ⟨hq,h1,h2⟩
    have dis : Disjoint z q :=
      disjoint_left.mpr fun _ i j => (mem_sdiff.mp (hq j)).2 i
    refine ⟨dis,union_subset sub (hq.trans sdiff_subset),?_,?_⟩
    · rw [sum_union dis]
      omega
    · rw [sum_union dis]
      omega
  · rintro ⟨dis,hu,h1,h2⟩
    rw [sum_union dis] at h1 h2
    refine ⟨?_,by omega,by omega⟩
    intro i hi
    exact mem_sdiff.mpr ⟨hu (mem_union_right _ hi),fun hz => disjoint_left.mp dis hz hi⟩

theorem repair_safe (B : I → Finset S) (X : Finset S) (G : Finset I) :
    Safe B X (repair B X G) :=
  safe_iff.mpr (subset_union_left.trans (expand_subset.mp Subset.rfl))

theorem feasible_repair (h : Blocks B) (hx : Fits p X) :
    Fits (task p B X) G ↔ Disjoint (complete B X) G ∧ Fits p (repair B X G) := by
  unfold task repair
  rw [fits_remainder (fits_project h hx), fits_expand h]

theorem protected_projection (h : Blocks B) (hx : Fits p X) (hy : Fits p Y)
    (safe : Safe B X Y) : Fits (task p B X) (complete B Y \ complete B X) := by
  apply (fits_remainder (fits_project h hx)).mpr
  rw [union_sdiff_of_subset (safe_iff.mp safe)]
  exact ⟨disjoint_sdiff,fits_project h hy⟩

theorem repair_score (h : Blocks B) (hx : Fits p X) (hg : Fits (task p B X) G)
    (v : I → ℕ) :
    score v (complete B (repair B X G)) =
      score v (complete B X) + score v G := by
  unfold repair score
  rw [complete_expand h, sum_union ((feasible_repair h hx).mp hg).1]

theorem protected_score (safe : Safe B X Y) (v : I → ℕ) :
    score v (complete B Y) =
      score v (complete B X) + score v (complete B Y \ complete B X) := by
  unfold score
  rw [Nat.add_comm,sum_sdiff (safe_iff.mp safe)]

theorem optimal_iff (h : Blocks B) (hx : Fits p X) :
    Best (task p B X) v G ↔
      Disjoint (complete B X) G ∧ ProtectedBest p B v X (repair B X G) := by
  constructor
  · rintro ⟨hg,hopt⟩
    obtain ⟨dg,fit⟩ := (feasible_repair h hx).mp hg
    refine ⟨dg,fit,repair_safe B X G,?_⟩
    intro Z hz hs
    rw [protected_score hs,repair_score h hx hg]
    exact Nat.add_le_add_left (hopt _ (protected_projection h hx hz hs)) _
  · rintro ⟨dg,fit,_,hopt⟩
    have hg := (feasible_repair h hx).mpr ⟨dg,fit⟩
    refine ⟨hg,?_⟩
    intro U hu
    have cmp := hopt _ ((feasible_repair h hx).mp hu).2 (repair_safe B X U)
    rw [repair_score h hx hu,repair_score h hx hg] at cmp
    exact Nat.le_of_add_le_add_left cmp

theorem protected_optimum_exists (h : Blocks B) (hx : Fits p X) (v : I → ℕ) :
    ∃ G, Best (task p B X) v G ∧ ProtectedBest p B v X (repair B X G) := by
  obtain ⟨G,hg⟩ := best_exists (task p B X) v
  exact ⟨G,hg,((optimal_iff h hx).mp hg).2⟩


/-- The strict mode charges exactly one unit for each sentence. -/
def actual (A X : Finset S) (c : S → ℕ) : Budget S where
  pool := A
  size := fun _ => 1
  price := c
  k := X.card
  w := ∑ i ∈ X, c i

theorem actual_fits (A X Y : Finset S) (c : S → ℕ) :
    Fits (actual A X c) Y ↔
      Y ⊆ A ∧ Y.card ≤ X.card ∧ (∑ i ∈ Y, c i) ≤ ∑ i ∈ X, c i := by
  simp [Fits,actual]

theorem strict_repair (h : Blocks B) (ha : X ⊆ A) (c : S → ℕ) (v : I → ℕ) :
    ∃ G, let Y := repair B X G
         ProtectedBest (actual A X c) B v X Y ∧ complete B X ⊆ complete B Y ∧
           Y ⊆ A ∧ Y.card ≤ X.card ∧ (∑ i ∈ Y, c i) ≤ ∑ i ∈ X, c i := by
  have hx := (actual_fits A X X c).mpr ⟨ha,le_rfl,le_rfl⟩
  obtain ⟨G,_,hopt⟩ := protected_optimum_exists h hx v
  exact ⟨G,hopt,safe_iff.mp hopt.2.1,(actual_fits A X _ c).mp hopt.1⟩

theorem fits_subset {α : Type*} {a : Budget α} {q z : Finset α}
    (h : Fits a z) (sub : q ⊆ z) : Fits a q :=
  ⟨sub.trans h.1, (sum_le_sum_of_subset sub).trans h.2.1,
     (sum_le_sum_of_subset sub).trans h.2.2⟩

/-- Existence of even one protected improvement is a single-item check. -/
theorem growth_iff (h : Blocks B) (hx : Fits p X) :
    (∃ Y, Fits p Y ∧ Safe B X Y ∧ ∃ i, i ∈ complete B Y ∧ i ∉ complete B X) ↔
      ∃ i, Fits (task p B X) {i} := by
  constructor
  · rintro ⟨Y,hy,hs,i,h1,h2⟩
    exact ⟨i,fits_subset (protected_projection h hx hy hs)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨h1,h2⟩))⟩
  · rintro ⟨i,hi⟩
    obtain ⟨dis,fit⟩ := (feasible_repair h hx).mp hi
    refine ⟨_,fit,repair_safe B X {i},i,?_,?_⟩
    · unfold repair
      rw [complete_expand h]
      exact mem_union_right _ (mem_singleton_self _)
    · exact fun old => disjoint_left.mp dis old (mem_singleton_self _)

/-- An individual candidate must itself be complete, new and affordable. -/
theorem single_residual_iff (p : Budget S) (B : I → Finset S) (X : Finset S) (i : I) :
    Fits (task p B X) {i} ↔ B i ⊆ p.pool ∧ ¬ B i ⊆ X ∧
      (∑ s ∈ B i, p.size s) ≤ p.k - ∑ j ∈ complete B X, ∑ s ∈ B j, p.size s ∧
      (∑ s ∈ B i, p.price s) ≤ p.w - ∑ j ∈ complete B X, ∑ s ∈ B j, p.price s := by
  simp [Fits,task,remainder,asItems,mem_complete,and_assoc]

/- The generic two-resource Bellman identities. -/
section Bellman
variable {α : Type*} {a : Budget α} {f : α → ℕ} {r : Finset α} {i : α}

def optimum (a : Budget α) (f : α → ℕ) : ℕ :=
  score f (Classical.choose (best_exists a f))

theorem optimum_attained (a : Budget α) (f : α → ℕ) :
    ∃ z, Fits a z ∧ score f z = optimum a f :=
  ⟨_,(Classical.choose_spec (best_exists a f)).1,rfl⟩

theorem score_le (fit : Fits a r) (f : α → ℕ) :
    score f r ≤ optimum a f :=
  (Classical.choose_spec (best_exists a f)).2 _ fit

def skip (a : Budget α) (i : α) : Budget α where
  pool := a.pool \ {i}
  size := a.size
  price := a.price
  k := a.k
  w := a.w

theorem fits_skip : Fits (skip a i) r ↔ Fits a r ∧ i ∉ r := by
  constructor
  · rintro ⟨sub,h1,h2⟩
    refine ⟨⟨sub.trans sdiff_subset,h1,h2⟩,?_⟩
    exact fun hi => (mem_sdiff.mp (sub hi)).2 (mem_singleton_self _)
  · rintro ⟨⟨sub,h1,h2⟩,hi⟩
    refine ⟨?_,h1,h2⟩
    intro j hj
    apply mem_sdiff.mpr
    exact ⟨sub hj,fun hji => hi (mem_singleton.mp hji ▸ hj)⟩

theorem skip_le (a : Budget α) (f : α → ℕ) (i : α) :
    optimum (skip a i) f ≤ optimum a f := by
  obtain ⟨g,hg,eq⟩ := optimum_attained (skip a i) f
  rw [← eq]
  exact score_le (fits_skip.mp hg).1 f

theorem empty_optimum (h : a.pool = ∅) (f : α → ℕ) : optimum a f = 0 := by
  obtain ⟨g,hg,eq⟩ := optimum_attained a f
  have empty : g = ∅ := subset_empty.mp (h ▸ hg.1)
  rw [← eq,empty]
  exact sum_empty

theorem bellman_skip (a : Budget α) (f : α → ℕ) (h : ¬ Fits a {i}) :
    optimum a f = optimum (skip a i) f := by
  apply Nat.le_antisymm _ (skip_le a f i)
  obtain ⟨z,hz,eq⟩ := optimum_attained a f
  have hi : i ∉ z := fun hi => h (fits_subset hz (singleton_subset_iff.mpr hi))
  rw [← eq]
  exact score_le (fits_skip.mpr ⟨hz,hi⟩) f

theorem bellman_take (a : Budget α) (f : α → ℕ) (h : Fits a {i}) :
    optimum a f = max (optimum (skip a i) f) (f i + optimum (remainder a {i}) f) := by
  apply Nat.le_antisymm
  · obtain ⟨z,hz,eq⟩ := optimum_attained a f
    rw [← eq]
    by_cases hi : i ∈ z
    · have sub : ({i} : Finset α) ⊆ z := singleton_subset_iff.mpr hi
      have fit : Fits (remainder a {i}) (z \ {i}) := by
        apply (fits_remainder h).mpr
        rw [union_sdiff_of_subset sub]
        exact ⟨disjoint_sdiff,hz⟩
      have eq' : score f z = f i + score f (z \ {i}) := by
        unfold score
        have e := sum_sdiff (f:=f) sub
        rw [sum_singleton] at e
        omega
      rw [eq']
      exact le_max_of_le_right (Nat.add_le_add_left (score_le fit f) _)
    · exact le_max_of_le_left (score_le (fits_skip.mpr ⟨hz,hi⟩) f)
  · apply max_le (skip_le a f i)
    obtain ⟨z,hz,eq⟩ := optimum_attained (remainder a {i}) f
    obtain ⟨d,good⟩ := (fits_remainder h).mp hz
    have bound := score_le good f
    rw [← eq]
    unfold score at bound ⊢
    rwa [sum_union d,sum_singleton] at bound

end Bellman

theorem optimum_value (h : Blocks B) (hx : Fits p X)
    (hopt : ProtectedBest p B v X Y) :
    score v (complete B Y) = score v (complete B X) + optimum (task p B X) v := by
  obtain ⟨hy,hs,best⟩ := hopt
  obtain ⟨G,hg,eq⟩ := optimum_attained (task p B X) v
  apply Nat.le_antisymm
  · rw [protected_score hs]
    exact Nat.add_le_add_left (score_le (protected_projection h hx hy hs) v) _
  · have cmp := best _ ((feasible_repair h hx).mp hg).2 (repair_safe B X G)
    rwa [repair_score h hx hg,eq] at cmp


/- A reference selector following the Bellman recursion. It specifies the
   optimal set, not the storage representation of a sparse mutable DP. -/
section Selector

variable {α : Type*} {a : Budget α} {f : α → ℕ} {r : Finset α}

def choose (v : α → ℕ) : List α → Budget α → Finset α
  | [], _ => ∅
  | i :: rest, a =>
    let x := choose v rest (skip a i)
    if Fits a {i} then
      let y := {i} ∪ choose v rest (remainder a {i})
      if score v x < score v y then y else x
    else x

theorem best_iff_score :
    Best a f r ↔ Fits a r ∧ score f r = optimum a f := by
  constructor
  · intro h
    obtain ⟨u,hu,eq⟩ := optimum_attained a f
    exact ⟨h.1,Nat.le_antisymm (score_le h.1 _) (eq ▸ h.2 _ hu)⟩
  · rintro ⟨hr,eq⟩
    exact ⟨hr,fun _ hu => eq.symm ▸ score_le hu _⟩

theorem choose_best (f : α → ℕ) (order : List α) (a : Budget α)
    (seen : ∀ i ∈ a.pool, i ∈ order) :
    Best a f (choose f order a) := by
  induction order generalizing a with
  | nil =>
    have hempty : a.pool = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact List.not_mem_nil (seen i hi)
    rw [choose,best_iff_score,empty_optimum hempty]
    simp [Fits,score]
  | cons i rest ih =>
    have cover : ∀ j ∈ a.pool \ {i}, j ∈ rest := by
      intro j hj
      obtain ⟨hj1,hj2⟩ := mem_sdiff.mp hj
      rcases List.mem_cons.mp (seen j hj1) with e | m
      · exact False.elim (hj2 (mem_singleton.mpr e))
      · exact m
    have left := best_iff_score.mp (ih (skip a i) cover)
    have lfit := (fits_skip.mp left.1).1
    rw [choose,best_iff_score]
    by_cases hi : Fits a {i}
    · have right := best_iff_score.mp (ih (remainder a {i}) cover)
      obtain ⟨d,fit⟩ := (fits_remainder hi).mp right.1
      have val : score f ({i} ∪ choose f rest (remainder a {i})) =
          f i + optimum (remainder a {i}) f := by
        rw [← right.2]
        unfold score
        rw [sum_union d,sum_singleton]
      simp only [ite_eq_left hi, bellman_take a f hi]
      split
      · next hlt =>
        rw [left.2,val] at hlt
        exact ⟨fit,by rw [val,max_eq_right hlt.le]⟩
      · next hle =>
        rw [left.2,val] at hle
        exact ⟨lfit,by rw [left.2,max_eq_left (le_of_not_gt hle)]⟩
    · simp only [ite_eq_right hi,bellman_skip a f hi]
      exact ⟨lfit,left.2⟩

end Selector

theorem chosen_repair_optimal (h : Blocks B) (hx : Fits p X) (v : I → ℕ)
    (order : List I) (seen : ∀ i ∈ (task p B X).pool, i ∈ order) :
    ProtectedBest p B v X (repair B X (choose v order (task p B X))) :=
  ((optimal_iff h hx).mp (choose_best v order _ seen)).2

theorem chosen_strict (h : Blocks B) (ha : X ⊆ A) (c : S → ℕ)
    (v : I → ℕ) (order : List I)
    (seen : ∀ i ∈ (task (actual A X c) B X).pool, i ∈ order) :
    let y := repair B X (choose v order (task (actual A X c) B X))
    Safe B X y ∧ y ⊆ A ∧ y.card ≤ X.card ∧
    (∑ i ∈ y, c i) ≤ ∑ i ∈ X, c i := by
  have hx := (actual_fits A X X c).mpr ⟨ha,le_rfl,le_rfl⟩
  have best := chosen_repair_optimal h hx v order seen
  exact ⟨best.2.1,(actual_fits A X _ c).mp best.1⟩

#print axioms expand_singleton
#print axioms safe_pointwise
#print axioms mem_complete
#print axioms expand_subset
#print axioms complete_mono
#print axioms safe_iff
#print axioms lock_subset
#print axioms safe_iff_lock
#print axioms safe_mono_predicate
#print axioms projection_exact
#print axioms projection_hits
#print axioms complete_expand
#print axioms expand_cost
#print axioms expand_size
#print axioms fits_expand
#print axioms fits_project
#print axioms best_exists
#print axioms fits_remainder
#print axioms repair_safe
#print axioms feasible_repair
#print axioms protected_projection
#print axioms repair_score
#print axioms protected_score
#print axioms optimal_iff
#print axioms protected_optimum_exists
#print axioms actual_fits
#print axioms strict_repair
#print axioms fits_subset
#print axioms growth_iff
#print axioms single_residual_iff
#print axioms optimum_attained
#print axioms score_le
#print axioms fits_skip
#print axioms skip_le
#print axioms empty_optimum
#print axioms bellman_skip
#print axioms bellman_take
#print axioms optimum_value
#print axioms best_iff_score
#print axioms choose_best
#print axioms chosen_repair_optimal
#print axioms chosen_strict
end WholeProtect
end
