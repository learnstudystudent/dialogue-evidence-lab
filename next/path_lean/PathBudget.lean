import VisibleRoof
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card

/-! Semantics with known full union, and exact counts for bounded profiles. -/

namespace PathBudget

open Finset VisibleRoof

section Coverage

variable {α : Type*} {A F G : Family α} {U : Finset α}

/-- A nonempty family of nonempty groups with union precisely U. -/
structure Full (U : Finset α) (F : Family α) : Prop where
  existsGroup : ∃ g, F g
  inside : ∀ g, F g → g ⊆ U
  nonempty : ∀ g, F g → g.Nonempty
  cover : ∀ i ∈ U, ∃ g, F g ∧ i ∈ g

def augment (U : Finset α) (F : Family α) : Family α :=
  fun g => F g ∨ g = U

theorem augment_full (hu : U.Nonempty) (hi : ∀ g, F g → g ⊆ U)
    (hn : ∀ g, F g → g.Nonempty) : Full U (augment U F) := by
  refine ⟨⟨U,Or.inr rfl⟩,?_,?_,fun _ h => ⟨U,Or.inr rfl,h⟩⟩
  · rintro g (hg|rfl)
    · exact hi g hg
    · exact Subset.rfl
  · rintro g (hg|rfl)
    · exact hn g hg
    · exact hu

theorem augment_same (hd : Down A) (h : Hit F U ∨ ¬ A U) :
    Same A F (augment U F) := by
  intro x ha
  constructor
  · rintro ⟨g,hg,hgx⟩
    exact ⟨g,Or.inl hg,hgx⟩
  · rintro ⟨g,(hg|rfl),hgx⟩
    · exact ⟨g,hg,hgx⟩
    · obtain ⟨y,hy,hyu⟩ := h.resolve_right (not_not.mpr (hd hgx ha))
      exact ⟨y,hy,hyu.trans hgx⟩

theorem full_iff_visible (hd : Down A) (hu : U.Nonempty) (hi : ∀ g, F g → g ⊆ U)
    (hn : ∀ g, F g → g.Nonempty) :
    (∃ G, Full U G ∧ Same A F G) ↔ (∃ g, Visible A F g) ∨ ¬ A U := by
  constructor
  · rintro ⟨G,hg,he⟩
    by_cases ha : A U
    · obtain ⟨y,hy⟩ := hg.existsGroup
      have hh := (he U ha).mpr ⟨y,hy,hg.inside y hy⟩
      obtain ⟨g,hv,_⟩ := (hit_visible hd ha).mp hh
      exact Or.inl ⟨g,hv⟩
    · exact Or.inr ha
  · intro h
    refine ⟨augment U F,augment_full hu hi hn,augment_same hd ?_⟩
    rcases h with ⟨g,hg⟩ | ha
    · exact Or.inl ⟨g,hg.2.1,hi g hg.2.1⟩
    · exact Or.inr ha

end Coverage

section Realization

variable {n : ℕ} {A F : Family ℕ} {e : ℕ → ℕ}

def doc (n : ℕ) : Finset ℕ := Icc 1 n

def flat (n : ℕ) : ℕ → ℕ := roof n ∅

def Realized (n : ℕ) (A : Family ℕ) (e : ℕ → ℕ) : Prop :=
  ∃ G, Full (doc n) G ∧ Shaped n A G ∧ encode n A G = e

theorem doc_nonempty (hn : 1 ≤ n) : (doc n).Nonempty :=
  ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩

theorem no_jumps_iff (hp : Profile n e) :
    jumps n e = ∅ ↔ e = flat n := by
  constructor
  · intro h
    exact (roof_jumps hp).symm.trans (congrArg (roof n) h)
  · rintro rfl
    exact Finset.Subset.antisymm (jumps_subset_roof n ∅) (Finset.empty_subset _)

theorem decode_inside (hp : Profile n e) (g : Finset ℕ) (hg : decode n e g) :
    g ⊆ doc n := by
  obtain ⟨x,hx,rfl⟩ := hg
  obtain ⟨hl,_,hr⟩ := (jumps_antichain hp).legal x hx
  intro i hi
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  exact mem_Icc.mpr ⟨hl.trans h1,h2.trans hr⟩

theorem decode_nonempty (hp : Profile n e) (g : Finset ℕ) (hg : decode n e g) :
    g.Nonempty := by
  obtain ⟨x,hx,rfl⟩ := hg
  exact ⟨x.1,mem_Icc.mpr ⟨le_rfl,((jumps_antichain hp).legal x hx).2.1⟩⟩

theorem realized_iff_same (hd : Down A) (hp : Profile n e) (hb : Bounded n A e) :
    Realized n A e ↔ ∃ G, Full (doc n) G ∧ Same A (decode n e) G := by
  have hs := decode_shaped A hp
  have he := encode_decode hd hp hb
  constructor
  · rintro ⟨G,hg,hsg,heg⟩
    exact ⟨G,hg,(same_iff_encode hd hs hsg).mpr (he.trans heg.symm)⟩
  · rintro ⟨G,hg,hg'⟩
    have hv := (same_iff_visible hd).mp hg'
    have hsg : Shaped n A G := fun g hy => hs g (hv.symm ▸ hy)
    exact ⟨G,hg,hsg,((same_iff_encode hd hs hsg).mp hg').symm.trans he⟩

theorem visible_decode_iff (hd : Down A) (hp : Profile n e) (hb : Bounded n A e) :
    (∃ g, Visible A (decode n e) g) ↔ e ≠ flat n := by
  have hv := decode_encode (decode_shaped A hp)
  rw [encode_decode hd hp hb] at hv
  rw [← hv,Ne,← not_congr (no_jumps_iff hp)]
  constructor
  · rintro ⟨g,x,hx,_⟩ he
    rw [he] at hx
    exact notMem_empty _ hx
  · intro h
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr h
    exact ⟨Icc x.1 x.2,x,hx,rfl⟩

theorem realized_iff (hn : 1 ≤ n) (hd : Down A) (hp : Profile n e) (hb : Bounded n A e) :
    Realized n A e ↔ e ≠ flat n ∨ ¬ A (doc n) := by
  rw [realized_iff_same hd hp hb, full_iff_visible hd (doc_nonempty hn)
    (decode_inside hp) (decode_nonempty hp),visible_decode_iff hd hp hb]

theorem flat_profile (n : ℕ) (hd : Down A) :
    Profile n (flat n) ∧ Bounded n A (flat n) := by
  have h : Antichain n ∅ := by
    constructor <;> simp
  exact ⟨roof_profile h,(allowed_iff_bounded hd h).mp (by simp [Allowed])⟩

theorem flat_realized_iff (hn : 1 ≤ n) (hd : Down A) :
    Realized n A (flat n) ↔ ¬ A (doc n) := by
  obtain ⟨hp,hb⟩ := flat_profile n hd
  rw [realized_iff hn hd hp hb]
  simp

end Realization

section Counting

/-- c indexes actual positions. i positions have been completed, with last value p. -/
def choices (c : ℕ → ℕ) (i p : ℕ) : Finset ℕ :=
  Icc (max i p) (c (i+1))

/-- Executable suffix count, given the next m positions after i. -/
def ways (c : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | m+1, i, p => ∑ d ∈ choices c i p, ways c m (i+1) d

def prepend (p : ℕ) (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => p
  | i+1 => e i

def shift (e : ℕ → ℕ) (i : ℕ) : ℕ := e (i+1)

/-- A suffix remembers its predecessor at index 0 and is constant after index m. -/
def Good (c : ℕ → ℕ) (m i p : ℕ) (e : ℕ → ℕ) : Prop :=
  e 0 = p ∧ (∀ j, j < m → e (j+1) ∈ choices c (i+j) (e j)) ∧
    ∀ j, m ≤ j → e j = e m

open scoped Classical

/-- Finite enumeration used in the proof. Computing ways does not enumerate paths. -/
noncomputable def paths (c : ℕ → ℕ) : ℕ → ℕ → ℕ → Finset (ℕ → ℕ)
  | 0, _, p => {fun _ => p}
  | m+1, i, p => (choices c i p).biUnion fun d =>
      (paths c m (i+1) d).image (prepend p)

variable {c e : ℕ → ℕ} {m i p : ℕ}

theorem prepend_injective (p : ℕ) : Function.Injective (prepend p) := by
  intro e f h
  exact funext fun j => congrFun h (j+1)

theorem path_head (he : e ∈ paths c m i p) : e 0 = p := by
  cases m with
  | zero =>
    rw [paths,mem_singleton] at he
    exact congrFun he 0
  | succ m =>
    rw [paths,mem_biUnion] at he
    obtain ⟨_,_,ht⟩ := he
    obtain ⟨_,_,rfl⟩ := mem_image.mp ht
    rfl

theorem path_step :
    e ∈ paths c (m+1) i p ↔ e 0 = p ∧ e 1 ∈ choices c i p ∧
      shift e ∈ paths c m (i+1) (e 1) := by
  rw [paths,mem_biUnion]
  constructor
  · rintro ⟨d,hd,ht⟩
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
    change p = p ∧ f 0 ∈ choices c i p ∧ f ∈ paths c m (i+1) (f 0)
    rw [path_head hf]
    exact ⟨rfl,hd,hf⟩
  · rintro ⟨h0,hd,ht⟩
    refine ⟨e 1,hd,mem_image.mpr ⟨shift e,ht,?_⟩⟩
    funext j
    cases j with
    | zero => exact h0.symm
    | succ j => rfl

theorem good_step :
    Good c (m+1) i p e ↔ e 0 = p ∧ e 1 ∈ choices c i p ∧
      Good c m (i+1) (e 1) (shift e) := by
  constructor
  · rintro ⟨h0,hs,ht⟩
    refine ⟨h0,?_,rfl,?_,?_⟩
    · simpa only [Nat.add_zero,h0] using hs 0 (Nat.succ_pos _)
    · intro j hj
      have he : i+1+j = i+(j+1) := by omega
      rw [he]
      exact hs (j+1) (by omega)
    · intro j hj
      exact ht (j+1) (by omega)
  · rintro ⟨h0,h1,_,hs,ht⟩
    refine ⟨h0,?_,?_⟩
    · rintro (_ | j) hj
      · simpa only [Nat.add_zero,h0] using h1
      · have he : i+(j+1) = i+1+j := by omega
        rw [he]
        exact hs j (by omega)
    · rintro (_ | j) hj
      · omega
      · exact ht j (by omega)

theorem mem_paths : e ∈ paths c m i p ↔ Good c m i p e := by
  induction m generalizing e i p with
  | zero =>
    rw [paths,mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl,fun _ h => False.elim (Nat.not_lt_zero _ h),fun _ _ => rfl⟩
    · rintro ⟨h0,_,ht⟩
      exact funext fun j => (ht j (Nat.zero_le _)).trans h0
  | succ m ih => rw [path_step,good_step,ih]

/-- Distinct next heights determine disjoint subtrees. -/
theorem children_disjoint (c : ℕ → ℕ) (m i p : ℕ) :
    (↑(choices c i p) : Set ℕ).PairwiseDisjoint
      (fun d => (paths c m (i+1) d).image (prepend p)) := by
  intro a _ b _ hne
  apply Finset.disjoint_left.mpr
  intro e ha hb
  obtain ⟨ea,ha,hea⟩ := mem_image.mp ha
  obtain ⟨eb,hb,heb⟩ := mem_image.mp hb
  have he := prepend_injective p (hea.trans heb.symm)
  exact hne ((path_head ha).symm.trans ((congrFun he 0).trans (path_head hb)))

theorem paths_card (c : ℕ → ℕ) (m i p : ℕ) :
    (paths c m i p).card = ways c m i p := by
  induction m generalizing i p with
  | zero => simp [paths,ways]
  | succ m ih =>
    rw [paths,ways,Finset.card_biUnion (children_disjoint c m i p)]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.card_image_of_injective _ (prepend_injective p),ih]

end Counting

section Codebooks

variable {A : Family ℕ} {n : ℕ} {e : ℕ → ℕ}

/-- The clipped upper bound. For positions 1 through n, cap already respects n. -/
noncomputable def limit (n : ℕ) (A : Family ℕ) (i : ℕ) : ℕ :=
  min n (cap n A i)

theorem good_iff_profile :
    Good (limit n A) n 0 0 e ↔ Profile n e ∧ Bounded n A e := by
  constructor
  · rintro ⟨h0,hs,ht⟩
    have stepAt (k : ℕ) (h1 : 1 ≤ k) (hk : k ≤ n) :
        k-1 ≤ e k ∧ e (k-1) ≤ e k ∧ e k ≤ n ∧ e k ≤ cap n A k := by
      cases k with
      | zero => omega
      | succ k =>
        simpa [choices,limit,mem_Icc,max_le_iff,le_min_iff,and_assoc] using hs k (by omega)
    have hc (i : ℕ) : e i = e (min i n) := by
      by_cases hi : i ≤ n
      · rw [min_eq_left hi]
      · rw [min_eq_right (by omega)]
        exact ht i (by omega)
    refine ⟨⟨h0,?_,?_,?_,hc⟩,fun i h1 hi => (stepAt i h1 hi).2.2.2⟩
    · apply monotone_nat_of_le_succ
      intro j
      by_cases hj : j < n
      · exact (stepAt (j+1) (by omega) (by omega)).2.1
      · exact ((ht j (by omega)).trans (ht (j+1) (by omega)).symm).le
    · intro i
      rw [hc i]
      by_cases h1 : 1 ≤ min i n
      · exact (stepAt (min i n) h1 (min_le_right _ _)).1
      · omega
    · intro i
      rw [hc i]
      by_cases h1 : 1 ≤ min i n
      · exact (stepAt (min i n) h1 (min_le_right _ _)).2.2.1
      · rw [show min i n = 0 by omega,h0]
        exact Nat.zero_le _
  · rintro ⟨hp,hb⟩
    refine ⟨hp.zero,?_,?_⟩
    · intro j hj
      have hf := hp.floor (j+1)
      have hc := hb (j+1) (by omega) (by omega)
      rw [Nat.zero_add]
      exact mem_Icc.mpr ⟨max_le (by omega) (hp.mono (Nat.le_succ j)),
        le_min (hp.top _) hc⟩
    · intro j hj
      exact (hp.clamp j).trans (congrArg e (min_eq_right hj))

def profiles (n : ℕ) (A : Family ℕ) : Set (ℕ → ℕ) :=
  {e | Profile n e ∧ Bounded n A e}

noncomputable def book (n : ℕ) (A : Family ℕ) : Finset (ℕ → ℕ) :=
  paths (limit n A) n 0 0

theorem mem_book : e ∈ book n A ↔ Profile n e ∧ Bounded n A e :=
  mem_paths.trans good_iff_profile

theorem book_card (n : ℕ) (A : Family ℕ) :
    (book n A).card = ways (limit n A) n 0 0 :=
  paths_card _ _ _ _

@[instance_reducible] noncomputable def profileFintype (n : ℕ) (A : Family ℕ) : Fintype (profiles n A) :=
  Fintype.ofFinset (book n A) fun _ => mem_book

theorem profile_card (n : ℕ) (A : Family ℕ) :
    @Fintype.card (profiles n A) (profileFintype n A) = ways (limit n A) n 0 0 := by
  exact (Fintype.card_ofFinset (p := profiles n A) (book n A)
    (fun _ => mem_book)).trans (book_card n A)

open scoped Classical

noncomputable def fullBook (n : ℕ) (A : Family ℕ) : Finset (ℕ → ℕ) :=
  if A (doc n) then (book n A).erase (flat n) else book n A

theorem realized_legal (hd : Down A) (he : Realized n A e) :
    Profile n e ∧ Bounded n A e := by
  obtain ⟨G,_,_,rfl⟩ := he
  exact encode_profile n G hd

theorem mem_fullBook (hn : 1 ≤ n) (hd : Down A) :
    e ∈ fullBook n A ↔ Realized n A e := by
  have hmem : e ∈ fullBook n A ↔
      (e ∈ book n A ∧ (e ≠ flat n ∨ ¬ A (doc n))) := by
    unfold fullBook
    by_cases ha : A (doc n)
    · simp [ha,and_comm]
    · simp [ha]
  rw [hmem,mem_book]
  constructor
  · rintro ⟨⟨hp,hb⟩,he⟩
    exact (realized_iff hn hd hp hb).mpr he
  · intro he
    obtain ⟨hp,hb⟩ := realized_legal hd he
    exact ⟨⟨hp,hb⟩,(realized_iff hn hd hp hb).mp he⟩

theorem fullBook_card (n : ℕ) (hd : Down A) :
    (fullBook n A).card = ways (limit n A) n 0 0 - (if A (doc n) then 1 else 0) := by
  unfold fullBook
  by_cases ha : A (doc n)
  · rw [ite_eq_left ha,ite_eq_left ha,Finset.card_erase_of_mem (mem_book.mpr (flat_profile n hd)),
      book_card]
  · rw [ite_eq_right ha,ite_eq_right ha,Nat.sub_zero,book_card]

def realizedSet (n : ℕ) (A : Family ℕ) : Set (ℕ → ℕ) := {e | Realized n A e}

@[instance_reducible] noncomputable def realizedFintype (hn : 1 ≤ n) (hd : Down A) : Fintype (realizedSet n A) :=
  Fintype.ofFinset (fullBook n A) fun _ => mem_fullBook hn hd

theorem realized_card (hn : 1 ≤ n) (hd : Down A) :
    @Fintype.card (realizedSet n A) (realizedFintype hn hd) =
      ways (limit n A) n 0 0 - (if A (doc n) then 1 else 0) :=
  (Fintype.card_ofFinset (p := realizedSet n A) (fullBook n A)
    (fun _ => mem_fullBook hn hd)).trans (fullBook_card n hd)

end Codebooks

section CardinalityBudget

/-- At most k positions are returned. -/
def budget (k : ℕ) : Family ℕ := fun g => g.card ≤ k

theorem budget_down (k : ℕ) : Down (budget k) :=
  fun _ _ hyx hx => le_trans (Finset.card_le_card hyx) hx

theorem limit_budget (n k i : ℕ) (hi : 1 ≤ i) :
    limit n (budget k) i = min n (i-1+k) := by
  classical
  unfold limit
  apply le_antisymm
  · apply min_le_min le_rfl
    unfold cap
    apply max_le (by omega)
    apply Finset.sup_le
    intro r hr
    obtain ⟨_,_,ha⟩ := mem_filter.mp hr
    change (Icc i r).card ≤ k at ha
    rw [Nat.card_Icc] at ha
    change r ≤ i-1+k
    omega
  · apply le_min (min_le_left _ _)
    by_cases hs : i ≤ min n (i-1+k)
    · apply le_cap hs (min_le_left _ _)
      change (Icc i (min n (i-1+k))).card ≤ k
      rw [Nat.card_Icc]
      omega
    · have hf := cap_floor n (budget k) i
      omega

theorem ways_congr {c d : ℕ → ℕ} (he : ∀ j, 1 ≤ j → c j = d j) (m i p : ℕ) :
    ways c m i p = ways d m i p := by
  induction m generalizing i p with
  | zero => rfl
  | succ m ih =>
    rw [ways,ways]
    apply Finset.sum_congr
    · unfold choices
      rw [he (i+1) (by omega)]
    · intro v _
      exact ih (i+1) v

def budgetCount (n k : ℕ) : ℕ := ways (fun i => min n (i-1+k)) n 0 0

def fullBudgetCount (n k : ℕ) : ℕ := budgetCount n k - (if n ≤ k then 1 else 0)

theorem profile_card_budget (n k : ℕ) :
    @Fintype.card (profiles n (budget k)) (profileFintype n (budget k)) =
      budgetCount n k := by
  rw [profile_card]
  exact ways_congr (limit_budget n k) n 0 0

theorem realized_card_budget (n k : ℕ) (hn : 1 ≤ n) :
    @Fintype.card (realizedSet n (budget k)) (realizedFintype hn (budget_down k)) =
      fullBudgetCount n k := by
  rw [realized_card]
  have h := ways_congr (limit_budget n k) n 0 0
  rw [h]
  have ha : budget k (doc n) ↔ n ≤ k := by simp [budget,doc,Nat.card_Icc]
  unfold fullBudgetCount budgetCount
  by_cases hk : n ≤ k
  · rw [ite_eq_left (ha.mpr hk),ite_eq_left hk]
  · rw [ite_eq_right ((not_congr ha).mpr hk),ite_eq_right hk]

-- Small executable regression checks. The general theorems above do not depend on these cases.
#guard budgetCount 5 0 == 1
#guard budgetCount 5 1 == 32
#guard budgetCount 5 2 == 89
#guard budgetCount 5 5 == 132
#guard fullBudgetCount 5 5 == 131

end CardinalityBudget

#print axioms augment_full
#print axioms augment_same
#print axioms full_iff_visible
#print axioms doc_nonempty
#print axioms no_jumps_iff
#print axioms decode_inside
#print axioms decode_nonempty
#print axioms realized_iff_same
#print axioms visible_decode_iff
#print axioms realized_iff
#print axioms flat_profile
#print axioms flat_realized_iff
#print axioms prepend_injective
#print axioms path_head
#print axioms path_step
#print axioms good_step
#print axioms mem_paths
#print axioms children_disjoint
#print axioms paths_card
#print axioms good_iff_profile
#print axioms mem_book
#print axioms book_card
#print axioms profile_card
#print axioms realized_legal
#print axioms mem_fullBook
#print axioms fullBook_card
#print axioms realized_card
#print axioms budget_down
#print axioms limit_budget
#print axioms ways_congr
#print axioms profile_card_budget
#print axioms realized_card_budget

end PathBudget
