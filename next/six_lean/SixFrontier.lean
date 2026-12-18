import SixPolicy
import SixData

/-! Exact attainable frontier and strict suboptimality of EVERY optimizer of the
separate-table objective, over arbitrary linear ordered fields. -/
namespace SixGame

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {g : Instance} {c : Cert} {p : Policy R} {r s u q t : R}

def left (q : R) : R := (q-1)/q
def right (q : R) : R := q/(q+1)

structure Evidence (g : Instance) (q : R) (a b : Policy R) : Prop where
  positive : 0 < q
  base : ∀ p, Dist g p → ∀ r, Common g p r → q-1 ≤ q*r
  wall : ∀ p, Dist g p → ∀ r s, Common g p r → Separate g p s → q ≤ q*r+s
  start : Dist g a ∧ Common g a (left q) ∧ Separate g a 1
  stop : Dist g b ∧ Separate g b (right q)

variable {a b : Policy R}

theorem checked_evidence (h : checked g c = true) :
    Evidence g (↑c.q : R) (first c) (second c) :=
  ⟨positive_q h,fun _ hp _ hr => common_lower h hp hr,
    fun _ hp _ _ hr hs => tradeoff h hp hr hs,endpoint_common h,endpoint_separate h⟩

/-- Least admissible bounds define the two worst losses without assuming compactness. -/
structure Exact (g : Instance) (p : Policy R) (r s : R) : Prop where
  dist : Dist g p
  real : Common g p r
  sep : Separate g p s
  lowerReal : ∀ r', Common g p r' → r ≤ r'
  lowerSep : ∀ s', Separate g p s' → s ≤ s'

omit [IsStrictOrderedRing R] in
theorem left_eq (hq : 0 < q) : q * left q = q-1 := by
  rw [left,mul_div_cancel₀ _ hq.ne']

theorem right_eq (hq : 0 < q) : q * right q + right q = q := by
  have h1 : 0 < q+1 := add_pos hq one_pos
  rw [← add_one_mul,right,mul_div_cancel₀ _ h1.ne']

theorem strict_gap (hq : 0 < q) : left q < right q := by
  rw [left,right,div_lt_div_iff₀ hq (add_pos hq one_pos)]
  linarith

theorem real_min (e : Evidence g q a b) (hp : Dist g p) (hr : Common g p r) :
    left q ≤ r := by
  apply (mul_le_mul_iff_right₀ e.positive).mp
  rw [left_eq e.positive]
  exact e.base p hp r hr

theorem sep_min (e : Evidence g q a b) (hp : Dist g p) (hs : Separate g p s) :
    right q ≤ s := by
  rw [right,div_le_iff₀ (add_pos e.positive one_pos)]
  linarith only [e.wall p hp s s (separate_common hs) hs]

theorem wall_exact (e : Evidence g q a b) (hp : Dist g p)
    (hr : Common g p r) (hs : Separate g p s) (he : q*r+s = q) : Exact g p r s := by
  refine ⟨hp,hr,hs,?_,?_⟩
  · intro r' hr'
    apply (mul_le_mul_iff_right₀ e.positive).mp
    linarith only [he,e.wall p hp r' s hr' hs]
  · intro s' hs'
    linarith only [he,e.wall p hp r s' hr hs']

theorem exact_start (e : Evidence g q a b) : Exact g a (left q) 1 :=
  wall_exact e e.start.1 e.start.2.1 e.start.2.2 (by rw [left_eq e.positive,sub_add_cancel])

theorem exact_stop (e : Evidence g q a b) : Exact g b (right q) (right q) :=
  wall_exact e e.stop.1 (separate_common e.stop.2) e.stop.2 (right_eq e.positive)

/-- Every policy meeting the best separate bound realizes the strict gap. -/
theorem every_optimizer_fails (e : Evidence g q a b) (hp : Dist g p)
    (hs : Separate g p (right q)) :
    Exact g p (right q) (right q) ∧ left q < right q ∧ ¬ Common g p (left q) := by
  have ex := wall_exact e hp (separate_common hs) hs (right_eq e.positive)
  exact ⟨ex,strict_gap e.positive,fun h => (strict_gap e.positive).not_ge (ex.lowerReal _ h)⟩

theorem segment (e : Evidence g q a b) (ht : 0 ≤ t) (hu : t ≤ 1) :
    Exact g (mix a b t) (t * left q + (1-t) * right q) (t*1 + (1-t)*right q) := by
  have h0 := exact_start e
  have h1 := exact_stop e
  apply wall_exact e (mixed_dist h0.dist h1.dist ht hu)
    (mixed_common h0.real h1.real ht hu) (mixed_separate h0.sep h1.sep ht hu)
  calc
    _ = t*(q*left q+1) + (1-t)*(q*right q + right q) := by ring
    _ = _ := by rw [left_eq e.positive,right_eq e.positive]; ring

def limitValue (q u : R) : R := max (left q) (1-u/q)

theorem necessary_limit (e : Evidence g q a b) (hp : Dist g p)
    (hr : Common g p r) (hs : Separate g p u) : limitValue q u ≤ r := by
  refine max_le (real_min e hp hr) ?_
  apply (mul_le_mul_iff_right₀ e.positive).mp
  rw [mul_sub,mul_one,mul_div_cancel₀ _ e.positive.ne']
  linarith only [e.wall p hp r u hr hs]

theorem relaxed_limit (hq : 0 < q) (hu : 1 ≤ u) : limitValue q u = left q := by
  apply max_eq_left
  apply (mul_le_mul_iff_right₀ hq).mp
  rw [mul_sub,mul_one,mul_div_cancel₀ _ hq.ne',left_eq hq]
  exact sub_le_sub le_rfl hu

theorem strict_limit (hq : 0 < q) (hu : u ≤ 1) : limitValue q u = 1-u/q := by
  apply max_eq_right
  apply (mul_le_mul_iff_right₀ hq).mp
  rw [mul_sub,mul_one,mul_div_cancel₀ _ hq.ne',left_eq hq]
  exact sub_le_sub le_rfl hu

theorem interpolate (e : Evidence g q a b) (h0 : right q ≤ u) (h1 : u ≤ 1) :
    Exact g (mix a b ((q+1)*u-q)) (limitValue q u) u := by
  have hq1 : 0 < q+1 := add_pos e.positive one_pos
  let t := (q+1)*u-q
  have ht : 0 ≤ t := by
    apply sub_nonneg.mpr
    rw [mul_comm]
    exact (div_le_iff₀ hq1).mp h0
  have hu : t ≤ 1 := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_left h1 hq1.le]
  have he : t*1 + (1-t)*right q = u := by
    calc
      _ = t + (1-u)*(q*right q + right q) := by unfold t; ring
      _ = _ := by rw [right_eq e.positive]; unfold t; ring
  have hf : t*left q + (1-t)*right q = limitValue q u := by
    rw [strict_limit e.positive h1]
    apply mul_left_cancel₀ e.positive.ne'
    rw [mul_sub q 1,mul_one,mul_div_cancel₀ _ e.positive.ne',← he]
    calc
      _ = t*(q*left q) + (1-t)*(q*right q + right q) - (1-t)*right q := by ring
      _ = _ := by rw [left_eq e.positive,right_eq e.positive]; ring
  have hx := segment e ht hu
  rwa [he,hf] at hx

/-- For a separate-table budget u, feasibility starts at q/(q+1). -/
theorem feasible_iff (e : Evidence g q a b) (u : R) :
    (∃ p, Dist g p ∧ Separate g p u) ↔ right q ≤ u := by
  constructor
  · rintro ⟨p,hp,hu⟩
    exact sep_min e hp hu
  · intro hu
    exact ⟨b,e.stop.1,fun y hy P hP => (e.stop.2 y hy P hP).trans hu⟩

/-- The constrained optimum is max((q-1)/q, 1-u/q) throughout the feasible range. -/
theorem optimal_limit (e : Evidence g q a b) (hu : right q ≤ u) :
    (∃ p, Dist g p ∧ Separate g p u ∧ Common g p (limitValue q u)) ∧
    (∀ p, Dist g p → Separate g p u → ∀ r, Common g p r → limitValue q u ≤ r) := by
  refine ⟨?_,fun _ hp hs _ hr => necessary_limit e hp hr hs⟩
  rcases le_total 1 u with h1|h1
  · rw [relaxed_limit e.positive h1]
    exact ⟨a,e.start.1,fun y hy P hP => (e.start.2.2 y hy P hP).trans h1,e.start.2.1⟩
  · have hx := interpolate e hu h1
    exact ⟨_,hx.dist,hx.sep,hx.real⟩

/- Width saturates at the document length. -/
def wider (h : ℕ) : Instance := {g6 with width := h}

omit [IsStrictOrderedRing R] in
theorem wider_valid {h : ℕ} (hh : 6 ≤ h) {W : Table R} :
    Valid (wider h) W ↔ Valid g6 W := by
  have he (i j : ℕ) (hj : j ∈ Finset.range 6) :
      permitted (wider h) i j = permitted g6 i j := by
    rw [Finset.mem_range] at hj
    have h1 : j+1 ≤ i+h := by omega
    have h2 : j+1 ≤ i+6 := by omega
    simp [permitted,wider,g6,h1,h2]
  constructor
  · intro hw
    refine ⟨hw.nonneg,?_,hw.rows,hw.cols⟩
    intro i hi j hj h0
    exact hw.shape i hi j hj ((he i j hj).trans h0)
  · intro hw
    refine ⟨hw.nonneg,?_,hw.rows,hw.cols⟩
    intro i hi j hj h0
    exact hw.shape i hi j hj ((he i j hj).symm.trans h0)

omit [IsStrictOrderedRing R] in
theorem wider_common {h : ℕ} (hh : 6 ≤ h) :
    Common (wider h) p r ↔ Common g6 p r :=
  ⟨fun hu y hy W hw => hu y hy W ((wider_valid hh).mpr hw),
   fun hu y hy W hw => hu y hy W ((wider_valid hh).mp hw)⟩

omit [IsStrictOrderedRing R] in
theorem wider_separate {h : ℕ} (hh : 6 ≤ h) :
    Separate (wider h) p r ↔ Separate g6 p r :=
  ⟨fun hu y hy P hP => hu y hy P (fun x hx => (wider_valid hh).mpr (hP x hx)),
   fun hu y hy P hP => hu y hy P (fun x hx => (wider_valid hh).mp (hP x hx))⟩

theorem width_four : Evidence g4 (6 : R) (first c4) (second c4) := by
  have he : (↑c4.q : R) = 6 := by norm_num [c4]
  rw [← he]
  exact checked_evidence accepted4

theorem width_five : Evidence g5 (3 : R) (first c5) (second c5) := by
  have he : (↑c5.q : R) = 3 := by norm_num [c5]
  rw [← he]
  exact checked_evidence accepted5

theorem width_six : Evidence g6 (5 : R) (first c6) (second c6) := by
  have he : (↑c6.q : R) = 5 := by norm_num [c6]
  rw [← he]
  exact checked_evidence accepted6

theorem width_six_or_more {h : ℕ} (hh : 6 ≤ h) :
    Evidence (wider h) (5 : R) (first c6) (second c6) := by
  have e := width_six (R := R)
  exact ⟨e.positive,
    fun p hp r hr => e.base p hp r ((wider_common hh).mp hr),
    fun p hp r s hr hs => e.wall p hp r s ((wider_common hh).mp hr) ((wider_separate hh).mp hs),
    ⟨e.start.1,(wider_common hh).mpr e.start.2.1,(wider_separate hh).mpr e.start.2.2⟩,
    ⟨e.stop.1,(wider_separate hh).mpr e.stop.2⟩⟩

def exampleGame (h : ℕ) : Instance :=
  if h = 4 then g4 else if h = 5 then g5 else wider h

def exampleCert (h : ℕ) : Cert := if h = 4 then c4 else if h = 5 then c5 else c6

def slope (h : ℕ) : R := if h = 4 then 6 else if h = 5 then 3 else 5

theorem case_inputs {h : ℕ} (hh : 4 ≤ h) :
    (exampleGame h).width = h ∧ (exampleGame h).count = (if h=4 then 2 else 3) ∧
    (exampleGame h).starts.sum = 6 ∧ (exampleGame h).ends.sum = 6 := by
  by_cases h4 : h = 4
  · subst h
    decide
  by_cases h5 : h = 5
  · subst h
    decide
  rw [exampleGame,ite_eq_right h4,ite_eq_right h5,ite_eq_right h4]
  exact ⟨rfl,rfl,by change g6.starts.sum = 6; decide,by change g6.ends.sum = 6; decide⟩

theorem all_widths {h : ℕ} (hh : 4 ≤ h) :
    Evidence (exampleGame h) (slope (R := R) h) (first (exampleCert h)) (second (exampleCert h)) := by
  by_cases h4 : h = 4
  · subst h
    exact width_four
  by_cases h5 : h = 5
  · subst h
    exact width_five
  simp only [exampleGame,exampleCert,slope,ite_eq_right h4,ite_eq_right h5]
  exact width_six_or_more (by omega)

theorem gap_for_every_width {h : ℕ} (hh : 4 ≤ h) :
    (∃ p : Policy R, Exact (exampleGame h) p (left (slope h)) 1) ∧
    (∃ p : Policy R, Exact (exampleGame h) p (right (slope h)) (right (slope h))) ∧
    (∀ p : Policy R, Dist (exampleGame h) p → Separate (exampleGame h) p (right (slope h)) →
      Exact (exampleGame h) p (right (slope h)) (right (slope h)) ∧
      left (slope h : R) < right (slope h) ∧ ¬ Common (exampleGame h) p (left (slope h))) := by
  have e := all_widths (R := R) hh
  exact ⟨⟨_,exact_start e⟩,⟨_,exact_stop e⟩,fun _ hp hs => every_optimizer_fails e hp hs⟩

/- Every row on the lower certificate becomes tight at the frontier. -/
theorem rows_tight (hr : Common g p r) {rows : List (ℕ × ℕ)}
    (hc : ∀ a ∈ rows, allowed g a.1 = true ∧ legal g a.2 = true)
    (he : mean p (rewards rows) = ↑rows.length * r) :
    ∀ a ∈ rows, mean p (loss (liftTable a.2) a.1) = r := by
  induction rows with
  | nil => simp
  | cons v rows ih =>
    have hv := hc v (by simp)
    have ht (a : ℕ × ℕ) (ha : a ∈ rows) := hc a (by simp [ha])
    have hv' := hr v.1 hv.1 _ (lift_valid hv.2)
    have ht' := rows_upper hr ht
    have heq : rewards (R := R) (v::rows) =
        fun x => loss (liftTable v.2) v.1 x + rewards rows x := by
      funext x
      simp [rewards]
    rw [heq,mean_add,List.length_cons,Nat.cast_succ,add_mul,one_mul] at he
    intro a ha
    rcases List.mem_cons.mp ha with h|h
    · subst a
      linarith only [he,hv',ht']
    · exact ih ht (by linarith only [he,hv',ht']) a h

def Attains (g : Instance) (p : Policy R) (r s : R) : Prop :=
  (∃ y, allowed g y = true ∧ ∃ W, Valid g W ∧ mean p (loss W y) = r) ∧
  ∃ y, allowed g y = true ∧ ∃ P : ℕ → Table R, (∀ x, allowed g x = true → Valid g (P x)) ∧
    mean p (fun x => loss (P x) y x) = s

theorem frontier_witness (h : checked g c = true) (hp : Dist g p)
    (hr : Common g p r) (hs : Separate g p s) (he : (↑c.q : R)*r+s = ↑c.q) :
    Attains g p r s := by
  obtain ⟨hq,_,_,_,hwall,_,_,_,hok,hy⟩ := verified_header h
  have ht := rows_upper hr hok
  rw [hwall] at ht
  have hv (x : ℕ) (hx : allowed g x = true) : Valid g (liftTable (R := R) (c.plan x)) :=
    lift_valid (verified_lower h hx).1
  have hu := hs c.rival hy _ hv
  have hl := mean_lower hp (r := ↑c.q) (f := fun x => rewards c.wall x +
    loss (liftTable (c.plan x)) c.rival x) (fun _ hx => wall_row h hx)
  rw [mean_add] at hl
  have heq : mean p (rewards c.wall) = ↑c.wall.length*r := by
    rw [hwall]
    linarith only [ht,hu,he,hl]
  have hne : c.wall ≠ [] := by
    intro hzero
    rw [hzero,List.length_nil] at hwall
    omega
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ hne
  exact ⟨⟨a.1,(hok a ha).1,_,lift_valid (hok a ha).2,rows_tight hr hok heq a ha⟩,
    ⟨_,hy,_,hv,by linarith only [ht,hu,he,hl]⟩⟩

theorem all_width_witness {h : ℕ} (hh : 4 ≤ h) (hp : Dist (exampleGame h) p)
    (hr : Common (exampleGame h) p r) (hs : Separate (exampleGame h) p s)
    (he : (slope h : R)*r+s = slope h) : Attains (exampleGame h) p r s := by
  by_cases h4 : h = 4
  · subst h
    apply frontier_witness accepted4 hp hr hs
    have hq : (↑c4.q : R) = slope 4 := by norm_num [slope,c4]
    rwa [hq]
  by_cases h5 : h = 5
  · subst h
    apply frontier_witness accepted5 hp hr hs
    have hq : (↑c5.q : R) = slope 5 := by norm_num [slope,c5]
    rwa [hq]
  simp only [exampleGame,ite_eq_right h4,ite_eq_right h5] at hp hr hs ⊢
  have h6 : 6 ≤ h := by omega
  have hq : (↑c6.q : R) = slope h := by norm_num [slope,c6,h4,h5]
  obtain ⟨⟨y,hy,W,hw,er⟩,z,hz,P,hP,es⟩ :=
    frontier_witness accepted6 hp ((wider_common h6).mp hr) ((wider_separate h6).mp hs)
      (by rwa [hq])
  exact ⟨⟨y,hy,W,(wider_valid h6).mpr hw,er⟩,
    ⟨z,hz,P,fun x hx => (wider_valid h6).mpr (hP x hx),es⟩⟩

/- The six-bit representation includes every permitted subset, not only the full budget. -/
open Finset
def picks (x : ℕ) : Finset ℕ := (range 6).filter fun i => x.testBit i = true

def full (x i j : ℕ) : Bool := each6 fun k =>
  !(decide (i ≤ k ∧ k ≤ j)) || x.testBit k

def semantics (x : ℕ) : Bool :=
  decide (size x = sum6 (fun i => if x.testBit i then 1 else 0)) &&
  each6 fun i => each6 fun j => decide (hit x i j = if full x i j then 1 else 0)

set_option maxHeartbeats 1000000 in
theorem verify_bits : (List.range 64).all semantics = true := by decide +kernel

theorem mask_size {x : ℕ} (hx : x < 64) : size x = (picks x).card := by
  have h := List.all_eq_true.mp verify_bits x (List.mem_range.mpr hx)
  have he : size x = sum6 (fun i => if x.testBit i then 1 else 0) :=
    of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1
  rw [he,picks,Finset.card_filter]
  simp only [sum6,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]

theorem full_iff (x i j : ℕ) :
    full x i j = true ↔ ∀ k ∈ range 6, i ≤ k → k ≤ j → k ∈ picks x := by
  constructor
  · intro h k hk hl hr
    have ht := each6_ok h hk
    simp [picks,hk,hl,hr] at ht ⊢
    exact ht
  · intro h
    have hv (k : ℕ) (hk : k ∈ range 6) :
        (!(decide (i ≤ k ∧ k ≤ j)) || x.testBit k) = true := by
      by_cases hb : i ≤ k ∧ k ≤ j
      · have hh := (Finset.mem_filter.mp (h k hk hb.1 hb.2)).2
        simp [hh]
      · simp [hb]
    simp only [full,each6,Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨hv 0 (by decide),hv 1 (by decide)⟩,hv 2 (by decide)⟩,
      hv 3 (by decide)⟩,hv 4 (by decide)⟩,hv 5 (by decide)⟩

theorem mask_hit {x i j : ℕ} (hx : x < 64) (hi : i ∈ range 6) (hj : j ∈ range 6) :
    hit x i j = if (∀ k ∈ range 6, i ≤ k → k ≤ j → k ∈ picks x) then 1 else 0 := by
  have h := List.all_eq_true.mp verify_bits x (List.mem_range.mpr hx)
  have he : hit x i j = if full x i j then 1 else 0 :=
    of_decide_eq_true (each6_ok (each6_ok ((Bool.and_eq_true _ _).mp h).2 hi) hj)
  simp only [he,full_iff]

def encode6 (a b c d e f : Bool) : ℕ :=
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*f.toNat

theorem bits_roundtrip : ∀ a b c d e f : Bool,
    let x := encode6 a b c d e f
    x < 64 ∧ x.testBit 0 = a ∧ x.testBit 1 = b ∧ x.testBit 2 = c ∧
    x.testBit 3 = d ∧ x.testBit 4 = e ∧ x.testBit 5 = f := by decide +kernel

theorem mask_complete {X : Finset ℕ} (hx : X ⊆ range 6) (hcard : X.card ≤ g.count) :
    ∃ x, allowed g x = true ∧ picks x = X := by
  let b := fun i : ℕ => decide (i ∈ X)
  let x := encode6 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)
  obtain ⟨hl,h0,h1,h2,h3,h4,h5⟩ := bits_roundtrip (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)
  have he (i : ℕ) (hi : i ∈ range 6) : x.testBit i = b i := by
    rw [mem_range] at hi
    have hcase : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
    rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  have heq : picks x = X := by
    ext i
    by_cases hi : i ∈ range 6
    · simp [picks,hi,he i hi,b]
    · have hn : i ∉ X := fun h => hi (hx h)
      simp [picks,hi,hn]
  exact ⟨x,decide_eq_true ⟨hl,by rw [mask_size hl,heq]; exact hcard⟩,heq⟩

#print axioms checked_evidence
#print axioms left_eq
#print axioms right_eq
#print axioms strict_gap
#print axioms real_min
#print axioms sep_min
#print axioms wall_exact
#print axioms exact_start
#print axioms exact_stop
#print axioms every_optimizer_fails
#print axioms segment
#print axioms necessary_limit
#print axioms relaxed_limit
#print axioms strict_limit
#print axioms interpolate
#print axioms feasible_iff
#print axioms optimal_limit
#print axioms wider_valid
#print axioms wider_common
#print axioms wider_separate
#print axioms width_four
#print axioms width_five
#print axioms width_six
#print axioms width_six_or_more
#print axioms case_inputs
#print axioms all_widths
#print axioms gap_for_every_width
#print axioms rows_tight
#print axioms frontier_witness
#print axioms all_width_witness
#print axioms verify_bits
#print axioms mask_size
#print axioms full_iff
#print axioms mask_hit
#print axioms bits_roundtrip
#print axioms mask_complete

end SixGame
