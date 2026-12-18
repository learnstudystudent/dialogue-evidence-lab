import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Saddle-point certificate for an empirical lottery with hidden draws. -/

open Finset
noncomputable section
namespace SaddleBridge

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {I J : Type*} [Fintype I] [Fintype J] {d : J → ℕ}

/-- A row of a table is stored in shortest-first order within each column. -/
abbrev Table (R : Type*) (d : J → ℕ) := (j : J) → Fin (d j) → R

def dot (u v : I → R) : R := ∑ i, u i * v i
def pair (w : J → R) (p x : Table R d) : R := ∑ j, w j * dot (p j) (x j)
def avg (N : ℕ) (f : ℕ → R) : R := (∑ t ∈ range N, f t) / N
def Prob (p : I → R) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
def Cube (x : I → R) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 1

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sub_left (a b c : I → R) : dot (a - b) c = dot a c - dot b c := by
  simp only [dot, Pi.sub_apply, sub_mul, sum_sub_distrib]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sub_right (a b c : I → R) : dot a (b - c) = dot a b - dot a c := by
  simp only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem swap (a b : I → R) : dot a b = dot b a := by
  unfold dot
  exact sum_congr rfl fun i _ => mul_comm (a i) (b i)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem pair_sub_left (w : J → R) (a b c : Table R d) :
    pair w (a - b) c = pair w a c - pair w b c := by
  simp only [pair, Pi.sub_apply, sub_left, mul_sub, sum_sub_distrib]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem pair_sub_right (w : J → R) (a b c : Table R d) :
    pair w a (b - c) = pair w a b - pair w a c := by
  simp only [pair, Pi.sub_apply, sub_right, mul_sub, sum_sub_distrib]

theorem avg_mono {N : ℕ} {f g : ℕ → R} (h : ∀ t < N, f t ≤ g t) :
    avg N f ≤ avg N g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun t ht => h t (mem_range.mp ht)) (by positivity)

theorem avg_const {N : ℕ} (hn : 0 < N) (a : R) : avg N (fun _ => a) = a := by
  have : (0 : R) < N := by positivity
  simp only [avg, sum_const, card_range, nsmul_eq_mul]
  field_simp

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem avg_sub (N : ℕ) (f g : ℕ → R) :
    avg N (fun t => f t - g t) = avg N f - avg N g := by
  simp only [avg, sum_sub_distrib, sub_div]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem avg_mix (N : ℕ) (p : I → R) (f : ℕ → I → R) :
    avg N (fun t => ∑ i, p i * f t i) = ∑ i, p i * avg N (fun t => f t i) := by
  unfold avg
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul, mul_sum, mul_assoc]

/-! The response conditions need only hold against fixed comparison actions. -/

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem step_identity (w : J → R) (p s z x p₀ x₀ : Table R d) (c c₀ : R) :
    (c₀ - pair w p₀ x) - (c - pair w p x₀) =
    pair w (p - s) (x₀ - z) + pair w (p₀ - s) (z - x) +
    ((c₀ - pair w p₀ z) - (c - pair w p z)) + (pair w s x₀ - pair w s x) := by
  simp only [pair_sub_left, pair_sub_right]
  ring

theorem step_bound (w : J → R) (p s z x p₀ x₀ : Table R d) (c c₀ : R)
    (hp : c₀ - pair w p₀ z ≤ c - pair w p z) (hx : pair w s x₀ ≤ pair w s x) :
    (c₀ - pair w p₀ x) - (c - pair w p x₀) ≤
    pair w (p - s) (x₀ - z) + pair w (p₀ - s) (z - x) := by
  rw [step_identity w p s z x p₀ x₀ c c₀]
  linarith only [hp,hx]

variable {N : ℕ} {w : J → R} {p s z x : ℕ → Table R d} {p₀ x₀ : Table R d}
    {c : ℕ → R} {c₀ E F : R}

theorem bridge
    (hp : ∀ t < N, c₀ - pair w p₀ (z t) ≤ c t - pair w (p t) (z t))
    (hx : ∀ t < N, pair w (s t) x₀ ≤ pair w (s t) (x t))
    (he : ∑ t ∈ range N, pair w (p t - s t) (x₀ - z t) ≤ E)
    (hf : ∑ t ∈ range N, pair w (p₀ - s t) (z t - x t) ≤ F) :
    (∑ t ∈ range N, (c₀ - pair w p₀ (x t))) - (∑ t ∈ range N, (c t - pair w (p t) x₀)) ≤ E + F := by
  rw [← sum_sub_distrib]
  have h := add_le_add he hf
  rw [← sum_add_distrib] at h
  exact le_trans (sum_le_sum fun t ht => step_bound _ _ _ _ _ _ _ _ _
    (hp t (mem_range.mp ht)) (hx t (mem_range.mp ht))) h

theorem mean_gap
    (hp : ∀ t < N, c₀ - pair w p₀ (z t) ≤ c t - pair w (p t) (z t))
    (hx : ∀ t < N, pair w (s t) x₀ ≤ pair w (s t) (x t))
    (he : ∑ t ∈ range N, pair w (p t - s t) (x₀ - z t) ≤ E)
    (hf : ∑ t ∈ range N, pair w (p₀ - s t) (z t - x t) ≤ F) :
    avg N (fun t => c₀ - pair w p₀ (x t)) -
    avg N (fun t => c t - pair w (p t) x₀) ≤ (E+F)/N := by
  unfold avg
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (bridge hp hx he hf) (by positivity)

/-! A signed lower bound by averaging fixed responses. The two games may have
different attackers. Only their worst-case values need to be close. -/

theorem mix_upper {π : I → R} {f : I → R} {a : R}
    (hπ : Prob π) (h : ∀ i, f i ≤ a) : (∑ i, π i * f i) ≤ a := by
  calc
    _ ≤ ∑ i, π i * a := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hπ.1 i)
    _ = a := by rw [← sum_mul, hπ.2, one_mul]

theorem mix_lower {π : I → R} {f : I → R} {a : R}
    (hπ : Prob π) (h : ∀ i, a ≤ f i) : a ≤ ∑ i, π i * f i := by
  calc
    a = ∑ i, π i * a := by rw [← sum_mul, hπ.2, one_mul]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hπ.1 i)

theorem signed_lower {π : I → R} {f : ℕ → I → R} {lo V : R}
    (hn : 0 < N) (hπ : Prob π)
    (hbest : ∀ i, lo ≤ avg N (fun t => f t i))
    (hv : ∀ t < N, (∑ i, π i * f t i) ≤ V) : lo ≤ V := by
  calc
    lo ≤ ∑ i, π i * avg N (fun t => f t i) := mix_lower hπ hbest
    _ = avg N (fun t => ∑ i, π i * f t i) := (avg_mix N π f).symm
    _ ≤ avg N (fun _ => V) := avg_mono hv
    _ = V := avg_const hn V

theorem transfer {lo hi η δ U V U' V' : R}
    (hu : U ≤ hi) (hv : lo ≤ V) (hg : hi - lo ≤ δ)
    (hu' : |U' - U| ≤ η) (hv' : |V' - V| ≤ η) :
    lo - η ≤ V' ∧ U' ≤ hi + η ∧ U' - V' ≤ δ + 2 * η := by
  have a := (abs_le.mp hu').2
  have b := (abs_le.mp hv').1
  constructor
  · linarith only [hv,b]
  constructor
  · linarith only [hu,a]
  · linarith only [hu,hv,hg,a,b]

theorem clipped {lo hi η U' V' : R}
    (hlo : lo - η ≤ V') (hhi : U' ≤ hi + η) (h0 : 0 ≤ V') (h1 : U' ≤ 1) :
    max 0 (lo - η) ≤ V' ∧ U' ≤ min 1 (hi + η) ∧
    U' - V' ≤ min 1 (hi + η) - max 0 (lo - η) := by
  have a := max_le h0 hlo
  have b := le_min h1 hhi
  exact ⟨a,b,sub_le_sub b a⟩

/-- The worst-case projected loss of the returned lottery is the response value
at the average play. For a rival lottery, upper bounds per sampled scenario
suffice. No optimal mixture or finite-dimensional minimax theorem is needed. -/
theorem certificate {π : I → R} {y : I → Table R d} {η U V U' V' : R}
    (hn : 0 < N) (hπ : Prob π)
    (hp : ∀ t < N, c₀ - pair w p₀ (z t) ≤ c t - pair w (p t) (z t))
    (hx : ∀ t < N, pair w (s t) x₀ ≤ pair w (s t) (x t))
    (he : ∑ t ∈ range N, pair w (p t - s t) (x₀ - z t) ≤ E)
    (hf : ∑ t ∈ range N, pair w (p₀ - s t) (z t - x t) ≤ F)
    (hbest : ∀ i, avg N (fun t => c t - pair w (p t) x₀) ≤
                   avg N (fun t => c t - pair w (p t) (y i)))
    (hu : U = avg N (fun t => c₀ - pair w p₀ (x t)))
    (hv : ∀ t < N, (∑ i, π i * (c t - pair w (p t) (y i))) ≤ V)
    (hu' : |U' - U| ≤ η) (hv' : |V' - V| ≤ η) :
    avg N (fun t => c t - pair w (p t) x₀) - η ≤ V' ∧
    U' ≤ U + η ∧ U' - V' ≤ (E+F)/N + 2 * η := by
  have low := signed_lower (f := fun t i => c t - pair w (p t) (y i)) hn hπ hbest hv
  exact transfer le_rfl low (by rw [hu]; exact mean_gap hp hx he hf) hu' hv'

/-! One-sided grid rounding on a single positive-demand column. Primes here
denote the exact, unrounded FTRL points; unprimed points are the ones played. -/

def massBefore {m : ℕ} (s : Fin m → R) (k : ℕ) : R :=
  ∑ i, if i.val < k then s i else 0

def Hit {m : ℕ} (x : Fin m → R) : Prop :=
  ∃ k : ℕ, ∀ i, x i = if i.val < k then 1 else 0

def RoundZ (z z' : I → R) (h : R) : Prop := ∀ i, 0 ≤ z' i - z i ∧ z' i - z i ≤ h

def RoundS {m : ℕ} (s s' z : Fin m → R) (h : R) : Prop :=
  dot s' z ≤ dot s z ∧ ∀ k, massBefore s k ≤ massBefore s' k + h

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem hit_mass {m k : ℕ} {x : Fin m → R}
    (hx : ∀ i, x i = if i.val < k then 1 else 0) (s : Fin m → R) :
    dot s x = massBefore s k := by
  unfold dot massBefore
  refine sum_congr rfl fun i _ => ?_
  rw [hx i]
  split <;> simp

theorem hit_cube {m : ℕ} {x : Fin m → R} (hx : Hit x) : Cube x := by
  obtain ⟨k,hk⟩ := hx
  intro i
  rw [hk i]
  split <;> simp

theorem round_z {p s z z' : I → R} {h : R}
    (hp : Prob p) (hs : Prob s) (hz : RoundZ z z' h) (u : I → R) :
    dot (p - s) (u - z) ≤ dot (p - s) (u - z') + h := by
  have a : dot p (z' - z) ≤ h := mix_upper hp (fun i => (hz i).2)
  have b : 0 ≤ dot s (z' - z) := mix_lower hs (fun i => (hz i).1)
  simp only [sub_left, sub_right] at a b ⊢
  linarith only [a,b]

theorem round_s {m : ℕ} {s s' z x : Fin m → R} {h : R}
    (hs : RoundS s s' z h) (hx : Hit x) (v : Fin m → R) :
    dot (v - s) (z - x) ≤ dot (v - s') (z - x) + h := by
  obtain ⟨k,hk⟩ := hx
  have a : dot s x ≤ dot s' x + h := by rw [hit_mass hk, hit_mass hk]; exact hs.2 k
  simp only [sub_left, sub_right]
  linarith only [a,hs.1]

theorem grid_loss {m : ℕ} {p s s' z z' x : Fin m → R} {G : R}
    (hp : Prob p) (hs : Prob s) (hz : RoundZ z z' (1/G))
    (hr : RoundS s s' z (1/G)) (hx : Hit x) (u v : Fin m → R) :
    dot (p - s) (u - z) + dot (v - s) (z - x) ≤
    dot (p - s) (u - z') + dot (v - s') (z - x) + 2/G := by
  rw [show 2/G = 1/G + 1/G by ring]
  linarith only [round_z hp hs hz u, round_s hr hx v]

/-- Any maximizer over a finite collection of shifts beats their barycenter.
This only needs the weighted-mean property, not independence across coordinates. -/
theorem best_shift {s s' z : I → R} {μ : J → R} {r : J → I → R}
    (hμ : Prob μ) (hme : ∀ i, ∑ j, μ j * r j i = s' i)
    (hbest : ∀ j, dot (r j) z ≤ dot s z) : dot s' z ≤ dot s z := by
  have hu := mix_upper hμ hbest
  calc
    dot s' z = ∑ j, μ j * dot (r j) z := by
      unfold dot
      simp_rw [mul_sum]
      symm
      rw [sum_comm]
      simp_rw [← mul_assoc, ← sum_mul, hme]
    _ ≤ _ := hu

/-! Euclidean FTRL. b is the translated cumulative gradient, not the
previous projection. Projection is specified by a variational inequality. -/

def potential (b y u : I → R) := dot (b - u) (b - u) - dot (b - y) (b - y)

def Supports (b y v : I → R) : Prop := dot (b - y) (v - y) ≤ 0

theorem pot_init (b y u : I → R) : potential b y u ≤ dot (b - u) (b - u) := by
  exact sub_le_self _ (sum_nonneg fun i _ => mul_self_nonneg _)

theorem pot_end {b y u : I → R} (hu : Supports b y u) : 0 ≤ potential b y u := by
  have h : -(2 : R) * dot (b - y) (u - y) ≤ potential b y u := by
    simp only [potential, dot, mul_sum, ← sum_sub_distrib, Pi.sub_apply]
    refine sum_le_sum fun i _ => ?_
    linarith only [sq_nonneg (u i - y i)]
  exact le_trans (mul_nonneg_of_nonpos_of_nonpos (by simp) hu) h

theorem projection_step_scalar (a b y v g u : R) :
    2*a * (g * (u-y)) ≤
    ((b-u)^2 - (b-y)^2) - ((b+a*g-u)^2 - (b+a*g-v)^2)
       + a^2 * g^2 + 2 * ((b-y) * (v-y)) := by
  linarith only [sq_nonneg (a*g - (v-y))]

theorem projection_step {b y v g b' : I → R} {a : R}
    (hup : ∀ i, b' i = b i + a*g i) (hv : Supports b y v) (u : I → R) :
    2*a * dot g (u-y) ≤ potential b y u - potential b' v u + a^2 * dot g g := by
  suffices h : 2*a * dot g (u-y) ≤ potential b y u - potential b' v u +
                a^2 * dot g g + 2 * dot (b-y) (v-y) by
    unfold Supports at hv
    linarith only [h,hv]
  simp only [potential, dot, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, Pi.sub_apply]
  refine sum_le_sum fun i _ => ?_
  rw [hup i]
  simpa only [sq] using projection_step_scalar a (b i) (y i) (v i) (g i) (u i)

def Trace (N : ℕ) (b y g : ℕ → I → R) (u : I → R) (a : R) : Prop :=
  (∀ t < N, ∀ i, b (t+1) i = b t i + a * g t i) ∧
  (∀ t < N, Supports (b t) (y t) (y (t+1))) ∧ Supports (b N) (y N) u

theorem ftrl {b y g : ℕ → I → R} {u : I → R} {a : R} (ht : Trace N b y g u a) :
    2*a * (∑ t ∈ range N, dot (g t) (u - y t)) ≤
    dot (b 0 - u) (b 0 - u) + a^2 * (∑ t ∈ range N, dot (g t) (g t)) := by
  let φ := fun t => potential (b t) (y t) u
  have h : 2*a * (∑ t ∈ range N, dot (g t) (u - y t)) ≤
      -(∑ t ∈ range N, (φ (t+1) - φ t)) + a^2 * (∑ t ∈ range N, dot (g t) (g t)) := by
    simp only [mul_sum, ← sum_neg_distrib, neg_sub, ← sum_add_distrib]
    exact sum_le_sum fun t h => projection_step (ht.1 t (mem_range.mp h))
      (ht.2.1 t (mem_range.mp h)) u
  rw [sum_range_sub] at h
  change _ ≤ -(potential (b N) (y N) u - potential (b 0) (y 0) u) + _ at h
  linarith only [h,pot_init (b 0) (y 0) u,pot_end ht.2.2]

theorem cube_support {b y v : I → R}
    (hy : ∀ i, y i = min 1 (max 0 (b i))) (hv : Cube v) : Supports b y v := by
  refine sum_nonpos fun i _ => ?_
  simp only [Pi.sub_apply, hy]
  rcases le_total (b i) 0 with h|h
  · rw [max_eq_left h, min_eq_right zero_le_one, sub_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg h (hv i).1
  · rw [max_eq_right h]
    rcases le_total 1 (b i) with h'|h'
    · rw [min_eq_left h']
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h') (sub_nonpos.mpr (hv i).2)
    · rw [min_eq_right h', sub_self, zero_mul]

theorem simplex_support {b y v : I → R} {θ : R}
    (hy : ∀ i, y i = max 0 (b i - θ)) (hprob : Prob y) (hv : Prob v) : Supports b y v := by
  calc
    dot (b-y) (v-y) ≤ ∑ i, θ * (v i - y i) := by
      refine sum_le_sum fun i _ => ?_
      simp only [Pi.sub_apply, hy]
      rcases le_total (b i) θ with h|h
      · rw [max_eq_left (sub_nonpos.mpr h), sub_zero, sub_zero]
        exact mul_le_mul_of_nonneg_right h (hv.1 i)
      · rw [max_eq_right (sub_nonneg.mpr h), sub_sub_cancel]
    _ = 0 := by rw [← mul_sum, sum_sub_distrib, hv.2, hprob.2, sub_self, mul_zero]

/-! Geometric estimates fix the constants for the cube and simplex. -/

theorem prob_cube {p : I → R} (hp : Prob p) : Cube p := by
  intro i
  refine ⟨hp.1 i, ?_⟩
  calc
    p i ≤ ∑ j, p j := single_le_sum (f := p) (fun i _ => hp.1 i) (mem_univ i)
    _ = 1 := hp.2

theorem prob_norm {p : I → R} (hp : Prob p) : dot p p ≤ 1 := by
  exact mix_upper hp fun i => (prob_cube hp i).2

theorem prob_diff {p s : I → R} (hp : Prob p) (hs : Prob s) :
    dot (p-s) (p-s) ≤ 2 := by
  have h : 0 ≤ dot p s := sum_nonneg fun i _ => mul_nonneg (hp.1 i) (hs.1 i)
  rw [sub_left, sub_right, sub_right, swap s p]
  linarith only [h,prob_norm hp,prob_norm hs]

theorem cube_radius {m : ℕ} {u : Fin m → R} (hu : Cube u) :
    dot ((fun _ : Fin m => (1:R)/2) - u) ((fun _ : Fin m => (1:R)/2) - u) ≤ (m:R) / 4 := by
  calc
    _ ≤ ∑ _i : Fin m, (1:R) / 4 := by
      refine sum_le_sum fun i _ => ?_
      simp only [Pi.sub_apply]
      linarith only [mul_nonneg (hu i).1 (sub_nonneg.mpr (hu i).2)]
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem cube_diff {m : ℕ} {z x : Fin m → R} (hz : Cube z) (hx : Cube x) :
    dot (z-x) (z-x) ≤ m := by
  calc
    _ ≤ ∑ _i : Fin m, (1:R) := by
      refine sum_le_sum fun i _ => ?_
      simp only [Pi.sub_apply]
      have l : 0 ≤ 1 - (z i - x i) := by linarith only [(hz i).2,(hx i).1]
      have r : 0 ≤ 1 + (z i - x i) := by linarith only [(hz i).1,(hx i).2]
      linarith only [mul_nonneg l r]
    _ = _ := by simp

theorem sum_cap {f : ℕ → R} {b : R} (h : ∀ t < N, f t ≤ b) :
    (∑ t ∈ range N, f t) ≤ N * b := by
  calc
    _ ≤ ∑ _t ∈ range N, b := sum_le_sum fun t ht => h t (mem_range.mp ht)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

theorem sum_grid {a b : ℕ → R} {d h : R} (h1 : ∀ t < N, a t ≤ b t + h)
    (h2 : ∑ t ∈ range N, b t ≤ d) : ∑ t ∈ range N, a t ≤ d + N * h := by
  have aux := sum_cap (f := fun t => a t - b t) (b := h)
    (fun t ht => sub_le_iff_le_add'.mpr (h1 t ht))
  rw [sum_sub_distrib] at aux
  linarith only [aux,h2]

variable {m : ℕ} {L q : R}

theorem z_exact {b p s y : ℕ → Fin m → R} {u : Fin m → R}
    (hl : 0 < L) (hq : 0 < q) (hn : (N:R) = L^2) (hm : (m:R) ≤ q^2)
    (hp : ∀ t < N, Prob (p t)) (hs : ∀ t < N, Prob (s t)) (hu : Cube u)
    (hb : b 0 = fun _ => 1/2)
    (ht : Trace N b y (fun t => p t - s t) u (q/(2*L))) :
    (∑ t ∈ range N, dot (p t - s t) (u - y t)) ≤ 3*q*L/4 := by
  have hg : (∑ t ∈ range N, dot (p t-s t) (p t-s t)) ≤ N * (2:R) :=
    sum_cap (fun t h => prob_diff (hp t h) (hs t h))
  have h := ftrl ht
  rw [hb] at h
  refine (mul_le_mul_iff_of_pos_left (show 0 < 2*(q/(2*L)) by positivity)).mp ?_
  refine h.trans (le_trans (add_le_add (cube_radius hu)
    (mul_le_mul_of_nonneg_left hg (sq_nonneg _))) ?_)
  rw [hn]
  have hh : (m:R)/4 ≤ q^2/4 := by linarith only [hm]
  refine le_trans (add_le_add_left hh _) ?_
  exact le_of_eq (by field_simp; ring)

theorem s_exact {b z x y : ℕ → Fin m → R} {v : Fin m → R}
    (hl : 0 < L) (hq : 0 < q) (hn : (N:R) = L^2) (hm : (m:R) ≤ q^2)
    (hz : ∀ t < N, Cube (z t)) (hx : ∀ t < N, Cube (x t)) (hv : Prob v)
    (hb : b 0 = 0)
    (ht : Trace N b y (fun t => z t - x t) v (1/(q*L))) :
    (∑ t ∈ range N, dot (v - y t) (z t - x t)) ≤ q*L := by
  have hg : (∑ t ∈ range N, dot (z t-x t) (z t-x t)) ≤ N * q^2 :=
    sum_cap (fun t h => (cube_diff (hz t h) (hx t h)).trans hm)
  have h := ftrl ht
  have hb' : dot (b 0 - v) (b 0 - v) = dot v v := by
    simp only [hb, dot, Pi.sub_apply, Pi.zero_apply, zero_sub,neg_mul_neg]
  rw [hb'] at h
  simp_rw [swap (v - _)]
  refine (mul_le_mul_iff_of_pos_left (show 0 < 2*(1/(q*L)) by positivity)).mp ?_
  refine h.trans (le_trans (add_le_add (prob_norm hv)
    (mul_le_mul_of_nonneg_left hg (sq_nonneg _))) ?_)
  rw [hn]
  exact le_of_eq (by field_simp; ring)

/-! Constructors of the trace hypothesis. Only the auxiliary projection at
time N is needed, with no extra play or extra response. -/

theorem cube_trace {b y g : ℕ → I → R} {u : I → R} {a : R}
    (hup : ∀ t < N, ∀ i, b (t+1) i = b t i + a * g t i)
    (hcl : ∀ t ≤ N, ∀ i, y t i = min 1 (max 0 (b t i))) (hu : Cube u) :
    Trace N b y g u a := by
  refine ⟨hup,?_,cube_support (hcl N le_rfl) hu⟩
  intro t ht
  apply cube_support (hcl t ht.le)
  intro i
  rw [hcl (t+1) ht i]
  exact ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem simplex_trace {b y g : ℕ → I → R} {v : I → R} {a : R}
    (hup : ∀ t < N, ∀ i, b (t+1) i = b t i + a * g t i)
    (hcl : ∀ t ≤ N, ∃ θ, ∀ i, y t i = max 0 (b t i - θ))
    (hy : ∀ t ≤ N, Prob (y t)) (hv : Prob v) : Trace N b y g v a := by
  obtain ⟨_,hl⟩ := hcl N le_rfl
  refine ⟨hup,?_,simplex_support hl (hy N le_rfl) hv⟩
  intro t ht
  obtain ⟨_,hk⟩ := hcl t ht.le
  exact simplex_support hk (hy t ht.le) (hy (t+1) ht)

structure Column (N : ℕ) (L q G : R) (p s z x : ℕ → Fin m → R) (v u : Fin m → R) : Prop where
  width : (m : R) ≤ q^2
  table : ∀ t < N, Prob (p t)
  simplex : ∀ t < N, Prob (s t)
  cube : ∀ t < N, Cube (z t)
  hit : ∀ t < N, Hit (x t)
  rival : Prob v
  choice : Cube u
  exactZ : ∃ b y : ℕ → Fin m → R, b 0 = (fun _ => 1/2) ∧
    Trace N b y (fun t => p t - s t) u (q/(2*L)) ∧ ∀ t < N, RoundZ (z t) (y t) (1/G)
  exactS : ∃ b y : ℕ → Fin m → R, b 0 = 0 ∧
    Trace N b y (fun t => z t - x t) v (1/(q*L)) ∧ ∀ t < N, RoundS (s t) (y t) (z t) (1/G)

theorem by_column {p s z x : ℕ → Fin m → R} {v u : Fin m → R} {G : R}
    (hl : 0 < L) (hq : 0 < q) (hn : (N:R) = L^2)
    (run : Column N L q G p s z x v u) :
    (∑ t ∈ range N, dot (p t - s t) (u - z t)) ≤ 3*q*L/4 + N*(1/G) ∧
    (∑ t ∈ range N, dot (v - s t) (z t - x t)) ≤ q*L + N*(1/G) := by
  obtain ⟨b,y,hb,ht,hr⟩ := run.exactZ
  obtain ⟨f,k,hf,hk,hs⟩ := run.exactS
  constructor
  · have he := z_exact hl hq hn run.width run.table run.simplex run.choice hb ht
    exact sum_grid (fun t h => round_z (run.table t h) (run.simplex t h) (hr t h) u) he
  · have he := s_exact hl hq hn run.width run.cube
      (fun t h => hit_cube (run.hit t h)) run.rival hf hk
    exact sum_grid (fun t h => round_s (hs t h) (run.hit t h) v) he

/-! The weights are column demand divided by total mass. Zero-demand columns
carry no constraints and require no probability distribution. -/

theorem weighted_sum {a b : ℕ → Table R d} {K : R} (hw : Prob w)
    (hj : ∀ j, 0 < w j → (∑ t ∈ range N, dot (a t j) (b t j)) ≤ K) :
    (∑ t ∈ range N, pair w (a t) (b t)) ≤ K := by
  unfold pair
  rw [sum_comm]
  simp_rw [← mul_sum]
  calc
    _ ≤ ∑ j, w j * K := by
      refine sum_le_sum fun j _ => ?_
      rcases (hw.1 j).eq_or_lt with h|h
      · simp only [← h,zero_mul,le_refl]
      · exact mul_le_mul_of_nonneg_left (hj j h) h.le
    _ = _ := by rw [← sum_mul,hw.2,one_mul]

def Plays (N : ℕ) (L q G : R) (w : J → R) (p s z x : ℕ → Table R d)
    (v u : Table R d) : Prop :=
  ∀ j, 0 < w j → Column N L q G (fun t => p t j) (fun t => s t j)
    (fun t => z t j) (fun t => x t j) (v j) (u j)

variable {G : R}

theorem cumulative (hl : 0 < L) (hq : 0 < q) (hn : (N:R) = L^2) (hw : Prob w)
    (run : Plays N L q G w p s z x p₀ x₀) :
    (∑ t ∈ range N, pair w (p t - s t) (x₀ - z t)) ≤ 3*q*L/4 + N*(1/G) ∧
    (∑ t ∈ range N, pair w (p₀ - s t) (z t - x t)) ≤ q*L + N*(1/G) := by
  constructor
  · apply weighted_sum hw
    exact fun j hj => (by_column hl hq hn (run j hj)).1
  · apply weighted_sum hw
    exact fun j hj => (by_column hl hq hn (run j hj)).2

theorem rate (hl : 0 < L) (hg : 0 < G) (hn : (N:R) = L^2) (q : R) :
    ((3*q*L/4 + N*(1/G)) + (q*L + N*(1/G))) / N = 7*q/(4*L) + 2/G := by
  rw [hn]
  field_simp
  ring

theorem projected_gap (hl : 0 < L) (hq : 0 < q) (hg : 0 < G)
    (hn : (N:R) = L^2) (hw : Prob w)
    (run : Plays N L q G w p s z x p₀ x₀)
    (hp : ∀ t < N, c₀ - pair w p₀ (z t) ≤ c t - pair w (p t) (z t))
    (hx : ∀ t < N, pair w (s t) x₀ ≤ pair w (s t) (x t)) :
    avg N (fun t => c₀ - pair w p₀ (x t)) - avg N (fun t => c t - pair w (p t) x₀)
    ≤ 7*q/(4*L) + 2/G := by
  have h := cumulative hl hq hn hw run
  rw [← rate hl hg hn q]
  exact mean_gap hp hx h.1 h.2

/-- End-to-end implication, with no regret bound assumed. The competitor
can be any fixed lottery of feasible actions, in particular an optimum. -/
theorem additive {π : I → R} {y : I → Table R d} {η U V U' V' : R}
    (hl : 0 < L) (hq : 0 < q) (hg : 0 < G) (hn : (N:R) = L^2)
    (hw : Prob w) (hπ : Prob π) (run : Plays N L q G w p s z x p₀ x₀)
    (hp : ∀ t < N, c₀ - pair w p₀ (z t) ≤ c t - pair w (p t) (z t))
    (hx : ∀ t < N, pair w (s t) x₀ ≤ pair w (s t) (x t))
    (hbest : ∀ i, avg N (fun t => c t - pair w (p t) x₀) ≤
                   avg N (fun t => c t - pair w (p t) (y i)))
    (hu : U = avg N (fun t => c₀ - pair w p₀ (x t)))
    (hv : ∀ t < N, (∑ i, π i * (c t - pair w (p t) (y i))) ≤ V)
    (hu' : |U' - U| ≤ η) (hv' : |V' - V| ≤ η) :
    avg N (fun t => c t - pair w (p t) x₀) - η ≤ V' ∧
    U' ≤ U + η ∧ U' - V' ≤ 7*q/(4*L) + 2/G + 2 * η := by
  have h := cumulative hl hq hn hw run
  have hn' : 0 < N := (Nat.cast_pos (α := R)).mp (hn.symm ▸ sq_pos_of_pos hl)
  rw [← rate hl hg hn q]
  exact certificate hn' hπ hp hx h.1 h.2 hbest hu hv hu' hv'

#print axioms sub_left
#print axioms sub_right
#print axioms swap
#print axioms pair_sub_left
#print axioms pair_sub_right
#print axioms avg_mono
#print axioms avg_const
#print axioms avg_sub
#print axioms avg_mix
#print axioms step_identity
#print axioms step_bound
#print axioms bridge
#print axioms mean_gap
#print axioms mix_upper
#print axioms mix_lower
#print axioms signed_lower
#print axioms transfer
#print axioms clipped
#print axioms certificate
#print axioms hit_mass
#print axioms hit_cube
#print axioms round_z
#print axioms round_s
#print axioms grid_loss
#print axioms best_shift
#print axioms pot_init
#print axioms pot_end
#print axioms projection_step_scalar
#print axioms projection_step
#print axioms ftrl
#print axioms cube_support
#print axioms simplex_support
#print axioms prob_cube
#print axioms prob_norm
#print axioms prob_diff
#print axioms cube_radius
#print axioms cube_diff
#print axioms sum_cap
#print axioms sum_grid
#print axioms z_exact
#print axioms s_exact
#print axioms cube_trace
#print axioms simplex_trace
#print axioms by_column
#print axioms weighted_sum
#print axioms cumulative
#print axioms rate
#print axioms projected_gap
#print axioms additive

end SaddleBridge
end
