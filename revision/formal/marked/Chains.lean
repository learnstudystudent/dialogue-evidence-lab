import Subsets

namespace Marked
open List
variable {E K T : Type} [Lean.Grind.Field K]

theorem zeta_add (f g : List E → K) (s : List E) :
    zeta (fun u => f u + g u) s = zeta f s + zeta g s := by
  induction s generalizing f g with
  | nil => rfl
  | cons e s ih =>
    simp only [zeta,ih f g,ih (fun u => f (e::u)) (fun u => g (e::u))]
    grind

theorem zeta_mul (f : List E → K) (a : K) (s : List E) :
    zeta (fun u => f u * a) s = zeta f s * a := by
  induction s generalizing f with
  | nil => rfl
  | cons e s ih =>
    simp only [zeta,ih f,ih (fun u => f (e::u))]
    grind

def start (a : K) : List E → K
  | [] => a
  | _::_ => 0

theorem zeta_start (a : K) (s : List E) : zeta (start a) s = a := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    rw [zeta,ih,zeta_zero (f := (fun u => start a (e::u))) (fun _ _ => rfl)]
    grind

/-- Events are stored in reverse topological order, so the head is the
    newest event. Recursion replaces the terminal factor h by W(.,e). -/
def chain (r : E → K) (W : E → E → K) (h : E → K) : List E → K
  | [] => 0
  | e::s => (start (r e) s + chain r W (fun f => W f e) s) * h e

/-- Scalar recurrence. The multiplier of h e is d_e computed from the
    earlier events s. -/
def eval (r : E → K) (W : E → E → K) (h : E → K) : List E → K
  | [] => 0
  | e::s => eval r W h s + (r e + eval r W (fun f => W f e) s) * h e

variable (r : E → K) (W : E → E → K) (h : E → K)

theorem chain_single (e : E) : chain r W h [e] = r e * h e := by
  simp only [chain,start]
  grind

theorem chain_cons (e f : E) (s : List E) :
    chain r W h (e::f::s) = chain r W (fun i => W i e) (f::s) * h e := by
  rw [chain,start]
  grind

theorem expansion (s : List E) : eval r W h s = zeta (chain r W h) s := by
  induction s generalizing h with
  | nil => rfl
  | cons e s ih =>
    rw [eval,zeta,ih,ih (fun f => W f e)]
    simp only [chain]
    rw [zeta_mul,zeta_add,zeta_start]

variable (p : E → Bool)

def shared (p : E → Bool) (s : List E) := s.filter fun e => !(p e)

def common (p : E → Bool) (f : List E → K) (s : List E) :=
  if s.any p then 0 else f s

def marked (p : E → Bool) (f : List E → K) (s : List E) :=
  if s.any p then f s else 0

theorem only_shared (f : List E → K) (s : List E) :
    zeta f (shared p s) = zeta (common p f) s := by
  induction s generalizing f with
  | nil => rfl
  | cons e s ih =>
    have drop (t : List E) (he : p e = true) : common p f (e::t) = 0 := by
      simp [common,he]
    cases he : p e with
    | true =>
      simp only [shared] at *
      simp only [filter_cons,he,Bool.not_true, Bool.false_eq_true,ite_false,
                 zeta,drop _ he,ih]
      rw [zeta_zero (fun _ _ => rfl)]
      grind
    | false =>
      have keep : (fun u => common p f (e::u)) = common p (fun u => f (e::u)) := by
        funext u
        simp [common,he]
      simp only [shared] at *
      simp only [filter_cons,he,Bool.not_false,ite_true,zeta,keep,ih]

theorem split_marked (f : List E → K) (s : List E) :
    zeta f s = zeta (marked p f) s + zeta (common p f) s := by
  have eq : (fun u => marked p f u + common p f u) = f := by
    funext u
    unfold marked common
    split <;> grind
  rw [←zeta_add,eq]

theorem difference (s : List E) :
    eval r W h s - eval r W h (shared p s) = zeta (marked p (chain r W h)) s := by
  rw [expansion,expansion,only_shared,split_marked p (chain r W h) s]
  grind

/-- Nonzero factors, expressed directly without any summation. The mark
    can lie anywhere in the sequence. -/
def Live (r : E → K) (W : E → E → K) (h : E → K) : List E → Prop
  | [] => False
  | [e] => r e ≠ 0 ∧ h e ≠ 0
  | e::f::s => Live r W (fun i => W i e) (f::s) ∧ h e ≠ 0

private theorem product (a b : K) : a * b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · intro nz
    exact ⟨fun z => nz (by simp only [z,Lean.Grind.Semiring.zero_mul]),
           fun z => nz (by simp only [z,Lean.Grind.Semiring.mul_zero])⟩
  · rintro ⟨ha,hb⟩ eq
    have inv := Lean.Grind.Field.mul_inv_cancel ha
    grind

theorem chain_live (s : List E) : chain r W h s ≠ 0 ↔ Live r W h s := by
  induction s generalizing h with
  | nil => simp [chain,Live]
  | cons e s ih =>
    cases s with
    | nil => rw [chain_single,Live,product]
    | cons f s => rw [chain_cons,Live,product,ih]

theorem marked_live (s : List E) :
    marked p (chain r W h) s ≠ 0 ↔ s.any p = true ∧ Live r W h s := by
  cases he : s.any p <;> simp [marked,he,chain_live]

#print axioms difference
#print axioms marked_live
end Marked
