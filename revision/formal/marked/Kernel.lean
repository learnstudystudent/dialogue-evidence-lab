import Chains
import FieldCriterion

namespace Marked
open FieldEffect

variable {E V K : Type} [Lean.Grind.Field K]

/-- Recording d_e for each event makes the scalar recurrence and the
    response sum use the same d_e values for every terminal vector. -/
def increments (r : E → K) (W : E → E → K) : List E → List (E × K)
  | [] => []
  | e::s => (e, r e + eval r W (fun i => W i e) s) :: increments r W s

theorem eval_sum (r : E → K) (W : E → E → K) (h : E → K) (s : List E) :
    eval r W h s = total (increments r W s) (fun p => p.2 * h p.1) := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    simp only [eval,increments,total,ih]
    grind

theorem increments_cons (r : E → K) (W : E → E → K) (e : E) (s : List E) :
    increments r W (e::s) =
      (e,r e + total (increments r W s) (fun p => p.2 * W p.1 e)) :: increments r W s := by
  rw [increments,eval_sum]

/-- b is the unedited state. r e is the residual (the edited value at b
    minus the unedited value there), not an uncentered intercept. -/
structure System (V E K : Type) [Lean.Grind.Field K] where
  nodes : List V
  nd : nodes.Nodup
  cover : ∀ i, i ∈ nodes
  b : V → K
  rank : V → Nat
  A : Edges V K
  ac : Acyclic A rank
  site : E → V
  replace : E → V → K
  forward : ∀ e i, replace e i ≠ 0 → rank i < rank (site e)
  r : E → K

namespace System
variable [DecidableEq V] (D : System V E K)
noncomputable section

def B := induced D.A D.rank D.ac D.nodes

/-- Nominal total effects, including the identity on the diagonal. -/
def H (i j : V) : K := pulse i j + D.B i j

def col (j : V) (i : V) := D.A i j

def dot (y c : V → K) := total D.nodes (fun i => y i * c i)

def W (f e : E) :=
  D.dot (D.H (D.site f)) (fun i => D.replace e i - D.A i (D.site e))

def terminal (t : V) (e : E) := D.H (D.site e) t

def y (s : List E) (t : V) := eval D.r D.W (D.terminal t) s

def d (e : E) (s : List E) := D.r e + eval D.r D.W (fun f => D.W f e) s

/-- Reverse topological order. Equal sites cannot occur twice. -/
def Ordered (s : List E) :=
  s.Pairwise (fun e f => D.rank (D.site f) < D.rank (D.site e))

theorem diag (i : V) : D.H i i = 1 := by
  have z : D.B i i = 0 :=
    back_zero (induced_acyclic D.ac D.nodes) (Nat.le_refl _)
  simp only [H,pulse,ite_true,z]
  grind

theorem earlier {i j : V} (lt : D.rank j < D.rank i) : D.H i j = 0 := by
  have z : D.B i j = 0 :=
    back_zero (induced_acyclic D.ac D.nodes) (Nat.le_of_lt lt)
  have ne : i ≠ j := fun e => (Nat.ne_of_lt lt) (congrArg D.rank e.symm)
  simp only [H,pulse,ite_eq_right ne,z]
  grind

theorem nominal {i j : V} (ne : i ≠ j) : D.H i j = D.dot (D.H i) (D.col j) := by
  have ok : D.B i j = D.dot (D.H i) (D.col j) := induced_eq D.ac D.nodes i j
  rw [H,pulse,ite_eq_right ne,ok]
  grind

theorem no_dot {j k : V} (c : V → K) (early : ∀ i, c i ≠ 0 → D.rank i < D.rank j)
    (le : D.rank j ≤ D.rank k) : D.dot (D.H k) c = 0 := by
  apply total_zero
  intro i _
  by_cases z : c i = 0
  · rw [z,Lean.Grind.Semiring.mul_zero]
  · rw [D.earlier (Nat.lt_of_lt_of_le (early i z) le),Lean.Grind.Semiring.zero_mul]

theorem W_forward : Acyclic D.W (fun e => D.rank (D.site e)) := by
  intro f e nz
  apply Classical.byContradiction
  intro no
  apply nz
  apply D.no_dot _ _ (Nat.le_of_not_lt no)
  intro i ne
  by_cases z : D.replace e i = 0
  · have a : D.A i (D.site e) ≠ 0 := by intro c; apply ne; rw [z,c]; grind
    exact D.ac a
  · exact D.forward e i z

theorem update (e : E) (s : List E) (i : V) :
    D.y (e::s) i = D.y s i + D.d e s * D.H (D.site e) i := rfl

theorem dot_update (e : E) (s : List E) (c : V → K) :
    D.dot (D.y (e::s)) c =
      D.dot (D.y s) c + D.d e s * D.dot (D.H (D.site e)) c := by
  unfold dot
  rw [←total_mul_left,←total_add]
  apply total_eq
  intro i _
  rw [D.update]
  grind

theorem dot_eval (s : List E) (c : V → K) :
    D.dot (D.y s) c = eval D.r D.W (fun e => D.dot (D.H (D.site e)) c) s := by
  induction s with
  | nil =>
    rw [eval]
    apply total_zero
    intro i _
    exact Lean.Grind.Semiring.zero_mul _
  | cons e s ih =>
    rw [D.dot_update,ih,eval]
    rfl

theorem residual (e : E) (s : List E) :
    D.d e s = D.r e + (D.dot (D.y s) (D.replace e) - D.dot (D.y s) (D.col (D.site e))) := by
  have diff : D.dot (D.y s) (fun i => D.replace e i - D.A i (D.site e)) +
      D.dot (D.y s) (D.col (D.site e)) = D.dot (D.y s) (D.replace e) := by
    unfold dot
    rw [←total_add]
    apply total_eq
    intro i _
    unfold col
    grind
  rw [D.dot_eval] at diff
  unfold d W at *
  grind

#print axioms W_forward
#print axioms residual
end
end System
#print axioms eval_sum
#print axioms increments_cons
end Marked
