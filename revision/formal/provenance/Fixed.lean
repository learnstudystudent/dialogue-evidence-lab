import FieldCriterion
namespace Provenance
open FieldEffect

abbrev Table (V K : Type) := V → Option K

/-- One known nominal affine system. The two candidate tables do not
    change the original coefficients or the unassigned baseline. -/
structure DAG (V K : Type) [Lean.Grind.Field K] where
  nodes : List V
  nd : nodes.Nodup
  cover : ∀ i, i ∈ nodes
  rank : V → Nat
  A : Edges V K
  forward : Acyclic A rank
  b : V → K

variable {V K : Type} [Lean.Grind.Field K]

/-- An absent future assignment leaves the current rule in force.
    There is no operation that releases a previous fixed binding. -/
def rule (p f : Table V K) (j : V) (original : K) :=
  (f j).getD ((p j).getD original)

def term (D : DAG V K) (x : V → K) (j i : V) := (x i - D.b i) * D.A i j

def original (D : DAG V K) (x : V → K) (j : V) :=
  D.b j + total D.nodes (term D x j)

def Solves (D : DAG V K) (p f : Table V K) (x : V → K) :=
  ∀ j, x j = rule p f j (original D x j)

open Classical in
noncomputable def value (D : DAG V K) (p f : Table V K) (j : V) : K :=
  rule p f j (D.b j + total D.nodes (fun i =>
    if _h : D.A i j ≠ 0 then (value D p f i - D.b i) * D.A i j else 0))
termination_by D.rank j
decreasing_by exact D.forward _h

variable {D : DAG V K} {p q f g : Table V K} {i j : V} {u v : V → K}

theorem solution (D : DAG V K) (p f : Table V K) : Solves D p f (value D p f) := by
  intro j
  conv => lhs; rw [value]
  apply congrArg (rule p f j)
  apply congrArg (D.b j + ·)
  apply total_eq
  intro i _
  unfold term
  split
  · rfl
  · next no => rw [Classical.byContradiction no,Lean.Grind.Semiring.mul_zero]

theorem original_congr {x y : V → K}
    (parents : ∀ i, D.A i j ≠ 0 → x i = y i) : original D x j = original D y j := by
  unfold original
  apply congrArg (D.b j + ·)
  apply total_eq
  intro i _
  unfold term
  by_cases z : D.A i j = 0
  · simp only [z,Lean.Grind.Semiring.mul_zero]
  · rw [parents i z]

theorem unique {x : V → K} (eq : Solves D p f x) : x = value D p f := by
  funext j
  induction j using (measure D.rank).wf.induction with
  | h j ih =>
    rw [eq j,solution D p f j]
    exact congrArg _ (original_congr (fun i ne => ih i (D.forward ne)))

theorem imposed {a : K} (pin : f j = some a) : value D p f j = a := by
  rw [solution D p f j]
  simp [rule,pin]

theorem fixed {a : K} (free : f j = none) (pin : p j = some a) : value D p f j = a := by
  rw [solution D p f j]
  simp [rule,free,pin]

theorem native (free : f j = none) (base : p j = none) :
    value D p f j = original D (value D p f) j := by
  rw [solution D p f j]
  simp [rule,free,base]

/-- Later changes, including changes at distinct tied ranks, cannot
    affect the current value if its own assignment remains untouched. -/
theorem unchanged (atJ : f j = g j) (earlier : ∀ a, D.rank a < D.rank j → f a = g a) :
    value D p f j = value D p g j := by
  induction j using (measure D.rank).wf.induction with
  | h j ih =>
    have eq : original D (value D p f) j = original D (value D p g) j := by
      apply original_congr
      intro i ne
      have lt := D.forward ne
      exact ih i lt (earlier i lt) (fun a h => earlier a (Nat.lt_trans h lt))
    rw [solution D p f j,solution D p g j,eq]
    simp only [rule,atJ]

def Root (D : DAG V K) (j : V) := ∀ i, D.A i j = 0
def effective (D : DAG V K) (p : Table V K) (j : V) := (p j).getD (D.b j)

theorem root_value (root : Root D j) (free : f j = none) :
    value D p f j = effective D p j := by
  have z : total D.nodes (term D (value D p f) j) = 0 := by
    apply total_zero
    intro i _
    simp only [term,root i,Lean.Grind.Semiring.mul_zero]
  rw [solution D p f j]
  simp [rule,free,original,z,effective,Lean.Grind.Semiring.add_zero]

def Levels (u v : V → K) (f : Table V K) :=
  ∀ i a, f i = some a → a = u i ∨ a = v i

def SameAt (D : DAG V K) (u v : V → K) (p q : Table V K) (j : V) :=
  ∀ f, Levels u v f → value D p f j = value D q f j

omit [Lean.Grind.Field K] in
theorem vacant (u v : V → K) : Levels u v (fun _ => none) := by
  intro i x h
  contradiction

#print axioms solution
#print axioms unique
#print axioms unchanged
end Provenance
