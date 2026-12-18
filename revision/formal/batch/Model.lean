import Std

namespace Batch
abbrev V := Fin

structure Edge (m : Nat) where
  i : Fin m
  j : Fin m
  lt : i.val < j.val
deriving DecidableEq

inductive Point (m : Nat) where
  | single (i : Fin m)
  | pair (e : Edge m)
deriving DecidableEq

/-- No restrictions on either assigned value. The two indices are canonical. -/
inductive Probe (m : Nat) (K : Type) where
  | single (i : Fin m) (x : K)
  | pair (e : Edge m) (x y : K)

structure Model (m : Nat) (K : Type) where
  a : Fin m → K
  w : Edge m → K × K

variable {m : Nat} {K : Type}

def key : Probe m K → Point m
  | .single i _ => .single i
  | .pair e _ _ => .pair e

/-- An injective rank represents a total order. -/
def Total (r : Fin m → Nat) : Prop := ∀ ⦃i j⦄, r i = r j → i = j

variable [Lean.Grind.Field K]

def Consistent (r : Fin m → Nat) (M : Model m K) : Prop :=
  ∀ e, ((M.w e).1 ≠ 0 → r e.i < r e.j ∧ M.a e.j ≠ 0) ∧
       ((M.w e).2 ≠ 0 → r e.j < r e.i ∧ M.a e.i ≠ 0)

def Valid (M : Model m K) := ∃ r, Total r ∧ Consistent r M

def answer (M : Model m K) : Probe m K → K
  | .single i x => M.a i * x
  | .pair e x y => M.a e.i * x + M.a e.j * y - ((M.w e).1 * x + (M.w e).2 * y)

abbrev Batch (m : Nat) (K : Type) := List (Probe m K)

def Agree (L : Batch m K) (M N : Model m K) := ∀ q ∈ L, answer M q = answer N q

theorem map_eq {L : Batch m K} {M N : Model m K} (h : Agree L M N) :
    L.map (answer M) = L.map (answer N) := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    rw [List.map_cons,List.map_cons,h q List.mem_cons_self,
        ih (fun x m => h x (List.mem_cons_of_mem _ m))]

/-- A deterministic second batch sees exactly the vector of first responses.
    Its length, indices and arbitrary coefficient values can all change. -/
structure Policy (m : Nat) (K : Type) where
  first : Batch m K
  second : List K → Batch m K

def probes (P : Policy m K) (M : Model m K) :=
  P.first ++ P.second (P.first.map (answer M))

def Correct (P : Policy m K) :=
  ∀ M N, Valid M → Valid N → Agree (probes P M) M N → answer M = answer N

def Affordable (P : Policy m K) (d : Nat) :=
  ∀ M, Valid M → (probes P M).length ≤ d

def Feasible (m : Nat) (K : Type) [Lean.Grind.Field K] (d : Nat) :=
  ∃ P : Policy m K, Correct P ∧ Affordable P d

theorem recover_a {M N : Model m K} (eq : answer M = answer N) (i : Fin m) :
    M.a i = N.a i := by
  have c := congrFun eq (.single i 1)
  simp only [answer] at c
  grind

theorem recover_w {M N : Model m K} (eq : answer M = answer N) (e : Edge m) :
    M.w e = N.w e := by
  have c := congrFun eq (.pair e 1 0)
  have d := congrFun eq (.pair e 0 1)
  have i := recover_a eq e.i
  have j := recover_a eq e.j
  simp only [answer] at c d
  apply Prod.ext <;> grind

theorem neq_one : (1 : K) ≠ 0 := Ne.symm Lean.Grind.Field.zero_ne_one

/-- A pair's tested vectors have rank below two iff there is a nonzero
    linear form killing them all. We write it as ax - by to simplify switching. -/
def Kernel (L : Batch m K) (e : Edge m) (a b : K) :=
  ∀ x y, Probe.pair e x y ∈ L → a * x = b * y

def RankTwo (L : Batch m K) (e : Edge m) :=
  ∀ a b, Kernel L e a b → a = 0 ∧ b = 0

def Covered (L : Batch m K) (i : Fin m) :=
  ∃ x, x ≠ 0 ∧ Probe.single i x ∈ L

end Batch
