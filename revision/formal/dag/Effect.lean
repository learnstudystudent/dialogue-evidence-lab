import Std

namespace Effect

abbrev Edges (V : Type) := V → V → Rat

variable {V : Type}

def Acyclic (B : Edges V) (r : V → Nat) : Prop :=
  ∀ ⦃i j⦄, B i j ≠ 0 → r i < r j

def Visible (B : Edges V) (T : V → Prop) : Nat → V → Prop
  | 0, _ => False
  | k+1, j => T j ∨ ∃ y, B j y ≠ 0 ∧ Visible B T k y

def Same (B C : Edges V) (T : V → Prop) (k : Nat) : Prop :=
  (∀ j, Visible B T k j ↔ Visible C T k j) ∧
  (∀ j, Visible B T k j → ∀ i, B i j = C i j)

def cut (B : Edges V) : List V → Edges V
  | [] => B
  | a :: l => fun i j => cut B l i j - cut B l i a * cut B l a j

def Tests (B C : Edges V) (T : V → Prop) (k : Nat) : Prop :=
  ∀ (l : List V) (i t : V), T t → l.length < k → l.Nodup →
    i ∉ l → t ∉ l → i ≠ t → cut B l i t = cut C l i t

end Effect
