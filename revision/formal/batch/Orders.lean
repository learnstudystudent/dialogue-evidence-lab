import Model
namespace Batch
variable {m : Nat}

def src (i a : Fin m) : Nat := if a = i then 0 else a.val+1

theorem src_total (i : Fin m) : Total (src i) := by
  intro x y eq
  simp only [src] at eq
  split at eq <;> split at eq <;> omega

theorem src_less (i a : Fin m) (ne : a ≠ i) : src i i < src i a := by
  simp [src,ne]

def lead (i j a : Fin m) : Nat := if a = i then 0 else if a = j then 1 else a.val+2

theorem lead_total (i j : Fin m) : Total (lead i j) := by
  intro x y eq
  simp only [lead] at eq
  split at eq <;> split at eq <;> repeat' first | split at eq | omega

theorem left_first (e : Edge m) : lead e.i e.j e.i < lead e.i e.j e.j := by
  have ne : e.j ≠ e.i := by have := e.lt; omega
  simp [lead,ne]

theorem right_first (e : Edge m) : lead e.j e.i e.j < lead e.j e.i e.i := by
  have ne : e.i ≠ e.j := by have := e.lt; omega
  simp [lead,ne]

theorem same_order {e g : Edge m} (ne : g ≠ e) :
    lead e.i e.j g.i < lead e.i e.j g.j ↔ lead e.j e.i g.i < lead e.j e.i g.j := by
  have diff : g.i ≠ e.i ∨ g.j ≠ e.j := by
    cases g; cases e
    simp at ne ⊢
    grind
  have := e.lt
  have := g.lt
  unfold lead
  split <;> split <;> repeat' first | split | omega

end Batch
