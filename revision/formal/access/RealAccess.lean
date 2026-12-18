import Mandatory
import Mathlib.Basic.Real.Basic

namespace Access.RealAccess
open Confirm
variable {E V T : Type} [DecidableEq V]
variable {D : Marked.System V E ℝ} {p : E → Bool} {target : T → V} {k : Nat}

theorem path_iff (access : Local D p target k) (A : List V) :
    Harmful D p target k A ↔ Missed D p target k A ∨ Residual D p target k A :=
  Access.path_iff access A

theorem discrepancy_iff (access : Local D p target k) (A : List V) :
    Discrepancy D p target k A ↔ Missed D p target k A ∨ Residual D p target k A :=
  Access.discrepancy_iff access A

theorem cut_iff (access : Local D p target k) (A : List V) :
    Enough D p target k A ↔
      (∀ j, Forced D p target k j → j ∈ A) ∧ ¬ Residual D p target k A :=
  Access.cut_iff access A

theorem full_cut (access : Full D p) (A : List V) :
    Enough D p target k A ↔
      (∀ j, Forced D p target k j → j ∈ A) ∧ ¬ Residual D p target k A :=
  Access.full_cut access A

theorem pins_cut (access : Pins01 D p) (A : List V) :
    Enough D p target k A ↔
      (∀ j, Forced D p target k j → j ∈ A) ∧ ¬ Residual D p target k A :=
  Access.pins_cut access A

theorem mandatory_iff (access : Local D p target k) (j : V) :
    Forced D p target k j ↔
      ∀ A, Allowed D.site p A → Enough D p target k A → j ∈ A :=
  Access.mandatory_iff access j

#print axioms path_iff
#print axioms discrepancy_iff
#print axioms cut_iff
#print axioms full_cut
#print axioms pins_cut
#print axioms mandatory_iff
end Access.RealAccess
