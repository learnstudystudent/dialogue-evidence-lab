import Sound
import Mathlib.Basic.Real.Basic

namespace Confirm.RealConfirm
open FieldEffect Marked
variable {E V T : Type} [DecidableEq V] {D : Marked.System V E ℝ}
variable {p : E → Bool} {F : List E → Prop} {target : T → V}
variable {x z : List E → V → ℝ} {c : V → Rat} {R : Receipt V E}

theorem sound (closed : Closed F) (h : D.Runs p F x z)
    (proof : Accepted D p F target x z c R) :
    Optimal D.site p F target x z c R.fields ∧
    total R.fields c = R.cost ∧
    ∀ B, Allowed D.site p B → Sufficient D.site p F target x z B → R.cost ≤ total B c :=
  Confirm.sound closed h proof

theorem independent_sound (proof : Accepted D p D.Ordered target D.state
    (fun s => D.state (shared p s)) c R) :
    Optimal D.site p D.Ordered target D.state (fun s => D.state (shared p s)) c R.fields ∧
    total R.fields c = R.cost :=
  Confirm.independent_sound proof

#print axioms sound
#print axioms independent_sound
end Confirm.RealConfirm
