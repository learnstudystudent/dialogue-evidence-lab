import Packing

namespace Confirm
open FieldEffect Marked
variable {E V K T : Type} [Lean.Grind.Field K] [DecidableEq V]

/-- Declarative certificate conditions, independent of how the fields or
    tests were found. Both equalities check the advertised price. -/
structure Accepted (D : Marked.System V E K) (p : E → Bool) (F : List E → Prop)
    (target : T → V) (x z : List E → V → K) (c : V → Rat) (R : Receipt V E) : Prop where
  allowed : Allowed D.site p R.fields
  price : total R.fields c = R.cost
  cut : Cuts D p F target R.fields
  tests : RealTests F target x z R.packing
  cap : Within D.site p c R.packing
  tight : total R.packing Challenge.amount = R.cost

variable {D : Marked.System V E K} {p : E → Bool} {F : List E → Prop}
variable {target : T → V} {x z : List E → V → K} {c : V → Rat} {R : Receipt V E}

theorem sound (closed : Closed F) (h : D.Runs p F x z)
    (proof : Accepted D p F target x z c R) :
    Optimal D.site p F target x z c R.fields ∧
    total R.fields c = R.cost ∧
    ∀ B, Allowed D.site p B → Sufficient D.site p F target x z B → R.cost ≤ total B c := by
  have safe := (sufficient_iff target closed h R.fields).mpr proof.cut
  have best := optimal proof.tests proof.cap proof.allowed safe
    (proof.price.trans proof.tight.symm)
  refine ⟨best,proof.price,?_⟩
  intro B legal ok
  rw [←proof.tight]
  exact lower proof.tests proof.cap legal ok

theorem independent_sound (proof : Accepted D p D.Ordered target D.state
    (fun s => D.state (shared p s)) c R) :
    Optimal D.site p D.Ordered target D.state (fun s => D.state (shared p s)) c R.fields ∧
    total R.fields c = R.cost :=
  let result := sound (independent D) (D.state_runs p D.Ordered (fun _ o => o)) proof
  ⟨result.1,result.2.1⟩

#print axioms sound
#print axioms independent_sound
end Confirm
