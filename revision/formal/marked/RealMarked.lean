import Enumeration
import Mathlib.Basic.Real.Basic

namespace Marked.RealMarked
open FieldEffect
variable {E V T : Type} [DecidableEq V] {D : System V E ℝ}
variable {p : E → Bool} {F : List E → Prop} (target : T → V)
variable {x z : List E → V → ℝ}

theorem explicit_sum {s : List E} (o : D.Ordered s)
    {a b : V → ℝ} (ha : D.Affine s a) (hb : D.Affine (shared p s) b) (t : V) :
    a t - b t = total (parts s) (marked p (chain D.r D.W (D.terminal t))) :=
  D.explicit_sum o p ha hb t

theorem distinguish_iff (closed : Closed F) (h : D.Runs p F x z) :
    (∃ s, Changes F target x z s) ↔ ∃ s, D.Certificate p F target s :=
  System.distinguish_iff target closed h

theorem minimal_certificate (closed : Closed F) (h : D.Runs p F x z) (s : List E) :
    InclusionMinimal (Changes F target x z) s ↔
      InclusionMinimal (D.Certificate p F target) s :=
  System.minimal_certificate target closed h s

theorem certificate_value (closed : Closed F) (h : D.Runs p F x z) {s : List E}
    (m : InclusionMinimal (D.Certificate p F target) s) (t : T) :
    x s (target t) - z s (target t) = chain D.r D.W (D.terminal (target t)) s :=
  System.certificate_value target closed h m t

theorem budget_iff (closed : Closed F) (h : D.Runs p F x z)
    (B : List E → Prop) (down : Closed B) :
    (∃ s, Changes F target x z s ∧ B s) ↔
     ∃ s, D.Certificate p F target s ∧ B s :=
  System.budget_iff target closed h B down

#print axioms explicit_sum
#print axioms distinguish_iff
#print axioms minimal_certificate
#print axioms certificate_value
#print axioms budget_iff
end Marked.RealMarked
