import DirectAffine
import Mathlib.Basic.Real.Basic
open FieldEffect
namespace AffineAudit.RealCase
variable {n : Nat} {A D : Edges (Fin n) ℝ} {r s : Fin n → Nat}
    {b c u v : Fin n → ℝ} {T : Fin n → Prop} {F : List (Fin n) → Prop}

theorem any_budget (h : Acyclic A r) (g : Acyclic D s) (hf : Down F) :
    Admits F (Witness (List.finRange n) A D b c T) ↔
    Admits F (Cert (induced A r h (List.finRange n))
      (induced D s g (List.finRange n)) b c T) :=
  direct_policy _ h g hf

theorem two_levels (h : Acyclic A r) (g : Acyclic D s) (hf : Down F)
    (ne : ∀ i, u i ≠ v i) :
    Admits F (Witness (List.finRange n) A D b c T) ↔
    Admits F (Binary (induced A r h (List.finRange n))
      (induced D s g (List.finRange n)) b c u v T) :=
  direct_two_level _ h g hf ne

#print axioms any_budget
#print axioms two_levels
end AffineAudit.RealCase
