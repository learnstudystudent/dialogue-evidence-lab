import FieldWidth
import Mathlib.Basic.Real.Basic

/- Optional concrete real instantiation, using Mathlib 4.36.0. -/
namespace RealDAG
open FieldEffect

theorem real_criterion {n k : Nat} {A D : Edges (Fin n) ℝ}
    {r s : Fin n → Nat} {T : Fin n → Prop}
    (h : Acyclic A r) (g : Acyclic D s) :
    DirectAgreement (List.finRange n) A D T k ↔
    Same (induced A r h (List.finRange n)) (induced D s g (List.finRange n)) T k :=
  structural_criterion (List.finRange n) h g

theorem real_width {n t k : Nat} (hn : 2 ≤ n) (ht : 1 ≤ t) (le : t ≤ n) :
    FieldWidth.DirectUniversal ℝ n t k ↔ min (n-1) (n-t+1) ≤ k :=
  FieldWidth.exact_direct_width ℝ hn ht le

#print axioms real_criterion
#print axioms real_width

end RealDAG
