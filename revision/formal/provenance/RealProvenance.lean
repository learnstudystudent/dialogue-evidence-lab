import Propagation
import Mathlib.Basic.Real.Basic

namespace Provenance.RealProvenance
variable {V : Type} (D : DAG V ℝ) (T : V → Prop) (p q : Table V ℝ)

theorem two_level_iff (u v : V → ℝ) (sep : ∀ i, u i ≠ v i) :
    TwoLevels D T u v p q ↔ Matches D T p q :=
  Provenance.two_level_iff sep

theorem all_iff : All D T p q ↔ Matches D T p q :=
  Provenance.all_iff

#print axioms two_level_iff
#print axioms all_iff
end Provenance.RealProvenance
