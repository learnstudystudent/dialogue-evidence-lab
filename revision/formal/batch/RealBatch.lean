import TwoBatch
import Mathlib.Basic.Real.Basic

namespace Batch.RealBatch
open Structural

theorem two_batch_lower {m d : Nat} {P : Plan m ℝ} (ok : Solves P) (size : Budget P d) :
    m^2 ≤ d :=
  Structural.two_batch_lower ok size

theorem one_batch_upper (m : Nat) :
    Solves (once m ℝ) ∧ (∀ a, (once m ℝ).second a = []) ∧
    ∀ f, (tests (once m ℝ) f).length = m^2 :=
  ⟨one_batch_correct m ℝ,fun _ => rfl,one_batch_cost⟩

theorem exact_two_batches (m d : Nat) :
    Possible m ℝ d ↔ m^2 ≤ d :=
  Structural.exact_two_batches m ℝ d

#print axioms two_batch_lower
#print axioms one_batch_upper
#print axioms exact_two_batches
end Batch.RealBatch
