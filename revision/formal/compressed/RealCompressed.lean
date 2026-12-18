import BudgetCut
import Mathlib.Basic.Real.Basic

namespace Compressed.RealCompressed
open Confirm
variable {E V T : Type} [DecidableEq V]
variable (D : Marked.System V E ℝ) (p : E → Bool) (target : T → V)
variable (k : Nat) (A : List V)

theorem compressed_iff :
    Access.Discrepancy D p target k A ↔ Feasible (compressed D p target) (Active D p A) k :=
  original_iff

theorem private_cut (h : PrivateActivation D p) :
    let G := compressed D p target
    let X := Active D p A
    Access.Enough D p target k A ↔ ¬ Miss G X k ∧ ¬ Uncut G X k :=
  Compressed.private_cut h target k A

theorem mandatory (j : V) (pr : PrivateField D.site p j) :
    Forced (compressed D p target) k (j,true) ↔
      ∀ B, Allowed D.site p B → Access.Enough D p target k B → j ∈ B :=
  Compressed.mandatory D p target k j pr

theorem xi_cut :
    let G := compressed D p target
    let U := Priv D p
    let P := Free G U k
    let C := MinimumXi G P k
    let deleted := fun i : Role V => i.1 ∈ A
    let R := Relays P C deleted
    let X := Ordinary P C
    let H := shortest (contract G R)
    let W := Free H X k
    Access.Enough D p target k A ↔
      ¬ Miss G (Left U deleted) k ∧ ¬ Feasible G R k ∧
      ¬ Miss H (Left X deleted) k ∧ ¬ OpenPath H W (Left W deleted) k :=
  Compressed.xi_cut D p target k A

#print axioms compressed_iff
#print axioms private_cut
#print axioms mandatory
#print axioms xi_cut
end Compressed.RealCompressed
