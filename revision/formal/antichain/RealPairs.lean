import RoleCut
import Mathlib.Basic.Real.Basic

namespace Compressed.RealPairs
variable {E V T : Type} [DecidableEq V]
variable (D : Marked.System V E ℝ) (p : E → Bool) (target : T → V) (k : Nat)

theorem antichain_cut (C : Role V → Prop)
    (anti : Antichain (compressed D p target)
      (Free (compressed D p target) (Priv D p) k) k C) (A : List V) :
    Access.Enough D p target k A ↔
    ¬ Reject (compressed D p target) (Priv D p) C (fun v => v.1 ∈ A) k :=
  Compressed.antichain_cut D p target k C anti A

theorem pair_cut (B : Role V → Prop)
    (cover : PairCover (compressed D p target)
      (Free (compressed D p target) (Priv D p) k) k B) (A : List V) :
    let G := compressed D p target
    let U := Priv D p
    let P := Free G U k
    let C := fun i => ¬ B i
    let deleted := fun i : Role V => i.1 ∈ A
    let R := Relays P C deleted
    let X := Ordinary P C
    let H := shortest (contract G R)
    let W := Free H X k
    Access.Enough D p target k A ↔
      ¬ Miss G (Left U deleted) k ∧ ¬ Feasible G R k ∧
      ¬ Miss H (Left X deleted) k ∧ ¬ OpenPath H W (Left W deleted) k :=
  Compressed.pair_cut D p target k B cover A

#print axioms antichain_cut
#print axioms pair_cut
end Compressed.RealPairs
