import Ordinary
import Branches
import Mandatory

namespace Compressed
open Marked Confirm
variable {E V K T : Type} [Lean.Grind.Field K] [DecidableEq V]
variable {D : Marked.System V E K} {p : E → Bool} {target : T → V}
variable {k : Nat} {A : List V}

theorem activated_ordinary {i : Role V} {U : Role V → Prop}
    (h : Access.Activate D p i.1) :
    MinimumXi (compressed D p target) U k i :=
  xi_minimum.mp (delta_xi (good_delta (activation_good h)))

omit [DecidableEq V] in
theorem source_at_only {G : Graph V} {U : V → Prop} {i j : V} {a : Nat}
    (u : ∀ v, U v → v = i) (path : Path G U j a) : ∃ b, G.src i b ∧ b ≤ a := by
  induction path with
  | src atStart start => exact ⟨_,u _ atStart ▸ start,Nat.le_refl _⟩
  | next _ _ _ ih =>
    obtain ⟨b,start,le⟩ := ih
    exact ⟨b,start,by omega⟩

theorem single_forced (D : Marked.System V E K) (p : E → Bool)
    (target : T → V) (k : Nat) (j : V) (pr : PrivateField D.site p j) :
    Access.Discrepancy D p target k (Access.others D p j) ↔
      Forced (compressed D p target) k (j,true) := by
  rw [original_iff]
  constructor
  · rintro ⟨v,a,d,path,stop,le⟩
    have only (w : Role V) (ok : Active D p (Access.others D p j) w) : w = (j,true) := by
      have eq : w.1 = j := Classical.byContradiction (fun ne =>
        ok.2 (Access.mem_others.mpr ⟨ok.1.2,ne⟩))
      exact Prod.ext eq ok.1.1
    obtain ⟨b,start,small⟩ := source_at_only only path
    exact ⟨b,d,start,only _ path.active ▸ stop,by omega⟩
  · intro force
    exact miss_path ⟨(j,true),⟨⟨rfl,pr⟩,fun mem =>
      (Access.mem_others.mp mem).2 rfl⟩,force⟩

/-- Primary forced vertices are exactly the mandatory private sites,
    including for menus with no access assumption. -/
theorem mandatory (D : Marked.System V E K) (p : E → Bool)
    (target : T → V) (k : Nat) (j : V) (pr : PrivateField D.site p j) :
    Forced (compressed D p target) k (j,true) ↔
      ∀ A, Allowed D.site p A → Access.Enough D p target k A → j ∈ A := by
  constructor
  · intro force A _ ok
    apply Classical.byContradiction
    intro kept
    have bad := miss_path (U:=Active D p A) ⟨(j,true),⟨⟨rfl,pr⟩,kept⟩,force⟩
    exact (Access.enough_iff.mp ok) (original_iff.mpr bad)
  · intro all
    apply (single_forced D p target k j pr).mp
    apply Classical.byContradiction
    intro h
    have mem := all _ (Access.others_allowed D p j) (Access.enough_iff.mpr h)
    exact (Access.mem_others.mp mem).2 rfl

theorem xi_discrepancy (D : Marked.System V E K) (p : E → Bool)
    (target : T → V) (k : Nat) (A : List V) :
    let G := compressed D p target
    let U := Priv D p
    let C := MinimumXi G (Free G U k) k
    Access.Discrepancy D p target k A ↔ Reject G U C (fun i => i.1 ∈ A) k :=
  original_iff.trans (xi_iff _ _ _ _)

theorem xi_cut (D : Marked.System V E K) (p : E → Bool)
    (target : T → V) (k : Nat) (A : List V) :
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
      ¬ Miss H (Left X deleted) k ∧ ¬ OpenPath H W (Left W deleted) k := by
  have eq := xi_discrepancy D p target k A
  dsimp only at eq
  rw [Access.enough_iff,eq]
  simp only [Reject,Fails,not_or]

#print axioms activated_ordinary
#print axioms mandatory
#print axioms xi_discrepancy
#print axioms xi_cut
end Compressed
