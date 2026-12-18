import Roles

namespace Compressed
open Marked Confirm
variable {E V K T : Type} [Lean.Grind.Field K] [DecidableEq V]
variable {D : Marked.System V E K} {p : E → Bool} {target : T → V}
variable {k : Nat} {A : List V}

theorem marked_iff : Access.Harmful D p target k A ↔
    Through (raw D p target) (Active D p A) Common k := by
  constructor
  · intro bad
    obtain ⟨s,e,u,⟨pub,t,tail⟩,pr,head,left,rest,bounds⟩ := Access.unpack bad
    have rem : Remaining D.site p A (e::u) := by
      intro f mem
      rcases List.mem_cons.mp mem with eq | m
      · subst f
        exact fun _ => left
      · exact rest _ m
    have path := path_of_head target head rem
    have priv : Active D p A (role D p e) := ⟨⟨pr,e,pr,rfl⟩,left⟩
    obtain ⟨w,via,nz⟩ := via_of_tail (v := role D p e)
      target (fun i => D.H i (target t)) s pub tail
    refine ⟨_,_,s.length,path,priv,⟨w,s.length,0,via,⟨rfl,t,nz⟩,rfl⟩,?_⟩
    rw [count_fee]
    simp only [fee,pr,ite_true]
    omega
  · rintro ⟨v,a,d,path,priv,⟨w,m,n,via,⟨rfl,t,endpt⟩,rfl⟩,le⟩
    obtain ⟨e,u,rfl,head,rem,rfl⟩ := head_of_path path
    have pr : p e = true := priv.1.1
    obtain ⟨s,pub,tail,rfl⟩ := tail_of_via via (fun i => D.H i (target t)) endpt
    refine Access.build (s:=s) ⟨pub,t,tail⟩ pr head priv.2
      (fun i mem => rem i (List.mem_cons_of_mem _ mem)) ?_
    rw [count_fee] at le
    omega

/-- End-to-end compression. At least one private event is required.
    Arbitrary all-shared paths are deliberately excluded. -/
theorem original_iff : Access.Discrepancy D p target k A ↔
    Feasible (compressed D p target) (Active D p A) k :=
  Access.original_iff.trans (marked_iff.trans (through_iff.trans shortest_iff))

def PrivateActivation (D : Marked.System V E K) (p : E → Bool) :=
  ∀ j, PrivateField D.site p j → Access.Activate D p j

/-- Reuse the charged arc sequence after switching only the role at the
    initial site from private to shared. -/
theorem rebase {i j : Role V} {a : Nat}
    (act : Access.Activate D p i.1) (via : Via (raw D p target) Common i j a) :
    ∃ v, Path (raw D p target) Common v (1+a) ∧ v.1 = j.1 := by
  induction via with
  | base =>
    obtain ⟨e,site,pub,nz⟩ := act
    exact ⟨_,.src (i:=role D p e) pub ⟨e,rfl,nz,by simp [fee,pub]⟩,site⟩
  | next _ pub edge ih =>
    obtain ⟨v,path,site⟩ := ih
    obtain ⟨e,eq,nz,w⟩ := edge
    rw [←Nat.add_assoc]
    exact ⟨_,.next path pub ⟨e,eq,by rw [site]; exact nz,w⟩,rfl⟩

theorem activation_good {X : Role V → Prop} {i : Role V}
    (activate : Access.Activate D p i.1) : Good (compressed D p target) X i := by
  apply shortest_good.mpr
  intro j _ w arc
  obtain ⟨l,a,b,via,edge,rfl⟩ := arc
  obtain ⟨v,path,site⟩ := rebase activate via
  obtain ⟨e,eq,nz,w⟩ := edge
  exact ⟨1+a+b,Or.inr ⟨v,1+a,b,path,⟨e,eq,by rw [site]; exact nz,w⟩,rfl⟩,by omega⟩

theorem private_regular (h : PrivateActivation D p) :
    Regular (compressed D p target) (Active D p A) :=
  fun _ priv => activation_good (h _ priv.1.2)

theorem private_decomposition (h : PrivateActivation D p) (target : T → V)
    (k : Nat) (A : List V) :
    let G := compressed D p target
    let X := Active D p A
    Access.Discrepancy D p target k A ↔ Miss G X k ∨ FinalHop G X k :=
  original_iff.trans (decomposition (private_regular h))

theorem private_cut (h : PrivateActivation D p) (target : T → V)
    (k : Nat) (A : List V) :
    let G := compressed D p target
    let X := Active D p A
    Access.Enough D p target k A ↔ ¬ Miss G X k ∧ ¬ Uncut G X k := by
  rw [Access.enough_iff,original_iff,cut_iff (private_regular h)]
  exact not_or

/-- No activation assumption. Every exceptional predecessor is either
    deleted or kept as an undeletable relay in this branch. -/
theorem exceptional_cut (D : Marked.System V E K) (p : E → Bool)
    (target : T → V) (k : Nat) (A : List V) :
    let G := compressed D p target
    let R := KeepBad G (Priv D p) (fun i => i.1 ∈ A)
    let X := KeepGood G (Priv D p) (fun i => i.1 ∈ A)
    let C := shortest (contract G R)
    Access.Discrepancy D p target k A ↔ Feasible G R k ∨ Miss C X k ∨ Uncut C X k :=
  original_iff.trans (shortest_exceptions _ _ _ _)

#print axioms original_iff
#print axioms activation_good
#print axioms private_decomposition
#print axioms private_cut
#print axioms exceptional_cut
end Compressed
