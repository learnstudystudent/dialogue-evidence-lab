import PairCut
import BudgetCut

namespace Compressed
variable {E V T K : Type} [Lean.Grind.Field K] [DecidableEq V]

theorem contract_ranked {W : Type} {G : Graph W} {rank : W → Nat}
    (ord : Ranked G rank) (R : W → Prop) : Ranked (contract G R) rank := by
  intro i j w arc
  obtain ⟨l,a,b,via,edge,_⟩ := arc
  have le {v : W} {c : Nat} (p : Via G R i v c) : rank i ≤ rank v := by
    induction p with
    | base => exact Nat.le_refl _
    | next _ _ hop ih => exact Nat.le_trans ih (Nat.le_of_lt (ord _ _ _ hop))
  exact Nat.lt_of_le_of_lt (le via) (ord _ _ _ edge)

variable (D : Marked.System V E K) (p : E → Bool) (target : T → V) (k : Nat)

theorem raw_ranked : Ranked (raw D p target) (fun i => D.rank i.1) := by
  rintro i j w ⟨e,rfl,nz,_⟩
  change D.rank i.1 < D.rank (D.site e)
  apply Nat.lt_of_not_ge
  intro back
  apply nz
  apply D.no_dot _ _ back
  intro l ne
  by_cases z : D.replace e l = 0
  · have a : D.A l (D.site e) ≠ 0 := by intro c; apply ne; rw [z,c]; grind
    exact D.ac a
  · exact D.forward e l z

theorem compressed_ranked : Ranked (compressed D p target) (fun i => D.rank i.1) :=
  fun i j w arc => contract_ranked (raw_ranked D p target) Common i j w arc.1

theorem separated_cut (C : Role V → Prop)
    (sep : Separated (compressed D p target)
      (Free (compressed D p target) (Priv D p) k) k C) (A : List V) :
    Access.Enough D p target k A ↔
    ¬ Reject (compressed D p target) (Priv D p) C (fun v => v.1 ∈ A) k := by
  rw [Access.enough_iff,original_iff]
  exact not_congr (separated_iff sep (fun v => v.1 ∈ A))

theorem antichain_cut (C : Role V → Prop)
    (anti : Antichain (compressed D p target)
      (Free (compressed D p target) (Priv D p) k) k C) (A : List V) :
    Access.Enough D p target k A ↔
    ¬ Reject (compressed D p target) (Priv D p) C (fun v => v.1 ∈ A) k :=
  separated_cut D p target k C (antichain_separated anti) A

/-- For a chosen cover B of the conflict graph, branch only on B. In each
    branch the remaining ordinary cut is computed in one fixed graph. -/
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
      ¬ Miss H (Left X deleted) k ∧ ¬ OpenPath H W (Left W deleted) k := by
  have sep := (cover_iff_separated (compressed_ranked D p target)).mp cover
  rw [separated_cut D p target k _ sep A]
  simp only [Reject,Fails,not_or]

#print axioms compressed_ranked
#print axioms antichain_cut
#print axioms pair_cut
end Compressed
