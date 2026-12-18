import Segment

namespace Compressed
variable {V : Type}
variable {G : Graph V} {U C R B : V → Prop} {k : Nat}

theorem separated_branch (sep : Separated G U k C) (inc : ∀ v, R v → U v)
    (A : V → Prop) :
    Feasible G (Join (Left (Ordinary U C) A) R) k ↔ Fails G U C R A k := by
  have no := no_cheap_shortest (separated_no_cheap sep inc)
  have cut := tight_iff no
    (X := Left (Free (shortest (contract G R)) (Ordinary U C) k) A) (fun _ h => h.1)
  unfold Fails
  exact collapse_iff.trans (or_congr_right
    (shortest_iff.trans ((peel _ _ _ _).trans (or_congr_right cut))))

theorem separated_iff (sep : Separated G (Free G U k) k C) (A : V → Prop) :
    Feasible G (Left U A) k ↔ Reject G U C A k := by
  apply (peel G U A k).trans
  apply or_congr_right
  rw [split_retained (Free G U k) C A]
  exact separated_branch sep (fun _ x => x.1.1) A

theorem antichain_iff (anti : Antichain G (Free G U k) k C) (A : V → Prop) :
    Feasible G (Left U A) k ↔ Reject G U C A k :=
  separated_iff (antichain_separated anti) A

/-- A loop-free, undirected conflict graph. B is a proposed set of
    branching vertices, distinct from the later choice of deletion A. -/
def PairEdge (G : Graph V) (U : V → Prop) (k : Nat) (i j : V) :=
  i ≠ j ∧ (Conflict G U k i j ∨ Conflict G U k j i)

def PairCover (G : Graph V) (U : V → Prop) (k : Nat) (B : V → Prop) :=
  ∀ i j, PairEdge G U k i j → B i ∨ B j

def Ranked (G : Graph V) (rank : V → Nat) :=
  ∀ i j w, G.arc i j w → rank i < rank j

theorem bad_forward {rank : V → Nat} (order : Ranked G rank)
    {i j w} (bad : BadPath G U k i j w) : rank i < rank j := by
  induction bad with
  | one arc => exact order _ _ _ arc.2.2.1.1
  | next _ arc ih => exact Nat.lt_trans ih (order _ _ _ arc.2.2.1.1)

theorem cover_iff_separated {rank : V → Nat} (order : Ranked G rank) :
    PairCover G U k B ↔ Separated G U k (fun i => ¬ B i) := by
  constructor
  · intro cover i j x y conflict
    have ne : i ≠ j := by
      obtain ⟨_,_,_,_,path,_,_⟩ := conflict
      exact fun eq => Nat.ne_of_lt (bad_forward order path.1) (congrArg rank eq)
    exact (cover i j ⟨ne,Or.inl conflict⟩).elim x y
  · rintro sep i j ⟨_,edge⟩
    apply Classical.byContradiction
    intro none
    have x : ¬B i := fun yes => none (Or.inl yes)
    have y : ¬B j := fun yes => none (Or.inr yes)
    exact edge.elim (sep i j x y) (sep j i y x)

theorem pair_cover_iff {rank : V → Nat} (order : Ranked G rank)
    (cover : PairCover G (Free G U k) k B) (A : V → Prop) :
    Feasible G (Left U A) k ↔ Reject G U (fun i => ¬ B i) A k :=
  separated_iff ((cover_iff_separated order).mp cover) A

#print axioms separated_branch
#print axioms separated_iff
#print axioms antichain_iff
#print axioms cover_iff_separated
#print axioms pair_cover_iff
end Compressed
