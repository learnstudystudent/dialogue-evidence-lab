import Contract

namespace Compressed
variable {V : Type}
variable {G : Graph V} {R X U : V → Prop} {i j : V} {a b k : Nat}

/-- If the first hop out of i entered a retained relay, replace it by a
    source at that relay. All the following hops can be copied verbatim. -/
theorem first_hop (good : Good G U i) (inc : ∀ v, R v → U v)
    (via : Via G R i j a) :
    (j = i ∧ a = 0) ∨ ∃ b, Path G R j b ∧ b ≤ a+1 := by
  induction via with
  | base => exact Or.inl ⟨rfl,rfl⟩
  | @next j a l w _ relay edge ih =>
    rcases ih with ⟨rfl,rfl⟩ | ⟨b,p,le⟩
    · obtain ⟨s,start,le⟩ := good _ (inc _ relay) _ edge
      exact Or.inr ⟨s,.src relay start,by omega⟩
    · exact Or.inr ⟨b+w,.next p relay edge,by omega⟩

theorem regular_after (xr : ∀ v, X v → U v) (rr : ∀ v, R v → U v)
    (good : ∀ v, X v → Good G U v) : Regular (contract G R) X := by
  intro i x j y w edge
  obtain ⟨l,a,b,via,last,rfl⟩ := edge
  rcases first_hop (good i x) rr via with ⟨rfl,rfl⟩ | ⟨s,p,le⟩
  · obtain ⟨s,src,le⟩ := good _ x _ (xr _ y) b last
    exact ⟨s,Or.inl src,by omega⟩
  · exact ⟨s+b,Or.inr ⟨l,s,b,p,last,rfl⟩,by omega⟩

/-- R are fixed, undeletable relays. X are currently undeleted good
    vertices. Both may be subsets of a larger universe U. -/
theorem branch_iff (xr : ∀ v, X v → U v) (rr : ∀ v, R v → U v)
    (good : ∀ v, X v → Good G U v) :
    Feasible G (Join X R) k ↔
      Feasible G R k ∨ Miss (contract G R) X k ∨ Uncut (contract G R) X k :=
  collapse_iff.trans (or_congr_right (cut_iff (regular_after xr rr good)))

theorem impossible_branch (bad : Feasible G R k) (X : V → Prop) :
    Feasible G (Join X R) k :=
  bad.mono (fun _ h => Or.inr h)

def Bad (G : Graph V) (U : V → Prop) (i : V) := U i ∧ ¬Good G U i
def KeepBad (G : Graph V) (U A : V → Prop) (i : V) := Bad G U i ∧ ¬A i
def KeepGood (G : Graph V) (U A : V → Prop) (i : V) := U i ∧ Good G U i ∧ ¬A i
def Left (U A : V → Prop) (i : V) := U i ∧ ¬A i

theorem partition (G : Graph V) (U A : V → Prop) :
    Left U A = Join (KeepGood G U A) (KeepBad G U A) := by
  funext i
  apply propext
  constructor
  · rintro ⟨u,notDeleted⟩
    by_cases h : Good G U i
    · exact Or.inl ⟨u,h,notDeleted⟩
    · exact Or.inr ⟨⟨u,h⟩,notDeleted⟩
  · rintro (⟨u,_,ne⟩|⟨⟨u,_⟩,ne⟩) <;> exact ⟨u,ne⟩

/-- Exact feasibility check for an arbitrary deletion, using only the
    exceptional predecessors it retains and one ordinary directed cut. -/
theorem exceptions_iff (G : Graph V) (U A : V → Prop) (k : Nat) :
    let R := KeepBad G U A
    let X := KeepGood G U A
    Feasible G (Left U A) k ↔
      Feasible G R k ∨ Miss (contract G R) X k ∨ Uncut (contract G R) X k := by
  rw [partition G]
  exact branch_iff (U:=U) (fun _ h => h.1) (fun _ h => h.1.1) (fun _ h => h.2.1)

#print axioms regular_after
#print axioms branch_iff
#print axioms exceptions_iff
end Compressed
