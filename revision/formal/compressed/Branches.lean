import Tight

namespace Compressed
variable {V : Type}

theorem peel (G : Graph V) (U A : V → Prop) (k : Nat) :
    Feasible G (Left U A) k ↔
      Miss G (Left U A) k ∨ Feasible G (Left (Free G U k) A) k := by
  constructor
  · intro h
    by_cases force : Miss G (Left U A) k
    · exact Or.inl force
    · exact Or.inr (h.mono fun i x => ⟨⟨x.1,fun f => force ⟨i,x,f⟩⟩,x.2⟩)
  · rintro (forced|p)
    · exact miss_path forced
    · exact p.mono (fun _ x => ⟨x.1.1,x.2⟩)

/-- Keep C as the class of ordinary vertices. All vertices of U outside
    C are exceptional. A fixed retained exceptional subset R completely
    determines the contracted graph and its secondary forced vertices. -/
def Ordinary (U C : V → Prop) (i : V) := U i ∧ C i
def Relays (U C A : V → Prop) (i : V) := (U i ∧ ¬C i) ∧ ¬A i

def Fails (G : Graph V) (U C R A : V → Prop) (k : Nat) :=
  let X := Ordinary U C
  let H := shortest (contract G R)
  let W := Free H X k
  Feasible G R k ∨ Miss H (Left X A) k ∨ OpenPath H W (Left W A) k

theorem branch (G : Graph V) (U C R A : V → Prop) (k : Nat)
    (keep : ∀ i, R i → U i) (safe : ∀ i, U i → C i → Xi G U k i) :
    Feasible G (Join (Left (Ordinary U C) A) R) k ↔ Fails G U C R A k := by
  have no := no_cheap (R:=R) (X:=Ordinary U C) keep (fun _ h => h.1)
    (fun i x => safe i x.1 x.2)
  have cut := tight_iff (no_cheap_shortest no)
    (X := Left (Free (shortest (contract G R)) (Ordinary U C) k) A) (fun _ h => h.1)
  unfold Fails
  exact collapse_iff.trans (or_congr_right
    (shortest_iff.trans ((peel _ _ _ _).trans (or_congr_right cut))))

theorem split_retained (U C A : V → Prop) :
    Left U A = Join (Left (Ordinary U C) A) (Relays U C A) := by
  funext i
  apply propext
  constructor
  · rintro ⟨u,kept⟩
    by_cases h : C i
    · exact Or.inl ⟨⟨u,h⟩,kept⟩
    · exact Or.inr ⟨⟨u,h⟩,kept⟩
  · rintro (⟨⟨u,_⟩,keep⟩ | ⟨⟨u,_⟩,keep⟩) <;> exact ⟨u,keep⟩

def Reject (G : Graph V) (U C A : V → Prop) (k : Nat) :=
  let P := Free G U k
  Miss G (Left U A) k ∨ Fails G P C (Relays P C A) A k

/-- Primary forced vertices are removed before classifying exceptions.
    The remaining ordinary graph is fixed before deleting ordinary sites. -/
theorem reject_iff (G : Graph V) (U C A : V → Prop) (k : Nat)
    (safe : ∀ i, Free G U k i → C i → Xi G (Free G U k) k i) :
    Feasible G (Left U A) k ↔ Reject G U C A k := by
  apply (peel G U A k).trans
  apply or_congr_right
  rw [split_retained (Free G U k) C A]
  exact branch _ _ _ _ _ _ (fun _ x => x.1.1) safe

theorem xi_iff (G : Graph V) (U A : V → Prop) (k : Nat) :
    Feasible G (Left U A) k ↔ Reject G U (MinimumXi G (Free G U k) k) A k :=
  reject_iff _ _ _ _ _ (fun _ _ ok => xi_minimum.mpr ok)

theorem delta_iff (G : Graph V) (U A : V → Prop) (k : Nat) :
    Feasible G (Left U A) k ↔ Reject G U (Delta G (Free G U k) k) A k :=
  reject_iff _ _ _ _ _ (fun _ _ ok => delta_xi ok)

theorem base_iff (G : Graph V) (U A : V → Prop) (k : Nat) :
    Feasible G (Left U A) k ↔ Reject G U (Good G (Free G U k)) A k :=
  reject_iff _ _ _ _ _ (fun _ _ ok => delta_xi (good_delta ok))

#print axioms branch
#print axioms reject_iff
#print axioms xi_iff
#print axioms delta_iff
#print axioms base_iff
end Compressed
