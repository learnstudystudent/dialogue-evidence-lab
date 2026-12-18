import Branches

namespace Compressed
variable {V : Type}

/-- A violation uses the three shortest distances on the graph restricted
    to U. The direct source distance at j may be infinite: no cheap
    source witness is then available. -/
def Violation (G : Graph V) (U : V → Prop) (k : Nat) (i j : V) (w : Nat) :=
  U i ∧ U j ∧ Least (G.arc i j) w ∧
    ∃ a d, Least (Path G U i) a ∧ Least ((contract G U).dst j) d ∧
      a+w+d < k ∧ ¬ ∃ b, G.src j b ∧ b ≤ a+w+1

/-- Nonempty paths using violation arcs only. The third index retains the
    length, so reachability alone need not imply a forbidden pair. -/
inductive BadPath (G : Graph V) (U : V → Prop) (k : Nat) : V → V → Nat → Prop where
  | one {i j w} : Violation G U k i j w → BadPath G U k i j w
  | next {i l j a w} : BadPath G U k i l a → Violation G U k l j w →
      BadPath G U k i j (a+w)

/-- A pair conflicts only if its shortest violation path fits with
    strict slack between the cheapest prefix and the cheapest suffix. -/
def Conflict (G : Graph V) (U : V → Prop) (k : Nat) (i j : V) :=
  ∃ a w d, Least (Path G U i) a ∧ Least (BadPath G U k i j) w ∧
    Least ((contract G U).dst j) d ∧ a+w+d < k

def Separated (G : Graph V) (U : V → Prop) (k : Nat) (C : V → Prop) :=
  ∀ i j, C i → C j → ¬ Conflict G U k i j

def Antichain (G : Graph V) (U : V → Prop) (k : Nat) (C : V → Prop) :=
  ∀ i j, C i → C j → ∀ w, ¬ BadPath G U k i j w

variable {G : Graph V} {U C : V → Prop} {k a w d : Nat} {i j : V}

theorem conflict_iff : Conflict G U k i j ↔
    ∃ a w d, Path G U i a ∧ BadPath G U k i j w ∧ (contract G U).dst j d ∧ a+w+d < k := by
  constructor
  · rintro ⟨a,w,d,pre,path,stop,short⟩
    exact ⟨a,w,d,pre.1,path.1,stop.1,short⟩
  · rintro ⟨a,w,d,pre,path,stop,short⟩
    obtain ⟨aa,p,le⟩ := least_le pre
    obtain ⟨ww,b,lt⟩ := least_le path
    obtain ⟨dd,t,ld⟩ := least_le stop
    exact ⟨aa,ww,dd,p,b,t,by omega⟩

theorem antichain_separated (h : Antichain G U k C) : Separated G U k C := by
  rintro i j x y ⟨_,w,_,_,path,_,_⟩
  exact h i j x y w path.1

theorem xi_no_violation (ui : U i) :
    MinimumXi G U k i ↔ ∀ j w, ¬ Violation G U k i j w := by
  constructor
  · rintro ok j w ⟨_,uj,edge,a,d,pre,stop,lt,no⟩
    obtain ⟨b,start,le⟩ := ok j uj a w d pre edge stop lt
    exact no ⟨b,start.1,le⟩
  · intro none j uj a w d pre edge stop lt
    apply Classical.byContradiction
    intro no
    apply none j w
    refine ⟨ui,uj,edge,a,d,pre,stop,lt,?_⟩
    rintro ⟨b,start,le⟩
    obtain ⟨s,small,bound⟩ := least_le start
    exact no ⟨s,small,Nat.le_trans bound le⟩

theorem BadPath.first (h : BadPath G U k i j w) :
    ∃ l b, Violation G U k i l b := by
  induction h with
  | one arc => exact ⟨_,_,arc⟩
  | next _ _ ih => exact ih

/-- The previous class of ordinary vertices is itself an antichain. -/
theorem xi_antichain (G : Graph V) (U : V → Prop) (k : Nat) :
    Antichain G U k (MinimumXi G U k) := by
  intro i j ok _ w path
  obtain ⟨l,b,arc⟩ := path.first
  exact (xi_no_violation arc.1).mp ok l b arc

/-- On any short walk, a hop either supplies an affordable direct start
    for its head, or admits a no-longer violation arc at the same endpoints. -/
theorem replace_or_violate (pre : Path G U i a) (u : U j)
    (arc : G.arc i j w) (stop : (contract G U).dst j d) (short : a+w+d < k) :
    (∃ s, G.src j s ∧ s ≤ a+w+1) ∨ ∃ b, Violation G U k i j b ∧ b ≤ w := by
  by_cases can : ∃ s, G.src j s ∧ s ≤ a+w+1
  · exact Or.inl can
  obtain ⟨aa,p,le⟩ := least_le pre
  obtain ⟨ww,b,lt⟩ := least_le arc
  obtain ⟨dd,t,ld⟩ := least_le stop
  refine Or.inr ⟨ww,⟨pre.active,u,b,aa,dd,p,t,by omega,?_⟩,lt⟩
  rintro ⟨s,start,bound⟩
  exact can ⟨s,start,by omega⟩

#print axioms conflict_iff
#print axioms antichain_separated
#print axioms xi_no_violation
#print axioms xi_antichain
#print axioms replace_or_violate
end Compressed
