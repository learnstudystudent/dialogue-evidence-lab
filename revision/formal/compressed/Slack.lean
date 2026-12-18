import Shortest

namespace Compressed
variable {V : Type}

/-- Quantifying over every achievable prefix and suffix handles unreachable
    vertices automatically. Only combinations with strict slack matter. -/
def Xi (G : Graph V) (U : V → Prop) (k : Nat) (i : V) :=
  ∀ j, U j → ∀ a w d, Path G U i a → G.arc i j w → (contract G U).dst j d →
    a+w+d < k → ∃ b, G.src j b ∧ b ≤ a+w+1

def Delta (G : Graph V) (U : V → Prop) (k : Nat) (i : V) :=
  ∀ j, U j → ∀ w d, G.arc i j w → (contract G U).dst j d →
    w+d < k → ∃ b, G.src j b ∧ b ≤ w+1

def MinimumXi (G : Graph V) (U : V → Prop) (k : Nat) (i : V) :=
  ∀ j, U j → ∀ a w d, Least (Path G U i) a → Least (G.arc i j) w →
    Least ((contract G U).dst j) d → a+w+d < k → ∃ b, Least (G.src j) b ∧ b ≤ a+w+1

def NoCheap (G : Graph V) (U : V → Prop) (k : Nat) :=
  ∀ i a d, Path G U i a → G.dst i d → k ≤ a+d

variable {G : Graph V} {R X U : V → Prop} {i j l : V} {a b d w k : Nat}

theorem good_delta (h : Good G U i) : Delta G U k i :=
  fun j u w _ e _ _ => h j u w e

theorem delta_xi (h : Delta G U k i) : Xi G U k i := by
  intro j u a w d _ arc stop lt
  obtain ⟨s,start,le⟩ := h j u w d arc stop (by omega)
  exact ⟨s,start,by omega⟩

theorem xi_minimum : Xi G U k i ↔ MinimumXi G U k i := by
  constructor
  · intro h j u a w d pre arc stop lt
    obtain ⟨s,start,le⟩ := h j u a w d pre.1 arc.1 stop.1 lt
    obtain ⟨b,small,bound⟩ := least_le start
    exact ⟨b,small,Nat.le_trans bound le⟩
  · intro h j u a w d pre arc stop lt
    obtain ⟨aa,p,pa⟩ := least_le pre
    obtain ⟨ww,e,ew⟩ := least_le arc
    obtain ⟨dd,t,td⟩ := least_le stop
    obtain ⟨s,start,le⟩ := h j u aa ww dd p e t (by omega)
    exact ⟨s,start.1,by omega⟩

theorem Via.mono (h : Via G R i j a) (inc : ∀ v, R v → U v) : Via G U i j a := by
  induction h with
  | base => exact .base
  | next _ r e ih => exact .next ih (inc _ r) e

theorem Via.prepend (h : Via G U j l a) (u : U j) (e : G.arc i j w) :
    Via G U i l (w+a) := by
  induction h with
  | base => simpa using Via.next (Via.base (i:=i)) u e
  | next _ r edge ih =>
    rw [←Nat.add_assoc]
    exact .next ih r edge

theorem dst_mono (inc : ∀ v, R v → U v) (t : (contract G R).dst j d) :
    (contract G U).dst j d := by
  obtain ⟨v,a,b,path,stop,rfl⟩ := t
  exact ⟨v,a,b,path.mono inc,stop,rfl⟩

theorem dst_prepend (u : U j) (e : G.arc i j w) (t : (contract G U).dst j d) :
    (contract G U).dst i (w+d) := by
  obtain ⟨v,a,b,path,stop,rfl⟩ := t
  exact ⟨v,w+a,b,path.prepend u e,stop,Nat.add_assoc _ _ _⟩

theorem at_relay (r : R i) (h : (contract G R).src i a) : Path G R i a := by
  rcases h with start | ⟨j,b,w,path,edge,rfl⟩
  · exact .src r start
  · exact .next path r edge

/-- Replace the first hop, keeping every retained exceptional vertex in
    the final segment. The admissible surcharge is only one integer unit. -/
theorem xi_shortcut (ok : Xi G U k i) (inc : ∀ v, R v → U v)
    (prefixPath : Path G U i a) (via : Via G R i l b)
    (u : U j) (last : G.arc l j w) (stop : (contract G U).dst j d)
    (slack : a+b+w+d < k) :
    ∃ s, (contract G R).src j s ∧ s ≤ a+b+w+1 := by
  induction via generalizing j w d with
  | base =>
    obtain ⟨s,start,le⟩ := ok j u a w d prefixPath last stop slack
    exact ⟨s,Or.inl start,le⟩
  | @next q c l v _ relay arc ih =>
    have tail := dst_prepend u last stop
    obtain ⟨s,start,le⟩ := ih (inc _ relay) arc tail (by omega)
    exact ⟨s+w,Or.inr ⟨l,s,w,at_relay relay start,last,rfl⟩,by omega⟩

/-- After forcing the one-ordinary-site witnesses, the branch has no
    path strictly shorter than k. No assumption on relay-only paths here. -/
theorem no_cheap (inc : ∀ v, R v → U v) (sub : ∀ v, X v → U v)
    (ok : ∀ v, X v → Xi G U k v) :
    NoCheap (contract G R) (Free (contract G R) X k) k := by
  intro j c d path stop
  apply Nat.le_of_not_lt
  intro slack
  cases path with
  | src free start => exact free.2 ⟨_,_,start,stop,Nat.le_of_lt slack⟩
  | @next i a j w pre free arc =>
    obtain ⟨l,b,t,via,last,rfl⟩ := arc
    have preU : Path G U i a := (expand pre).mono (by
      rintro v (x|relay)
      · exact sub v x.1
      · exact inc v relay)
    obtain ⟨s,start,le⟩ := xi_shortcut (ok i pre.active.1) inc preU via
      (sub j free.1) last (dst_mono inc stop) (by omega)
    exact free.2 ⟨s,d,start,stop,by omega⟩

#print axioms delta_xi
#print axioms xi_minimum
#print axioms xi_shortcut
#print axioms no_cheap
end Compressed
