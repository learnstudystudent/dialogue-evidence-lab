import Violations

namespace Compressed
variable {V : Type}
variable {G : Graph V} {U C X R : V → Prop} {i j l : V} {a b w d k : Nat}

/-- Expand the final compressed edge i→j across retained relays. If a
    replacement was found earlier in that segment, keep its remaining
    relay suffix. Otherwise every hop admits a violation of no greater
    length and they concatenate into a nonempty violation path. -/
theorem segment_dichotomy (inc : ∀ v, R v → U v)
    (pre : Path G U i a) (via : Via G R i l b)
    (u : U j) (last : G.arc l j w) (stop : (contract G U).dst j d)
    (short : a+b+w+d < k) :
    (∃ s, (contract G R).src j s ∧ s ≤ a+b+w+1) ∨
    ∃ t, BadPath G U k i j t ∧ t ≤ b+w := by
  induction via generalizing j w d with
  | base =>
    rcases replace_or_violate pre u last stop short with start | ⟨t,arc,le⟩
    · obtain ⟨s,src,le⟩ := start
      exact Or.inl ⟨s,Or.inl src,le⟩
    · exact Or.inr ⟨t,.one arc,by omega⟩
  | @next q c l v prior relay arc ih =>
    have full := (Via.next prior relay arc).push pre inc
    rcases replace_or_violate (k:=k) full u last stop (by omega) with
      ⟨s,start,le⟩ | ⟨t,bad,lim⟩
    · exact Or.inl ⟨s,Or.inl start,le⟩
    · have tail := dst_prepend u last stop
      rcases ih (inc _ relay) arc tail (by omega) with ⟨s,start,le⟩ | ⟨p,path,le⟩
      · exact Or.inl ⟨s+w,Or.inr ⟨l,s,w,at_relay relay start,last,rfl⟩,by omega⟩
      · exact Or.inr ⟨p+t,.next path bad,by omega⟩

theorem separated_shortcut (sep : Separated G U k C) (inc : ∀ v, R v → U v)
    (x : C i) (y : C j) (pre : Path G U i a) (via : Via G R i l b)
    (u : U j) (last : G.arc l j w) (stop : (contract G U).dst j d)
    (short : a+b+w+d < k) :
    ∃ s, (contract G R).src j s ∧ s ≤ a+b+w+1 := by
  rcases segment_dichotomy inc pre via u last stop short with start | ⟨t,bad,le⟩
  · exact start
  · exact False.elim (sep i j x y
      (conflict_iff.mpr ⟨a,t,d,pre,bad,stop,by omega⟩))

/-- Relay-only paths are tested separately. Every path containing at
    least one ordinary vertex, after peeling the secondary forced set,
    has length at least k. -/
theorem separated_no_cheap (sep : Separated G U k C) (inc : ∀ v, R v → U v) :
    NoCheap (contract G R) (Free (contract G R) (Ordinary U C) k) k := by
  intro j m d path stop
  apply Nat.le_of_not_lt
  intro short
  cases path with
  | src free src => exact free.2 ⟨_,_,src,stop,Nat.le_of_lt short⟩
  | @next i a j w pre free arc =>
    obtain ⟨l,b,t,via,last,rfl⟩ := arc
    have prefixPath : Path G U i a := (expand pre).mono (by
      rintro v (ordinary|relay)
      · exact ordinary.1.1
      · exact inc v relay)
    obtain ⟨s,start,le⟩ := separated_shortcut sep inc pre.active.1.2 free.1.2
      prefixPath via free.1.1 last (dst_mono inc stop) (by omega)
    exact free.2 ⟨s,d,start,stop,by omega⟩

theorem antichain_no_cheap (anti : Antichain G U k C) (inc : ∀ v, R v → U v) :
    NoCheap (contract G R) (Free (contract G R) (Ordinary U C) k) k :=
  separated_no_cheap (antichain_separated anti) inc

#print axioms segment_dichotomy
#print axioms separated_shortcut
#print axioms separated_no_cheap
#print axioms antichain_no_cheap
end Compressed
