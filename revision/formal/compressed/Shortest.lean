import Exceptions
namespace Compressed
variable {V : Type}

/-- An empty cost relation stays empty, so no artificial upper bound or
    infinity marker is needed. Nonempty relations retain just the minimum. -/
def Least (f : Nat → Prop) (a : Nat) := f a ∧ ∀ b, f b → a ≤ b

theorem least_le {f : Nat → Prop} {a : Nat} (h : f a) :
    ∃ b, Least f b ∧ b ≤ a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases all : ∀ b, f b → a ≤ b
    · exact ⟨a,⟨h,all⟩,Nat.le_refl _⟩
    have lower : ∃ b, f b ∧ b < a := by
      apply Classical.byContradiction
      intro no
      exact all (fun b hb => Nat.le_of_not_lt (fun lt => no ⟨b,hb,lt⟩))
    obtain ⟨b,hb,lt⟩ := lower
    obtain ⟨c,hc,le⟩ := ih b lt hb
    exact ⟨c,hc,Nat.le_trans le (Nat.le_of_lt lt)⟩

def shortest (G : Graph V) : Graph V where
  src i := Least (G.src i)
  arc i j := Least (G.arc i j)
  dst i := Least (G.dst i)

variable {G : Graph V} {U X R : V → Prop} {i : V} {a k : Nat}

theorem shorten_path (p : Path G U i a) : ∃ s, Path (shortest G) U i s ∧ s ≤ a := by
  induction p with
  | src u start =>
    obtain ⟨s,small,le⟩ := least_le start
    exact ⟨s,.src u small,le⟩
  | next _ u edge ih =>
    obtain ⟨s,path,le⟩ := ih
    obtain ⟨w,small,bound⟩ := least_le edge
    exact ⟨s+w,.next path u small,Nat.add_le_add le bound⟩

theorem restore_path (p : Path (shortest G) U i a) : Path G U i a := by
  induction p with
  | src u start => exact .src u start.1
  | next _ u edge ih => exact .next ih u edge.1

theorem shortest_iff : Feasible G U k ↔ Feasible (shortest G) U k := by
  constructor
  · rintro ⟨i,a,b,path,stop,le⟩
    obtain ⟨s,p,l⟩ := shorten_path path
    obtain ⟨d,t,r⟩ := least_le stop
    exact ⟨i,s,d,p,t,Nat.le_trans (Nat.add_le_add l r) le⟩
  · rintro ⟨i,a,b,path,stop,le⟩
    exact ⟨i,a,b,restore_path path,stop.1,le⟩

theorem shortest_good : Good (shortest G) U i ↔ Good G U i := by
  constructor
  · intro h j u w edge
    obtain ⟨b,eb,le⟩ := least_le edge
    obtain ⟨a,src,bound⟩ := h _ u b eb
    exact ⟨a,src.1,by omega⟩
  · intro h j u w edge
    obtain ⟨a,src,bound⟩ := h _ u w edge.1
    obtain ⟨s,start,le⟩ := least_le src
    exact ⟨s,start,Nat.le_trans le bound⟩

theorem shortest_regular (ok : Regular G U) : Regular (shortest G) U :=
  fun i u => shortest_good.mpr (ok i u)

theorem shortest_branch (xr : ∀ v, X v → U v) (rr : ∀ v, R v → U v)
    (good : ∀ v, X v → Good G U v) :
    let C := shortest (contract G R)
    Feasible G (Join X R) k ↔ Feasible G R k ∨ Miss C X k ∨ Uncut C X k :=
  collapse_iff.trans (or_congr_right (shortest_iff.trans
    (cut_iff (shortest_regular (regular_after xr rr good)))))

theorem shortest_exceptions (G : Graph V) (U A : V → Prop) (k : Nat) :
    let R := KeepBad G U A
    let X := KeepGood G U A
    let C := shortest (contract G R)
    Feasible G (Left U A) k ↔ Feasible G R k ∨ Miss C X k ∨ Uncut C X k := by
  rw [partition G]
  exact shortest_branch (U:=U) (fun _ h => h.1) (fun _ h => h.1.1) (fun _ h => h.2.1)

#print axioms shortest_iff
#print axioms shortest_good
#print axioms shortest_exceptions
end Compressed
