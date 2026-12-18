import Std

namespace Compressed

/-- Lengths may be parallel. Absence of a witness represents infinity. -/
structure Graph (V : Type) where
  src : V → Nat → Prop
  arc : V → V → Nat → Prop
  dst : V → Nat → Prop

variable {V : Type}

inductive Path (G : Graph V) (U : V → Prop) : V → Nat → Prop where
  | src {i a} : U i → G.src i a → Path G U i a
  | next {i a j w} : Path G U i a → U j → G.arc i j w → Path G U j (a+w)

def Feasible (G : Graph V) (U : V → Prop) (k : Nat) :=
  ∃ i a b, Path G U i a ∧ G.dst i b ∧ a+b ≤ k

def Good (G : Graph V) (U : V → Prop) (i : V) :=
  ∀ j, U j → ∀ w, G.arc i j w → ∃ a, G.src j a ∧ a ≤ w+1

def Regular (G : Graph V) (U : V → Prop) := ∀ i, U i → Good G U i

def Forced (G : Graph V) (k : Nat) (i : V) :=
  ∃ a b, G.src i a ∧ G.dst i b ∧ a+b ≤ k

def Miss (G : Graph V) (U : V → Prop) (k : Nat) := ∃ i, U i ∧ Forced G k i

def Free (G : Graph V) (U : V → Prop) (k : Nat) (i : V) := U i ∧ ¬Forced G k i

def Last (G : Graph V) (k : Nat) (i j : V) :=
  ∃ w d, G.arc i j w ∧ G.dst j d ∧ w+d = k

/-- Structure of an affordable path once all forced vertices are absent. -/
def FinalHop (G : Graph V) (U : V → Prop) (k : Nat) :=
  ∃ i j, Path G (Free G U k) i 0 ∧ Free G U k j ∧ Last G k i j

variable {G : Graph V} {U : V → Prop} {i j : V} {a b k : Nat}

theorem Path.active (h : Path G U i a) : U i := by
  cases h with
  | src u _ => exact u
  | next _ u _ => exact u

theorem Path.mono {R : V → Prop} (h : Path G U i a) (w : ∀ j, U j → R j) :
    Path G R i a := by
  induction h with
  | src u s => exact .src (w _ u) s
  | next _ u e ih => exact .next ih (w _ u) e

theorem Feasible.mono {R : V → Prop} (h : Feasible G U k) (w : ∀ j, U j → R j) :
    Feasible G R k := by
  obtain ⟨i,a,b,p,d,le⟩ := h
  exact ⟨i,a,b,p.mono w,d,le⟩

theorem miss_path (h : Miss G U k) : Feasible G U k := by
  obtain ⟨i,u,a,b,start,stop,le⟩ := h
  exact ⟨i,a,b,.src u start,stop,le⟩

theorem final_path (h : FinalHop G U k) : Feasible G U k := by
  obtain ⟨i,j,path,free,w,d,edge,stop,eq⟩ := h
  exact ⟨j,0+w,d,.next (path.mono (fun _ x => x.1)) free.1 edge,stop,by omega⟩

/-- Replacing the entire prefix by a start at j costs at most w+1.
    If this would already fit the budget then j was forced. -/
theorem final_hop (ok : Regular G U) (no : ¬ Miss G U k) (h : Feasible G U k) :
    FinalHop G U k := by
  obtain ⟨j,c,d,path,stop,le⟩ := h
  have free (i) (u : U i) : Free G U k i := ⟨u,fun f => no ⟨i,u,f⟩⟩
  cases path with
  | src u s => exact False.elim (no ⟨j,u,_,d,s,stop,le⟩)
  | @next i a j w pre u edge =>
    obtain ⟨s,start,bound⟩ := ok i pre.active j u w edge
    have large : ¬s+d ≤ k := fun cost => no ⟨j,u,s,d,start,stop,cost⟩
    have z : a = 0 := by omega
    subst a
    exact ⟨i,j,pre.mono free,free _ u,w,d,edge,stop,by omega⟩

theorem decomposition (ok : Regular G U) :
    Feasible G U k ↔ Miss G U k ∨ FinalHop G U k := by
  constructor
  · intro h
    by_cases force : Miss G U k
    · exact Or.inl force
    · exact Or.inr (final_hop ok force h)
  · exact fun h => Or.elim h miss_path final_path

/-- A plain unweighted graph. Every vertex has one identity, even when
    it could be reached by a zero edge or a terminal edge. -/
inductive Reach (G : Graph V) (U : V → Prop) (k : Nat) : V → Prop where
  | src {i : V} : U i → G.src i 0 → Reach G U k i
  | next {i j : V} : Reach G U k i → U j → (G.arc i j 0 ∨ Last G k i j) → Reach G U k j

def Uncut (G : Graph V) (U : V → Prop) (k : Nat) :=
  ∃ i d, Reach G (Free G U k) k i ∧ G.dst i d ∧ d ≤ k

theorem zero_reach (p : Path G U i a) (z : a = 0) : Reach G U k i := by
  induction p with
  | src u s => exact .src u (z ▸ s)
  | @next i a j w _ u edge ih =>
    have wz : w = 0 := by omega
    exact .next (ih (by omega)) u (Or.inl (wz ▸ edge))

theorem final_uncut (h : FinalHop G U k) : Uncut G U k := by
  obtain ⟨i,j,zero,u,w,d,edge,stop,eq⟩ := h
  exact ⟨j,d,.next (zero_reach zero rfl) u (Or.inr ⟨w,d,edge,stop,eq⟩),stop,by omega⟩

/-- The first terminal edge already yields a valid witness. Any further
    continuation in the unweighted graph can be ignored. -/
theorem reach_prefix (h : Reach G U k j) : Path G U j 0 ∨ Feasible G U k := by
  induction h with
  | src u s => exact Or.inl (.src u s)
  | @next i j _ u edge ih =>
    rcases ih with path | yes
    · rcases edge with zero | ⟨w,d,edge,stop,eq⟩
      · exact Or.inl (.next path u zero)
      · exact Or.inr ⟨j,0+w,d,.next path u edge,stop,by omega⟩
    · exact Or.inr yes

theorem uncut_path (h : Uncut G U k) : Feasible G U k := by
  obtain ⟨i,d,reach,stop,le⟩ := h
  refine Feasible.mono (U := Free G U k) ?_ (fun _ u => u.1)
  rcases reach_prefix reach with path | yes
  · exact ⟨i,0,d,path,stop,by omega⟩
  · exact yes

theorem cut_iff (ok : Regular G U) :
    Feasible G U k ↔ Miss G U k ∨ Uncut G U k := by
  constructor
  · intro yes
    exact ((decomposition ok).mp yes).imp_right final_uncut
  · exact fun h => Or.elim h miss_path uncut_path

#print axioms decomposition
#print axioms cut_iff
end Compressed
