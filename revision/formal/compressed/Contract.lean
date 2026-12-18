import Lengths

namespace Compressed
variable {V : Type}

/-- Start at i and use zero or more relay vertices, ending at j.
    Each visited relay pays the original edge length into that vertex. -/
inductive Via (G : Graph V) (R : V → Prop) (i : V) : V → Nat → Prop where
  | base : Via G R i i 0
  | next {j a l w} : Via G R i j a → R l → G.arc j l w → Via G R i l (a+w)

def Join (X R : V → Prop) (v : V) := X v ∨ R v

def contract (G : Graph V) (R : V → Prop) : Graph V where
  src j a := G.src j a ∨ ∃ i b w, Path G R i b ∧ G.arc i j w ∧ b+w = a
  arc i j w := ∃ l a b, Via G R i l a ∧ G.arc l j b ∧ a+b = w
  dst i d := ∃ l a b, Via G R i l a ∧ G.dst l b ∧ a+b = d

/-- A marked path must visit X at least once. It ends with a segment of
    only relay vertices after its last chosen X vertex. -/
def Through (G : Graph V) (X R : V → Prop) (k : Nat) :=
  ∃ i a d, Path G (Join X R) i a ∧ X i ∧ (contract G R).dst i d ∧ a+d ≤ k

variable {G : Graph V} {R X U : V → Prop} {i j : V} {a b k : Nat}

theorem Via.push (via : Via G R i j b) (start : Path G U i a)
    (inc : ∀ v, R v → U v) : Path G U j (a+b) := by
  induction via with
  | base => exact start
  | next _ mem edge ih =>
    rw [←Nat.add_assoc]
    exact .next ih (inc _ mem) edge

theorem expand (h : Path (contract G R) X i a) : Path G (Join X R) i a := by
  induction h with
  | src x start =>
    rcases start with src | ⟨i,b,w,path,edge,rfl⟩
    · exact .src (Or.inl x) src
    · exact .next (path.mono fun _ h => Or.inr h) (Or.inl x) edge
  | next _ x arc ih =>
    obtain ⟨i,b,w,via,edge,rfl⟩ := arc
    rw [←Nat.add_assoc]
    exact .next (via.push ih (fun _ h => Or.inr h)) (Or.inl x) edge

/-- The invariant separates the case of a relay-only prefix from the
    case in which a contracted path has already visited an X vertex. -/
def Split (G : Graph V) (X R : V → Prop) (j : V) (a : Nat) :=
  Path G R j a ∨
    ∃ i b w, Path (contract G R) X i b ∧ Via G R i j w ∧ b+w = a

theorem finish (h : Split G X R i a) (x : X j) (arc : G.arc i j b) :
    Path (contract G R) X j (a+b) := by
  rcases h with p | ⟨v,s,t,path,via,rfl⟩
  · exact .src x (Or.inr ⟨i,a,b,p,arc,rfl⟩)
  · rw [Nat.add_assoc]
    exact .next path x ⟨i,t,b,via,arc,rfl⟩

theorem split_path (p : Path G (Join X R) j a) : Split G X R j a := by
  induction p with
  | src mem start =>
    rcases mem with x | r
    · exact Or.inr ⟨_,_,0,.src x (Or.inl start),.base,rfl⟩
    · exact Or.inl (.src r start)
  | next _ mem arc ih =>
    rcases mem with x | r
    · exact Or.inr ⟨_,_,0,finish ih x arc,.base,rfl⟩
    · rcases ih with p | ⟨v,s,t,path,via,rfl⟩
      · exact Or.inl (.next p r arc)
      · exact Or.inr ⟨v,s,_,path,.next via r arc,(Nat.add_assoc _ _ _).symm⟩

theorem compress (p : Path G (Join X R) j a) (x : X j) :
    Path (contract G R) X j a := by
  cases p with
  | src _ s => exact .src x (Or.inl s)
  | next h _ e => exact finish (split_path h) x e

theorem through_iff :
    Through G X R k ↔ Feasible (contract G R) X k := by
  constructor
  · rintro ⟨i,a,d,p,x,t,le⟩
    exact ⟨i,a,d,compress p x,t,le⟩
  · rintro ⟨i,a,d,p,t,le⟩
    exact ⟨i,a,d,expand p,p.active,t,le⟩

theorem collapse_iff :
    Feasible G (Join X R) k ↔ Feasible G R k ∨ Feasible (contract G R) X k := by
  constructor
  · rintro ⟨j,a,d,p,t,le⟩
    rcases split_path p with q | ⟨i,b,w,path,via,rfl⟩
    · exact Or.inl ⟨j,a,d,q,t,le⟩
    · exact Or.inr ⟨i,b,w+d,path,⟨j,w,d,via,t,rfl⟩,by omega⟩
  · rintro (only | ⟨i,a,d,path,⟨j,w,v,via,stop,rfl⟩,le⟩)
    · exact only.mono (fun _ h => Or.inr h)
    · exact ⟨j,a+w,v,via.push (expand path) (fun _ h => Or.inr h),stop,by omega⟩

#print axioms through_iff
#print axioms collapse_iff
end Compressed
