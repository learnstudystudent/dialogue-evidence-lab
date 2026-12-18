import Structure

namespace Batch.Structural
variable {m : Nat} {K : Type}

/-- Raw simultaneous assignments of width at most two. No sort order or
    nonzero requirement, and the target can be assigned directly. -/
structure Ask (m : Nat) (K : Type) where
  pins : List (Vertex m)
  nd : pins.Nodup
  width : pins.length ≤ 2
  u : Vertex m → K

def normalize (u : Vertex m → K) : List (Vertex m) → Option (Probe m K)
  | [some i] => some (.single i (u (some i)))
  | [some i,some j] =>
    if h : i.val < j.val then some (.pair ⟨i,j,h⟩ (u (some i)) (u (some j)))
    else if g : j.val < i.val then some (.pair ⟨j,i,g⟩ (u (some j)) (u (some i)))
    else none
  | _ => none

def simple (q : Ask m K) : Option (Probe m K) := normalize q.u q.pins

def embed : Probe m K → Ask m K
  | .single i x => ⟨[some i],by simp,by simp,fun _ => x⟩
  | .pair e x y =>
    ⟨[some e.i,some e.j], by have := e.lt; simp; omega,by simp,
     fun j => if j = some e.i then x else y⟩

theorem simple_embed (q : Probe m K) : simple (embed q) = some q := by
  cases q with
  | single => rfl
  | pair e x y =>
    have j : e.j ≠ e.i := by have := e.lt; omega
    simp [simple,embed,normalize,e.lt,j]

variable [Lean.Grind.Field K]

/-- Uninformative probes have answers fixed in advance. -/
def fixed (q : Ask m K) := if none ∈ q.pins then q.u none else 0

def raw (M : Model m K) (q : Ask m K) : K :=
  match simple q with
  | some p => answer M p
  | none => fixed q

theorem raw_embed (M : Model m K) (q : Probe m K) :
    raw M (embed q) = answer M q := by
  simp [raw,simple_embed]

variable {B : Matrix m K} {r : Vertex m → Nat}

theorem two (h : FieldEffect.Acyclic B r) (i j : Fin m) (ne : i ≠ j) (u : Vertex m → K) :
    FieldEffect.answer B [some i,some j] u none =
    B (some i) none * u (some i) + B (some j) none * u (some j) -
    (B (some i) (some j) * B (some j) none * u (some i) +
     B (some j) (some i) * B (some i) none * u (some j)) := by
  have hi := FieldEffect.erase_early h [some i,some j] (some i) (some i) none (Nat.le_refl _)
  have hj := FieldEffect.erase_early h [some i,some j] (some j) (some j) none (Nat.le_refl _)
  simp [FieldEffect.answer,FieldEffect.total,hi,hj,ne]
  simp only [FieldEffect.cut]
  grind

theorem raw_project (h : FieldEffect.Acyclic B r) (q : Ask m K) :
    raw (project B) q = FieldEffect.answer B q.pins q.u none := by
  rcases q with ⟨l,nd,small,u⟩
  match l with
  | [] => simp [raw,simple,normalize,fixed,FieldEffect.answer,FieldEffect.total]
  | [none] => simp [raw,simple,normalize,fixed,FieldEffect.answer]
  | [some i] =>
    have diag := FieldEffect.back_zero h (Nat.le_refl (r (some i)))
    simp [raw,simple,normalize,answer,project,FieldEffect.answer,
          FieldEffect.total,FieldEffect.cut,diag]
    grind
  | [none,_] => simp [raw,simple,normalize,fixed,FieldEffect.answer]
  | [some _,none] => simp [raw,simple,normalize,fixed,FieldEffect.answer]
  | [some i,some j] =>
    have ne : i ≠ j := by simpa using nd
    simp only [raw,simple,normalize,two h i j ne]
    by_cases g : i.val < j.val
    · simp only [dite_eq_left g,answer,project]
    · have lt : j.val < i.val := by omega
      simp only [dite_eq_right g,dite_eq_left lt,answer,project]
      grind
  | _::_::_::_ => simp at small

/-- Legality is stated directly in terms of the structural linear equations.
    No a,L representation or input ordering is assumed. -/
def Legal (f : Ask m K → K) : Prop :=
  ∃ (A : Matrix m K) (r : Vertex m → Nat), FieldEffect.Acyclic A r ∧
    ∀ q, ∃ y, FieldEffect.Solves (nodes m) A q.pins q.u y ∧ f q = y none

theorem realization {M : Model m K} (v : Valid M) : Legal (raw M) := by
  obtain ⟨r,t,h⟩ := v
  have ac := expand_acyclic h
  have exp := FieldEffect.realize ac _ (nodes_nd m) all_nodes
  refine ⟨_,_,FieldEffect.cut_acyclic ac (nodes m),fun q => ⟨_,
    FieldEffect.answer_solves ac exp q.pins q.u q.nd,?_⟩⟩
  have p := raw_project ac q
  rwa [recover (M:=M) ⟨r,t,h⟩] at p

theorem representation {f : Ask m K → K} :
    Legal f ↔ ∃ M, Valid M ∧ f = raw M := by
  constructor
  · rintro ⟨A,r,h,s⟩
    have ac := FieldEffect.induced_acyclic h (nodes m)
    refine ⟨_,project_valid ac,?_⟩
    funext q
    obtain ⟨y,sol,eq⟩ := s q
    have z := FieldEffect.answer_solves ac (FieldEffect.induced_eq h _) q.pins q.u q.nd
    rw [raw_project ac,eq,FieldEffect.unique_solution h sol z]
  · rintro ⟨_,v,rfl⟩
    exact realization v

#print axioms raw_project
#print axioms realization
#print axioms representation
end Batch.Structural
