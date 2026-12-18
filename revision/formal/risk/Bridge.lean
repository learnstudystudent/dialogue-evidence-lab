import Std

namespace Risk
variable {I V U O S : Type} [LT S]
abbrev Table (I V : Type) := I → V

def Same (obs : Table I V → U → O) (allow : U → Prop) (a b : Table I V) :=
  ∀ u, allow u → obs a u = obs b u

def HighError (d y : Table I V) (s : I → S) (q : S) (i : I) :=
  q < s i ∧ d i ≠ y i

def Eligible (d y : Table I V) (s : I → S) (q : S) (P : I → Prop) :=
  ∀ i, P i → HighError d y s q i

open Classical in
/-- Insert the chosen draft errors into the labelled table. -/
noncomputable def corrupt (d y : Table I V) (P : I → Prop) : Table I V :=
  fun i => if P i then d i else y i

open Classical in
/-- Low positions use the true value. High positions use the draft
    unless that particular error was corrected. -/
noncomputable def mixed (d y : Table I V) (s : I → S) (q : S)
    (fixed : I → Prop) : Table I V :=
  fun i => if q < s i ∧ ¬ fixed i then d i else y i

def Hazard (obs : Table I V → U → O) (allow : U → Prop)
    (d y : Table I V) (s : I → S) (q : S) :=
  ∃ P, Eligible d y s q P ∧ (∃ i, P i) ∧
    ∃ u, allow u ∧ obs (corrupt d y P) u ≠ obs y u

def Robust (obs : Table I V → U → O) (allow : U → Prop)
    (d y : Table I V) (s : I → S) (q : S) :=
  ∀ fixed, Eligible d y s q fixed → Same obs allow (mixed d y s q fixed) y

variable {obs : Table I V → U → O} {allow : U → Prop}
variable {d y a : Table I V} {s : I → S} {q : S}

theorem no_hazard_iff : ¬ Hazard obs allow d y s q ↔ Robust obs allow d y s q := by
  constructor
  · intro safe fixed _ u permitted
    let P := fun i => HighError d y s q i ∧ ¬fixed i
    have eq : mixed d y s q fixed = corrupt d y P := by
      funext i
      simp only [mixed,corrupt,P,HighError]
      grind
    rw [eq]
    by_cases used : ∃ i, P i
    · exact Classical.byContradiction (fun ne =>
        safe ⟨P,fun _ mem => mem.1,used,u,permitted,ne⟩)
    · have all : corrupt d y P = y := by
        funext i
        exact ite_eq_right (fun mem => used ⟨i,mem⟩)
      rw [all]
  · rintro robust ⟨P,eligible,_,u,permitted,ne⟩
    let fixed := fun i => HighError d y s q i ∧ ¬ P i
    have eq : mixed d y s q fixed = corrupt d y P := by
      funext i
      have localError : P i → q < s i ∧ d i ≠ y i := eligible i
      simp only [mixed,corrupt,fixed,HighError]
      grind
    have same := robust fixed (fun _ mem => mem.1) u permitted
    exact ne (eq ▸ same)

theorem all_low_true (safe : ¬ Hazard obs allow d y s q) :
    Same obs allow (mixed d y s q (fun _ => False)) y :=
  no_hazard_iff.mp safe _ (fun _ h => False.elim h)

/-- A stopping certificate quantifies over arbitrary completions at
    unconfirmed low positions. It makes no reference to the hidden truth. -/
def Stable (obs : Table I V → U → O) (allow : U → Prop) (s : I → S) (q : S)
    (asked : I → Prop) (a : Table I V) :=
  ∀ z, (∀ i, q < s i ∨ asked i → z i = a i) → Same obs allow a z

/-- Only truthful low replies, optional correction of high errors and
    the stated completion certificate are needed at deployment. -/
theorem transfer (safe : ¬ Hazard obs allow d y s q) {asked : I → Prop}
    (stable : Stable obs allow s q asked a)
    (honest : ∀ i, asked i → ¬q < s i → a i = y i)
    (high : ∀ i, q < s i → a i = d i ∨ a i = y i) :
    Same obs allow a y := by
  let fixed := fun i => HighError d y s q i ∧ a i = y i
  have robust := no_hazard_iff.mp safe fixed (fun _ h => h.1)
  have kept (i : I) (h : q < s i ∨ asked i) : mixed d y s q fixed i = a i := by
    by_cases top : q < s i
    · have choice := high i top
      simp only [mixed,fixed,HighError]
      grind
    · have eq := honest i (h.resolve_left top) top
      simp [mixed,top,eq]
  intro u allowed
  exact (stable _ kept u allowed).trans (robust u allowed)

#print axioms no_hazard_iff
#print axioms all_low_true
#print axioms transfer
end Risk
