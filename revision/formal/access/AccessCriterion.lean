import Paths

namespace Access
open List Marked Confirm
variable {E V K T : Type} [Lean.Grind.Field K] [DecidableEq V]
variable (D : Marked.System V E K) (p : E → Bool) (target : T → V) (k : Nat)

/-- A sufficient menu condition: two different residuals at each event
    site, e.g. shared assignments to 0 and 1 at any nominal baseline. -/
def TwoChoices := ∀ j, (∃ e, D.site e = j) →
  ∃ f g, D.site f = j ∧ D.site g = j ∧ p f = false ∧ p g = false ∧ D.r f ≠ D.r g

def Pins01 := ∀ j, (∃ e, D.site e = j) →
  ∃ f g, D.site f = j ∧ D.site g = j ∧ p f = false ∧ p g = false ∧
    D.r f = 0 - D.b j ∧ D.r g = 1 - D.b j

/-- The two sides are the unique solutions of the original equations
    with all selected and only the shared actions, respectively. -/
def Enough (A : List V) :=
  Sufficient D.site p (Budget D p k) target D.state (fun s => D.state (shared p s)) A

def Discrepancy (A : List V) :=
  ∃ s, Changes (Eligible D p k A) target D.state (fun u => D.state (shared p u)) s

variable {D p target k} {A : List V}

omit [DecidableEq V] in
theorem pins_choices (h : Pins01 D p) : TwoChoices D p := by
  intro j site
  obtain ⟨f,g,a,b,c,d,z,one⟩ := h j site
  refine ⟨f,g,a,b,c,d,?_⟩
  rw [z,one]
  have nz := Lean.Grind.Field.zero_ne_one (α := K)
  grind

omit [DecidableEq V] in
theorem choices_full (h : TwoChoices D p) : Full D p := by
  intro j site
  obtain ⟨f,g,a,b,c,d,ne⟩ := h j site
  by_cases z : D.r f = 0
  · exact ⟨g,b,d,fun eq => ne (z.trans eq.symm)⟩
  · exact ⟨f,a,c,z⟩

theorem original_iff :
    Discrepancy D p target k A ↔ Harmful D p target k A :=
  Marked.System.distinguish_iff target eligible_closed
    (D.state_runs p _ (fun _ h => h.1.1))

theorem enough_iff : Enough D p target k A ↔ ¬ Discrepancy D p target k A := by
  constructor
  · rintro ok ⟨s,⟨legal,kept⟩,t,ne⟩
    exact ne (ok s legal kept t)
  · intro no s legal kept t
    exact Classical.byContradiction (fun ne => no ⟨s,⟨legal,kept⟩,t,ne⟩)

theorem discrepancy_iff (access : Local D p target k) (A : List V) :
    Discrepancy D p target k A ↔ Missed D p target k A ∨ Residual D p target k A :=
  original_iff.trans (path_iff access A)

theorem cut_iff (access : Local D p target k) (A : List V) :
    Enough D p target k A ↔
      (∀ j, Forced D p target k j → j ∈ A) ∧ ¬ Residual D p target k A := by
  rw [enough_iff,discrepancy_iff access]
  constructor
  · intro h
    exact ⟨fun j force => Classical.byContradiction (fun ne => h (Or.inl ⟨j,force,ne⟩)),
           fun reached => h (Or.inr reached)⟩
  · rintro ⟨all,cut⟩ (⟨j,force,out⟩|reached)
    · exact out (all j force)
    · exact cut reached

theorem full_cut (access : Full D p) (A : List V) :
    Enough D p target k A ↔
      (∀ j, Forced D p target k j → j ∈ A) ∧ ¬ Residual D p target k A :=
  cut_iff (full_local access) A

theorem pins_cut (access : Pins01 D p) (A : List V) :
    Enough D p target k A ↔
      (∀ j, Forced D p target k j → j ∈ A) ∧ ¬ Residual D p target k A :=
  full_cut (choices_full (pins_choices access)) A

#print axioms discrepancy_iff
#print axioms cut_iff
#print axioms full_cut
#print axioms pins_cut
end Access
