import Edits

namespace Marked
open List

variable {E V K T : Type} [Lean.Grind.Field K]

def InclusionMinimal (P : List E → Prop) (s : List E) :=
  P s ∧ ∀ u, u <+ s → u ≠ s → ¬ P u

/-- Distinguish by at least one of the selected output coordinates. -/
def Changes (F : List E → Prop) (target : T → V)
    (x z : List E → V → K) (s : List E) :=
  F s ∧ ∃ t, x s (target t) ≠ z s (target t)

def gap (target : T → V) (x z : List E → V → K) (t : T) (s : List E) :=
  x s (target t) - z s (target t)

theorem changes_eq (F : List E → Prop) (target : T → V) (x z : List E → V → K) :
    Changes F target x z = Hit F (gap target x z) := by
  funext s
  apply propext
  unfold Changes Hit Active gap
  constructor
  · rintro ⟨ok,t,ne⟩
    exact ⟨ok,t,by grind⟩
  · rintro ⟨ok,t,ne⟩
    exact ⟨ok,t,by grind⟩

namespace System
noncomputable section
variable [DecidableEq V] (D : System V E K)
variable (p : E → Bool) (F : List E → Prop) (target : T → V)
variable (x z : List E → V → K)

/-- Every allowed list is in reverse topological order.
    Each event replaces only one site. Only shared events affect z. -/
def Runs (D : System V E K) (p : E → Bool) (F : List E → Prop)
    (x z : List E → V → K) :=
  ∀ s, F s → D.Ordered s ∧ D.Affine s (x s) ∧ D.Affine (shared p s) (z s)

def Contribution (t : T) :=
  marked p (chain D.r D.W (D.terminal (target t)))

/-- A permitted list containing a private event anywhere, with nonzero
    initial residual, every transition and at least one terminal gain. -/
def Certificate (s : List E) :=
  F s ∧ s.any p = true ∧ ∃ t, Live D.r D.W (D.terminal (target t)) s

omit [DecidableEq V] in
theorem ordered_of_runs (h : D.Runs p F x z) (s : List E) (ok : F s) : D.Ordered s :=
  (h s ok).1

theorem state_runs (o : ∀ s, F s → D.Ordered s) :
    D.Runs p F D.state (fun s => D.state (shared p s)) := by
  intro s ok
  exact ⟨o s ok,D.affine_state (o s ok),D.affine_state (D.shared_ordered (o s ok) p)⟩

theorem certificate_eq : D.Certificate p F target = Hit F (D.Contribution p target) := by
  funext s
  apply propext
  unfold Certificate Hit Active Contribution
  constructor
  · rintro ⟨ok,tag,t,live⟩
    exact ⟨ok,t,(marked_live _ _ _ _ _).mpr ⟨tag,live⟩⟩
  · rintro ⟨ok,t,nz⟩
    obtain ⟨tag,live⟩ := (marked_live _ _ _ _ _).mp nz
    exact ⟨ok,tag,t,live⟩

variable {D p F x z}

theorem runs_expansion (h : D.Runs p F x z) :
    Expansion F (gap target x z) (D.Contribution p target) := by
  intro s ok t
  obtain ⟨o,a,b⟩ := h s ok
  exact D.actual_difference o p a b (target t)

/-- Local equivalence inside every envelope, even if the envelope itself
    is not feasible. Only its feasible subsequences are considered. -/
theorem local_iff (closed : Closed F) (h : D.Runs p F x z) (s : List E) :
    (∃ u, u <+ s ∧ Changes F target x z u) ↔
     ∃ u, u <+ s ∧ D.Certificate p F target u := by
  rw [changes_eq,D.certificate_eq]
  exact below closed (runs_expansion target h) s

theorem distinguish_iff (closed : Closed F) (h : D.Runs p F x z) :
    (∃ s, Changes F target x z s) ↔ ∃ s, D.Certificate p F target s := by
  rw [changes_eq,D.certificate_eq]
  exact exists_iff closed (runs_expansion target h)

theorem minimal_certificate (closed : Closed F) (h : D.Runs p F x z) (s : List E) :
    InclusionMinimal (Changes F target x z) s ↔
      InclusionMinimal (D.Certificate p F target) s := by
  rw [changes_eq,D.certificate_eq]
  exact minimal_iff closed (runs_expansion target h) s

theorem certificate_value (closed : Closed F) (h : D.Runs p F x z) {s : List E}
    (m : InclusionMinimal (D.Certificate p F target) s) (t : T) :
    x s (target t) - z s (target t) = chain D.r D.W (D.terminal (target t)) s := by
  have tag := m.1.2.1
  rw [D.certificate_eq] at m
  have val := isolated_value closed (runs_expansion target h) m t
  simpa only [gap,Contribution,marked,tag,ite_true] using val

/-- Any additional downward-closed budget can be imposed, including a
    threshold on a monotone (not necessarily strictly increasing) price. -/
theorem budget_iff (closed : Closed F) (h : D.Runs p F x z)
    (B : List E → Prop) (down : Closed B) :
    (∃ s, Changes F target x z s ∧ B s) ↔
     ∃ s, D.Certificate p F target s ∧ B s := by
  constructor
  · rintro ⟨s,hit,ok⟩
    obtain ⟨u,sub,yes⟩ := (local_iff target closed h s).mp ⟨s,Sublist.refl _,hit⟩
    exact ⟨u,yes,down ok sub⟩
  · rintro ⟨s,hit,ok⟩
    obtain ⟨u,sub,yes⟩ := (local_iff target closed h s).mpr ⟨s,Sublist.refl _,hit⟩
    exact ⟨u,yes,down ok sub⟩

#print axioms state_runs
#print axioms local_iff
#print axioms distinguish_iff
#print axioms minimal_certificate
#print axioms certificate_value
#print axioms budget_iff
end
end System
end Marked
