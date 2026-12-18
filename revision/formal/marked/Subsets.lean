import Std

namespace Marked
open List
variable {E K T : Type} [Lean.Grind.Field K]

/-- Each position in s is excluded or included exactly once. -/
def zeta (f : List E → K) : List E → K
  | [] => f []
  | e :: s => zeta f s + zeta (fun u => f (e::u)) s

/-- Under vanishing of every proper subsequence, only the full term remains. -/
theorem isolate (s : List E) (f : List E → K)
    (h : ∀ u, u <+ s → u.length < s.length → f u = 0) : zeta f s = f s := by
  induction s generalizing f with
  | nil => rfl
  | cons e s ih =>
    have all (u : List E) (sub : u <+ s) : f u = 0 :=
      h u (sub.cons e) (Nat.lt_succ_of_le sub.length_le)
    have z := ih f (fun u sub _ => all u sub)
    have keep := ih (fun u => f (e::u)) (fun u sub lt =>
        h _ (sub.cons_cons e) (Nat.succ_lt_succ lt))
    rw [zeta,z,all s (Sublist.refl _),keep]
    grind

theorem zeta_zero {s : List E} {f : List E → K}
    (h : ∀ u, u <+ s → f u = 0) : zeta f s = 0 :=
  (isolate s f (fun u sub _ => h u sub)).trans (h s (Sublist.refl _))

theorem invert_zero {s : List E} {f : List E → K}
    (h : ∀ u, u <+ s → zeta f u = 0) : f s = 0 := by
  induction s using (measure List.length).wf.induction with
  | h s ih =>
    have vanish : ∀ u, u <+ s → u.length < s.length → f u = 0 :=
      fun u sub lt => ih u lt (fun v hv => h v (hv.trans sub))
    exact (isolate s f vanish).symm.trans (h s (Sublist.refl _))

def Closed (F : List E → Prop) := ∀ ⦃s u⦄, F s → u <+ s → F u

def Active (f : T → List E → K) (s : List E) := ∃ t, f t s ≠ 0

def Hit (F : List E → Prop) (f : T → List E → K) (s : List E) :=
  F s ∧ Active f s

def Minimal (F : List E → Prop) (f : T → List E → K) (s : List E) :=
  Hit F f s ∧ ∀ u, u <+ s → u ≠ s → ¬Hit F f u

variable {F : List E → Prop} {g f : T → List E → K}

def Expansion (F : List E → Prop) (g f : T → List E → K) :=
  ∀ s, F s → ∀ t, g t s = zeta (f t) s

theorem below (closed : Closed F) (exp : Expansion F g f) (s : List E) :
    (∃ u, u <+ s ∧ Hit F g u) ↔ (∃ u, u <+ s ∧ Hit F f u) := by
  constructor
  · rintro ⟨u,sub,ok,t,nz⟩
    apply Classical.byContradiction
    intro h
    apply nz
    rw [exp u ok t]
    apply zeta_zero
    intro v hv
    exact Classical.byContradiction (fun ne =>
      h ⟨v,hv.trans sub,closed ok hv,t,ne⟩)
  · rintro ⟨u,sub,ok,t,nz⟩
    apply Classical.byContradiction
    intro h
    apply nz
    apply invert_zero
    intro v hv
    have legal := closed ok hv
    rw [←exp v legal]
    exact Classical.byContradiction (fun ne =>
      h ⟨v,hv.trans sub,legal,t,ne⟩)

theorem exists_iff (closed : Closed F) (exp : Expansion F g f) :
    (∃ s, Hit F g s) ↔ ∃ s, Hit F f s := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨u,_,hu⟩ := (below closed exp s).mp ⟨s,Sublist.refl _,h⟩
    exact ⟨u,hu⟩
  · rintro ⟨s,h⟩
    obtain ⟨u,_,hu⟩ := (below closed exp s).mpr ⟨s,Sublist.refl _,h⟩
    exact ⟨u,hu⟩

theorem minimal_transfer
    (same : ∀ s, (∃ u, u <+ s ∧ Hit F g u) ↔ (∃ u, u <+ s ∧ Hit F f u))
    {s : List E} (h : Minimal F g s) : Minimal F f s := by
  have only (u : List E) (sub : u <+ s) (hit : Hit F f u) : u = s := by
    obtain ⟨v,hv,yes⟩ := (same u).mpr ⟨u,Sublist.refl _,hit⟩
    have eq : v = s := Classical.byContradiction (fun ne =>
      h.2 v (hv.trans sub) ne yes)
    exact sub.eq_of_length_le (eq ▸ hv.length_le)
  obtain ⟨u,hu,hit⟩ := (same s).mp ⟨s,Sublist.refl _,h.1⟩
  exact ⟨only u hu hit ▸ hit, fun v hv ne good => ne (only v hv good)⟩

theorem minimal_iff (closed : Closed F) (exp : Expansion F g f) (s : List E) :
    Minimal F g s ↔ Minimal F f s :=
  ⟨minimal_transfer (below closed exp),minimal_transfer (fun u => (below closed exp u).symm)⟩

theorem isolated_value (closed : Closed F) (exp : Expansion F g f) {s : List E}
    (h : Minimal F f s) (t : T) : g t s = f t s := by
  rw [exp s h.1.1]
  apply isolate
  intro u hu lt
  have ne : u ≠ s := fun eq => (Nat.ne_of_lt lt) (congrArg List.length eq)
  exact Classical.byContradiction (fun nz => h.2 u hu ne ⟨closed h.1.1 hu,t,nz⟩)

#print axioms exists_iff
#print axioms minimal_iff
#print axioms isolated_value
end Marked
