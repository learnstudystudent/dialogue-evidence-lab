import Equivalence

namespace Confirm
open List Marked

variable {E V T K : Type}

/-- A field counts only through a private action at that field. -/
def Uses (site : E → V) (p : E → Bool) (s : List E) (j : V) :=
  ∃ e ∈ s, p e = true ∧ site e = j

def Touched (site : E → V) (p : E → Bool) (A : List V) (s : List E) :=
  ∃ j ∈ A, Uses site p s j

def Remaining (site : E → V) (p : E → Bool) (A : List V) (s : List E) :=
  ∀ e ∈ s, p e = true → site e ∉ A

def PrivateField (site : E → V) (p : E → Bool) (j : V) :=
  ∃ e, p e = true ∧ site e = j

def Allowed (site : E → V) (p : E → Bool) (A : List V) :=
  A.Nodup ∧ ∀ j ∈ A, PrivateField site p j

variable {site : E → V} {p : E → Bool} {A : List V} {s u : List E}

theorem uses_subset (sub : u <+ s) (j : V) (use : Uses site p u j) : Uses site p s j := by
  obtain ⟨e,mem,pr,eq⟩ := use
  exact ⟨e,sub.subset mem,pr,eq⟩

theorem untouched : Remaining site p A s ↔ ¬Touched site p A s := by
  constructor
  · rintro ok ⟨j,mem,e,inside,pr,rfl⟩
    exact ok e inside pr mem
  · intro h e inside pr mem
    exact h ⟨site e,mem,e,inside,pr,rfl⟩

theorem remaining_closed (site : E → V) (p : E → Bool) (A : List V) :
    Closed (Remaining site p A) :=
  fun {_ _} ok sub e mem => ok e (sub.subset mem)

variable [Lean.Grind.Field K] [DecidableEq V]
variable {D : Marked.System V E K} {F : List E → Prop}
variable {x z : List E → V → K} (target : T → V)

/-- All responses agree on every legal test that remains after deleting
    the confirmed fields' private events. Shared events are untouched. -/
def Sufficient (site : E → V) (p : E → Bool) (F : List E → Prop)
    (target : T → V) (x z : List E → V → K) (A : List V) :=
  ∀ s, F s → Remaining site p A s → ∀ t, x s (target t) = z s (target t)

def Cuts (D : Marked.System V E K) (p : E → Bool) (F : List E → Prop)
    (target : T → V) (A : List V) :=
  ∀ s, D.Certificate p F target s → Touched D.site p A s

omit [DecidableEq V] [Lean.Grind.Field K] in
theorem touches_tests (ok : Sufficient site p F target x z A)
    (test : Changes F target x z s) : Touched site p A s := by
  obtain ⟨legal,t,ne⟩ := test
  exact Classical.byContradiction (fun h => ne (ok s legal (untouched.mpr h) t))

theorem sufficient_iff (closed : Closed F) (h : D.Runs p F x z) (A : List V) :
    Sufficient D.site p F target x z A ↔ Cuts D p F target A := by
  have eq := Marked.System.budget_iff target closed h _ (remaining_closed D.site p A)
  constructor
  · intro ok s cert
    apply Classical.byContradiction
    intro out
    obtain ⟨u,test,kept⟩ := eq.mpr ⟨s,cert,untouched.mpr out⟩
    exact untouched.mp kept (touches_tests target ok test)
  · intro cut s legal kept t
    apply Classical.byContradiction
    intro ne
    obtain ⟨u,cert,left⟩ := eq.mp ⟨s,⟨legal,t,ne⟩,kept⟩
    exact untouched.mp left (cut u cert)

/-- If a symbolic chain cancels in the full experiment, it still contains
    a real separating test. Shrinking never adds private fields. -/
theorem shrink (closed : Closed F) (h : D.Runs p F x z)
    (cert : D.Certificate p F target s) :
    ∃ u, u <+ s ∧ Changes F target x z u ∧
      ∀ j, Uses D.site p u j → Uses D.site p s j := by
  obtain ⟨u,sub,test⟩ :=
    (Marked.System.local_iff target closed h s).mpr ⟨s,Sublist.refl _,cert⟩
  exact ⟨u,sub,test,uses_subset sub⟩

omit [DecidableEq V] in
theorem independent (D : Marked.System V E K) : Closed D.Ordered :=
  fun {_ _} o sub => List.Pairwise.sublist sub o

theorem independent_iff (D : Marked.System V E K) (p : E → Bool) (A : List V) :
    Sufficient D.site p D.Ordered target D.state (fun s => D.state (shared p s)) A ↔
    Cuts D p D.Ordered target A :=
  sufficient_iff target (independent D) (D.state_runs p D.Ordered (fun _ o => o)) A

#print axioms sufficient_iff
#print axioms shrink
#print axioms independent_iff
end Confirm
