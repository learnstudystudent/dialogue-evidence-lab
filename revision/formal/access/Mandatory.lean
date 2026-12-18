import AccessCriterion

namespace Access
open List Marked Confirm
variable {E V K T : Type} [Lean.Grind.Field K] [DecidableEq V]
variable (D : Marked.System V E K) (p : E → Bool) (target : T → V) (k : Nat)

open Classical in
noncomputable def others (j : V) :=
  D.nodes.filter (fun i => decide (PrivateField D.site p i ∧ i ≠ j))

variable {D p target k} {i j : V}

theorem mem_others :
    i ∈ others D p j ↔ PrivateField D.site p i ∧ i ≠ j := by
  simp [others,D.cover i]

theorem others_allowed (D : Marked.System V E K) (p : E → Bool) (j : V) :
    Allowed D.site p (others D p j) :=
  ⟨List.Pairwise.filter _ D.nd,fun _ h => (mem_others.mp h).1⟩

theorem forced_private (h : Forced D p target k j) : PrivateField D.site p j := by
  obtain ⟨_,_,⟨_,e,eq,pr,_⟩|⟨_,_,_,e,eq,pr,_⟩⟩ := h
  · exact ⟨e,pr,eq⟩
  · exact ⟨e,pr,eq⟩

/-- A residual path requires at least two different private sites: a
    nonzero source and an arrival whose own private residual is zero. -/
theorem no_residual_single : ¬ Residual D p target k (others D p j) := by
  intro h
  obtain ⟨e,u,s,route,_,_,zero⟩ := residual_route h
  have same (f : E) (mem : f ∈ e::u) : D.site f = j := by
    obtain ⟨pr,left,_⟩ := route.2 f mem
    exact Classical.byContradiction (fun ne => left
      (mem_others.mpr ⟨⟨f,pr,rfl⟩,ne⟩))
  cases u with
  | nil => exact route.1 zero
  | cons f u =>
    have step : D.W f e ≠ 0 := route.1.1
    have equal := (same f (List.mem_cons_of_mem _ List.mem_cons_self)).trans
      (same e List.mem_cons_self).symm
    exact Nat.ne_of_lt (D.W_forward step) (congrArg D.rank equal)

theorem singleton_iff (access : Local D p target k) (j : V) :
    Discrepancy D p target k (others D p j) ↔ Forced D p target k j := by
  rw [discrepancy_iff access]
  constructor
  · rintro (⟨i,must,out⟩|path)
    · have same : i = j := Classical.byContradiction
        (fun ne => out (mem_others.mpr ⟨forced_private must,ne⟩))
      exact same ▸ must
    · exact False.elim (no_residual_single path)
  · intro must
    exact Or.inl ⟨j,must,fun mem => (mem_others.mp mem).2 rfl⟩

theorem mandatory_iff (access : Local D p target k) (j : V) :
    Forced D p target k j ↔
      ∀ A, Allowed D.site p A → Enough D p target k A → j ∈ A := by
  constructor
  · intro force A _ ok
    exact ((cut_iff access A).mp ok).1 j force
  · intro all
    apply Classical.byContradiction
    intro no
    have ok : Enough D p target k (others D p j) :=
      enough_iff.mpr (fun hit => no ((singleton_iff access j).mp hit))
    exact (mem_others.mp (all _ (others_allowed _ _ _) ok)).2 rfl

#print axioms no_residual_single
#print axioms singleton_iff
#print axioms mandatory_iff
end Access
