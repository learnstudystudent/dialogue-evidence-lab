import SiteGraph

namespace Access
open List Marked Confirm
variable {E V K T : Type} [Lean.Grind.Field K] [DecidableEq V]

def Route (D : Marked.System V E K) (p : E → Bool) (target : T → V) (k : Nat)
    (A : List V) (e : E) (u : List E) :=
  Head D.r D.W e u ∧
  ∀ f ∈ e::u, p f = true ∧ Free D p target k A (D.site f)

variable {D : Marked.System V E K} {p : E → Bool} {target : T → V} {k : Nat}
variable {A : List V} {j : V} {e : E} {u : List E}

theorem route_reach (h : Route D p target k A e u) :
    Reach D p target k A (D.site e) := by
  induction u generalizing e with
  | nil =>
    obtain ⟨pr,free⟩ := h.2 e List.mem_cons_self
    exact .start free ⟨e,rfl,pr,h.1⟩
  | cons f u ih =>
    obtain ⟨pr,free⟩ := h.2 e List.mem_cons_self
    obtain ⟨edge,head⟩ := h.1
    have sub : Route D p target k A f u :=
      ⟨head,fun i mem => h.2 i (List.mem_cons_of_mem _ mem)⟩
    exact .step (ih sub) free ⟨e,rfl,pr,edge⟩

theorem reach_route (h : Reach D p target k A j) :
    ∃ e u, D.site e = j ∧ Route D p target k A e u := by
  induction h with
  | start free first =>
    obtain ⟨e,rfl,pr,nz⟩ := first
    refine ⟨e,[],rfl,nz,?_⟩
    intro i mem
    have eq := List.mem_singleton.mp mem
    exact eq.symm ▸ (show p e = true ∧ Free D p target k A (D.site e) from ⟨pr,free⟩)
  | step _ free edge ih =>
    obtain ⟨f,u,rfl,head,prev⟩ := ih
    obtain ⟨e,rfl,pr,nz⟩ := edge
    refine ⟨e,f::u,rfl,⟨nz,head⟩,?_⟩
    intro i mem
    rcases List.mem_cons.mp mem with eq | mem
    · subst i
      exact ⟨pr,free⟩
    · exact prev i mem

theorem residual_route (h : Residual D p target k A) :
    ∃ e u s, Route D p target k A e u ∧ Suffix D p target (D.site e) s ∧
      s.length = k ∧ D.r e = 0 := by
  obtain ⟨j,reach,⟨s,tail,eq⟩,_⟩ := h
  obtain ⟨e,u,rfl,route⟩ := reach_route reach
  obtain ⟨pr,_,notForced⟩ := route.2 e List.mem_cons_self
  refine ⟨e,u,s,route,tail,eq,?_⟩
  exact Classical.byContradiction (fun nz => notForced
    ⟨s,tail,Or.inl ⟨Nat.le_of_eq eq,e,rfl,pr,nz⟩⟩)

theorem residual_chain (h : Residual D p target k A) : Harmful D p target k A := by
  obtain ⟨e,u,s,route,tail,eq,_⟩ := residual_route h
  obtain ⟨pr,left,_⟩ := route.2 e List.mem_cons_self
  have pub : shared p u = [] :=
    no_shared.mpr (fun f m => (route.2 f (List.mem_cons_of_mem _ m)).1)
  have rem : Remaining D.site p A u :=
    fun f m _ => (route.2 f (List.mem_cons_of_mem _ m)).2.1
  exact build tail pr route.1 left rem (by simp [pub,eq])

/-- Once every forced field is removed, the final private action has zero
    residual. It is reached by an incoming edge. Any shorter shared tail
    would force that site, leaving no room for a shared action in front. -/
theorem leftover (access : Local D p target k)
    (covered : ¬ Missed D p target k A) (h : Harmful D p target k A) :
    Residual D p target k A := by
  obtain ⟨s,e,u,tail,pr,head,left,rest,bounds⟩ := unpack h
  have free (i : V) (out : i ∉ A) : Free D p target k A i :=
    ⟨out,fun must => covered ⟨i,must,out⟩⟩
  have unforced := (free _ left).2
  have zero : D.r e = 0 :=
    Classical.byContradiction (fun nz => unforced ⟨s,tail,
      Or.inl ⟨by omega,e,rfl,pr,nz⟩⟩)
  have arrival : ∃ f, D.W f e ≠ 0 := by
    cases u with
    | nil => exact False.elim (head zero)
    | cons f u => exact ⟨f,head.1⟩
  obtain ⟨f,incoming⟩ := arrival
  have least (v : List E) (continuation : Suffix D p target (D.site e) v) :
      k ≤ v.length := by
    apply Nat.le_of_not_lt
    intro short
    exact unforced (access (D.site f) (D.site e) v ⟨f,rfl⟩ ⟨e,rfl,pr,incoming⟩
      continuation short)
  have eq : s.length = k := Nat.le_antisymm (by omega) (least s tail)
  have none : (shared p u).length = 0 := by omega
  have pure := no_shared.mp (List.eq_nil_of_length_eq_zero none)
  refine ⟨D.site e,route_reach ⟨head,?_⟩,⟨s,tail,eq⟩,least⟩
  intro a mem
  rcases List.mem_cons.mp mem with eq | mem
  · subst a
    exact ⟨pr,free _ left⟩
  · exact ⟨pure a mem,free _ (rest a mem (pure a mem))⟩

theorem path_iff (access : Local D p target k) (A : List V) :
    Harmful D p target k A ↔ Missed D p target k A ∨ Residual D p target k A := by
  constructor
  · intro h
    by_cases missing : Missed D p target k A
    · exact Or.inl missing
    · exact Or.inr (leftover access missing h)
  · exact fun h => Or.elim h missed_chain residual_chain

#print axioms route_reach
#print axioms reach_route
#print axioms residual_route
#print axioms path_iff
end Access
