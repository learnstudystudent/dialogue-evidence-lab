import Hitting

namespace Access
open List Marked Confirm
variable {E V K T : Type} [Lean.Grind.Field K]

/-- The prefix ending at private event e, with e separated from all
    earlier events. Lists are stored newest first throughout. -/
def Head (r : E → K) (W : E → E → K) (e : E) : List E → Prop
  | [] => r e ≠ 0
  | f::u => W f e ≠ 0 ∧ Head r W f u

theorem live_head (r : E → K) (W : E → E → K) (h : E → K) (e : E) (u : List E) :
    Live r W h (e::u) ↔ Head r W e u ∧ h e ≠ 0 := by
  induction u generalizing h e with
  | nil => rfl
  | cons f u ih =>
    rw [Live,ih,Head]
    grind

variable [DecidableEq V] (D : Marked.System V E K)

/-- The first event of a transition is interchangeable with any other
    event at its site. This follows from the original structural formula. -/
noncomputable def gain (j : V) (e : E) : K :=
  D.dot (D.H j) (fun i => D.replace e i - D.A i (D.site e))

theorem gain_eq (f e : E) : gain D (D.site f) e = D.W f e := rfl

/-- Continuation from a field, ending at a nonzero output gain. -/
def Tail (h : V → K) (j : V) : List E → Prop
  | [] => h j ≠ 0
  | e::s => h (D.site e) ≠ 0 ∧ Tail (fun i => gain D i e) j s

theorem split_live (h : V → K) (e : E) (s u : List E) :
    Live D.r D.W (fun f => h (D.site f)) (s ++ e::u) ↔
      Tail D h (D.site e) s ∧ Head D.r D.W e u := by
  induction s generalizing h with
  | nil =>
    rw [nil_append,live_head,Tail]
    exact and_comm
  | cons f s ih =>
    have cons (g : E → K) :
        Live D.r D.W g (f :: (s ++ e::u)) ↔
          Live D.r D.W (fun i => D.W i f) (s ++ e::u) ∧ g f ≠ 0 := by
      cases s <;> rfl
    rw [cons_append,cons,Tail]
    have sub := ih (fun i => gain D i f)
    simp only [gain_eq] at sub
    rw [sub]
    grind

theorem live_ordered (h : E → K) (s : List E) (live : Live D.r D.W h s) :
    D.Ordered s := by
  induction s generalizing h with
  | nil => simp [Marked.System.Ordered]
  | cons e s ih =>
    cases s with
    | nil => simp [Marked.System.Ordered]
    | cons f u =>
      rw [Live] at live
      have earlier := ih _ live.1
      have step : D.W f e ≠ 0 := ((live_head _ _ _ _ _).mp live.1).2
      have lt := D.W_forward step
      apply List.pairwise_cons.mpr
      refine ⟨?_,earlier⟩
      intro a mem
      rcases List.mem_cons.mp mem with eq | m
      · exact eq.symm ▸ lt
      · exact Nat.lt_trans ((List.pairwise_cons.mp earlier).1 a m) lt

def Public (p : E → Bool) (s : List E) := ∀ e ∈ s, p e = false
def Private (p : E → Bool) (s : List E) := ∀ e ∈ s, p e = true

variable {p : E → Bool} {s u : List E} {e : E}

theorem last_private (tag : s.any p = true) :
    ∃ t e u, s = t ++ e::u ∧ Public p t ∧ p e = true := by
  induction s with
  | nil => contradiction
  | cons f s ih =>
    cases pr : p f with
    | true => exact ⟨[],f,s,rfl,fun _ h => False.elim (List.not_mem_nil h),pr⟩
    | false =>
      obtain ⟨t,e,u,eq,pub,pe⟩ := ih (by simpa [pr] using tag)
      refine ⟨f::t,e,u,by simp [eq],?_,pe⟩
      intro i mem
      rcases List.mem_cons.mp mem with h | h
      · exact h.symm ▸ pr
      · exact pub i h

theorem keep_public (a : Public p s) : shared p s = s := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    have keep := ih (fun f m => a f (List.mem_cons_of_mem _ m))
    unfold shared at *
    simp [a e List.mem_cons_self,keep]

theorem no_shared : shared p u = [] ↔ Private p u := by
  constructor
  · intro a i mem
    cases h : p i with
    | true => rfl
    | false =>
      have inside : i ∈ shared p u := List.mem_filter.mpr ⟨mem,by simp [h]⟩
      rw [a] at inside
      contradiction
  · intro pr
    induction u with
    | nil => rfl
    | cons f u ih =>
      have tail := ih (fun g m => pr g (List.mem_cons_of_mem _ m))
      unfold shared at *
      simp [pr f List.mem_cons_self,tail]

theorem count_split (a : Public p s) (pe : p e = true) :
    (shared p (s ++ e::u)).length = s.length + (shared p u).length := by
  have kept := keep_public a
  unfold shared at *
  simp [List.filter_append,kept,pe]

omit [DecidableEq V] in
theorem remaining_split {site : E → V} {A : List V} (a : Public p s) (pe : p e = true) :
    Remaining site p A (s ++ e::u) ↔ site e ∉ A ∧ Remaining site p A u := by
  constructor
  · intro ok
    exact ⟨ok e (List.mem_append_right _ List.mem_cons_self) pe,
      fun f h => ok f (List.mem_append_right _ (List.mem_cons_of_mem _ h))⟩
  · rintro ⟨ne,rem⟩ f h pf
    rcases List.mem_append.mp h with old | earlier
    · rw [a f old] at pf
      contradiction
    · rcases List.mem_cons.mp earlier with eq | mem
      · exact eq.symm ▸ ne
      · exact rem f mem pf

#print axioms split_live
#print axioms live_ordered
end Access
