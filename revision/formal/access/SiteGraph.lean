import Spine

namespace Access
open List Marked Confirm
variable {E V K T : Type} [Lean.Grind.Field K] [DecidableEq V]
variable (D : Marked.System V E K) (p : E → Bool) (target : T → V) (k : Nat)

def Suffix (j : V) (s : List E) :=
  Public p s ∧ ∃ t, Tail D (fun i => D.H i (target t)) j s

def Start (j : V) := ∃ e, D.site e = j ∧ p e = true ∧ D.r e ≠ 0

def Step (i j : V) := ∃ e, D.site e = j ∧ p e = true ∧ gain D i e ≠ 0

def Activate (j : V) := ∃ e, D.site e = j ∧ p e = false ∧ D.r e ≠ 0

/-- Sufficient global access. A predecessor in a chain is an event site,
    so a field which never has an event needs no activation option. -/
def Full := ∀ j, (∃ e, D.site e = j) → Activate D p j

/-- Either a private start, or a shared start just before the private
    transition. The shared suffix may be empty in either case. -/
def Forced (j : V) := ∃ s, Suffix D p target j s ∧
  ((s.length ≤ k ∧ Start D p j) ∨
   (s.length < k ∧ ∃ i, Activate D p i ∧ Step D p i j))

/-- Only sites with a short continuation and a possible private arrival
    need this condition. It is automatic at budget zero. -/
def Local :=
  ∀ i j s, (∃ f, D.site f = i) → Step D p i j → Suffix D p target j s →
    s.length < k → Forced D p target k j

/-- Its shortest entirely shared continuation uses exactly k actions. -/
def Boundary (j : V) :=
  (∃ s, Suffix D p target j s ∧ s.length = k) ∧
  (∀ s, Suffix D p target j s → k ≤ s.length)

def Free (A : List V) (j : V) := j ∉ A ∧ ¬ Forced D p target k j

/-- Reachability in a graph whose vertices are sites. A private edge only
    needs a choice of the action at its destination. -/
inductive Reach (A : List V) : V → Prop where
  | start {j} : Free D p target k A j → Start D p j → Reach A j
  | step {i j} : Reach A i → Free D p target k A j → Step D p i j → Reach A j

def Residual (A : List V) := ∃ j, Reach D p target k A j ∧ Boundary D p target k j

def Missed (A : List V) := ∃ j, Forced D p target k j ∧ j ∉ A

def Budget (s : List E) := D.Ordered s ∧ (shared p s).length ≤ k

def Eligible (A : List V) (s : List E) := Budget D p k s ∧ Remaining D.site p A s

def Harmful (A : List V) := ∃ s, D.Certificate p (Eligible D p k A) target s

variable {D p target k} {A : List V}

theorem full_local (h : Full D p) : Local D p target k := by
  intro i j s existsSite edge tail short
  exact ⟨s,tail,Or.inr ⟨short,i,h i existsSite,edge⟩⟩

theorem zero_local : Local D p target 0 :=
  fun _ _ _ _ _ _ lt => False.elim (Nat.not_lt_zero _ lt)

omit [DecidableEq V] in
theorem eligible_closed : Closed (Eligible D p k A) := by
  intro s u ok sub
  refine ⟨⟨List.Pairwise.sublist sub ok.1.1,?_⟩, remaining_closed _ _ _ ok.2 sub⟩
  exact Nat.le_trans (sub.filter _).length_le ok.1.2

theorem build {e : E} {s u : List E}
    (suffix : Suffix D p target (D.site e) s) (pr : p e = true)
    (head : Head D.r D.W e u) (left : D.site e ∉ A)
    (rest : Remaining D.site p A u) (bounds : s.length + (shared p u).length ≤ k) :
    Harmful D p target k A := by
  obtain ⟨pub,t,tail⟩ := suffix
  have live : Live D.r D.W (D.terminal (target t)) (s ++ e::u) :=
    (split_live D (fun i => D.H i (target t)) e s u).mpr ⟨tail,head⟩
  have nd := live_ordered D _ _ live
  have within : (shared p (s ++ e::u)).length ≤ k := by
    rw [count_split pub pr]
    exact bounds
  have legal : Eligible D p k A (s ++ e::u) :=
    ⟨⟨nd,within⟩,(remaining_split pub pr).mpr ⟨left,rest⟩⟩
  exact ⟨_,legal,List.any_eq_true.mpr ⟨e,List.mem_append_right _ List.mem_cons_self,pr⟩,t,live⟩

theorem missed_chain (bad : Missed D p target k A) : Harmful D p target k A := by
  obtain ⟨j,⟨s,tail,one | two⟩,left⟩ := bad
  · obtain ⟨len,e,rfl,pr,nz⟩ := one
    exact build (e:=e) (u:=[]) tail pr nz left (by simp [Remaining]) len
  · obtain ⟨len,i,⟨f,rfl,pub,start⟩,e,rfl,pr,edge⟩ := two
    have head : Head D.r D.W e [f] := ⟨edge,start⟩
    exact build tail pr head left (by simp [Remaining,pub]) (by simp [shared,pub]; omega)

theorem unpack (bad : Harmful D p target k A) :
    ∃ s e u, Suffix D p target (D.site e) s ∧ p e = true ∧ Head D.r D.W e u ∧
      D.site e ∉ A ∧ Remaining D.site p A u ∧ s.length + (shared p u).length ≤ k := by
  obtain ⟨l,⟨⟨_,cost⟩,rem⟩,tag,t,live⟩ := bad
  obtain ⟨s,e,u,rfl,pub,pr⟩ := last_private tag
  obtain ⟨tail,head⟩ := (split_live D (fun i => D.H i (target t)) e s u).mp live
  obtain ⟨left,rest⟩ := (remaining_split pub pr).mp rem
  rw [count_split pub pr] at cost
  exact ⟨s,e,u,⟨pub,t,tail⟩,pr,head,left,rest,cost⟩

#print axioms full_local
#print axioms missed_chain
#print axioms unpack
end Access
