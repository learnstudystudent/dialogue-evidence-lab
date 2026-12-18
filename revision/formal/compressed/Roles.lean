import Shortest
import AccessCriterion

namespace Compressed
open List Marked Confirm

abbrev Role (V : Type) := V × Bool
variable {E V K T : Type} [Lean.Grind.Field K] [DecidableEq V]

def Common (x : Role V) := x.2 = false
def fee (p : E → Bool) (e : E) : Nat := if p e then 0 else 1

variable (D : Marked.System V E K) (p : E → Bool) (target : T → V)
def role (e : E) : Role V := (D.site e,p e)

/-- The raw graph charges one unit when entering a shared event. Private
    entries cost zero units of shared budget. Both roles may coexist at a
    site, but a live walk is strictly increasing in the site rank. -/
def raw : Graph (Role V) where
  src j a := ∃ e, role D p e = j ∧ D.r e ≠ 0 ∧ fee p e = a
  arc i j w := ∃ e, role D p e = j ∧ Access.gain D i.1 e ≠ 0 ∧ fee p e = w
  dst j d := d = 0 ∧ ∃ t, D.H j.1 (target t) ≠ 0

def Priv (v : Role V) := v.2 = true ∧ PrivateField D.site p v.1

def Active (A : List V) := Left (Priv D p) (fun i => i.1 ∈ A)

def compressed := shortest (contract (raw D p target) Common)

variable {D p} {e : E} {A : List V} {u : List E}

omit [DecidableEq V] in
theorem role_allowed :
    Join (Active D p A) Common (role D p e) ↔ (p e = true → D.site e ∉ A) := by
  constructor
  · rintro (h | h) pr
    · exact h.2
    · change p e = false at h
      rw [pr] at h
      contradiction
  · intro h
    cases eq : p e with
    | false => exact Or.inr eq
    | true => exact Or.inl ⟨⟨eq,e,eq,rfl⟩,h eq⟩

theorem count_fee (p : E → Bool) (e : E) (u : List E) :
    (shared p (e::u)).length = (shared p u).length + fee p e := by
  cases eq : p e <;> simp [shared,fee,eq]

theorem path_of_head (head : Access.Head D.r D.W e u)
    (rem : Remaining D.site p A (e::u)) :
    Path (raw D p target) (Join (Active D p A) Common)
      (role D p e) (shared p (e::u)).length := by
  induction u generalizing e with
  | nil =>
    rw [count_fee]
    have allow := role_allowed.mpr (rem e List.mem_cons_self)
    exact .src allow ⟨e,rfl,head,by simp [shared]⟩
  | cons f u ih =>
    rw [count_fee]
    obtain ⟨edge,head⟩ := head
    have sub := ih head (fun i mem => rem i (List.mem_cons_of_mem _ mem))
    exact .next sub (role_allowed.mpr (rem e List.mem_cons_self)) ⟨e,rfl,edge,rfl⟩

variable {target} {v w : Role V} {a : Nat}

theorem head_of_path (h : Path (raw D p target) (Join (Active D p A) Common) v a) :
    ∃ e u, role D p e = v ∧ Access.Head D.r D.W e u ∧
      Remaining D.site p A (e::u) ∧ (shared p (e::u)).length = a := by
  induction h with
  | src mem start =>
    obtain ⟨e,rfl,nz,rfl⟩ := start
    refine ⟨e,[],rfl,nz,?_,by rw [count_fee]; simp [shared]⟩
    intro f fm
    have eq := List.mem_singleton.mp fm
    subst f
    exact role_allowed.mp mem
  | next _ mem arc ih =>
    obtain ⟨f,u,rfl,head,rest,rfl⟩ := ih
    obtain ⟨e,rfl,nz,rfl⟩ := arc
    refine ⟨e,f::u,rfl,⟨nz,head⟩,?_,count_fee _ _ _⟩
    intro i inside
    rcases List.mem_cons.mp inside with eq | h
    · subst i
      exact role_allowed.mp mem
    · exact rest i h

theorem via_of_tail (target : T → V) (h : V → K) (s : List E)
    (pub : Access.Public p s) (tail : Access.Tail D h v.1 s) :
    ∃ w, Via (raw D p target) Common v w s.length ∧ h w.1 ≠ 0 := by
  induction s generalizing h with
  | nil => exact ⟨v,.base,tail⟩
  | cons e s ih =>
    obtain ⟨last,tail⟩ := tail
    obtain ⟨w,via,nz⟩ := ih _ (fun i m => pub i (List.mem_cons_of_mem _ m)) tail
    exact ⟨role D p e,.next via (pub e List.mem_cons_self)
      ⟨e,rfl,nz,by simp [fee,pub e List.mem_cons_self]⟩,last⟩

theorem tail_of_via (via : Via (raw D p target) Common v w a)
    (h : V → K) (last : h w.1 ≠ 0) :
    ∃ s, Access.Public p s ∧ Access.Tail D h v.1 s ∧ s.length = a := by
  induction via generalizing h with
  | base => exact ⟨[],by simp [Access.Public],last,rfl⟩
  | next _ pub edge ih =>
    obtain ⟨e,rfl,nz,rfl⟩ := edge
    change p e = false at pub
    obtain ⟨s,all,tail,rfl⟩ := ih (fun i => Access.gain D i e) nz
    refine ⟨e::s,?_,⟨last,tail⟩,by simp [fee,pub]⟩
    intro f mem
    rcases List.mem_cons.mp mem with eq | m
    · exact eq.symm ▸ pub
    · exact all f m

#print axioms path_of_head
#print axioms head_of_path
#print axioms via_of_tail
#print axioms tail_of_via
end Compressed
