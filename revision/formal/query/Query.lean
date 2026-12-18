import FieldCriterion

namespace Query
open FieldEffect

variable {V K : Type}

abbrev Q (V : Type) := V × Option V
def Legal (k : Nat) (q : Q V) := (q.2.toList.length < k ∧ q.1 ∉ q.2.toList)

variable [DecidableEq V] [Lean.Grind.Field K] {T : V → Prop} {k d : Nat}

def ask (T : V → Prop) (B : Edges V K) (q : Q V) (x : Subtype T) : K :=
  if q.1 = x.val then 1 else
    if x.val ∈ q.2.toList then 0 else cut B q.2.toList q.1 x.val

theorem ask_single {B : Edges V K} {i t : V} (ht : T t) (ne : i ≠ t) :
    ask T B (i,none) ⟨t,ht⟩ = B i t := by simp [ask,ne,cut]

theorem ask_pair {B : Edges V K} {i j t : V} (ht : T t) (ni : i ≠ t) (nj : j ≠ t) :
    ask T B (i,some j) ⟨t,ht⟩ = B i t - B i j * B j t := by
  simp [ask, ni, Ne.symm nj,cut]

def Graph (B : Edges V K) := ∃ r, Acyclic B r

/-- A deterministic adaptive decision tree with depth at most d.
    A leaf may stop exactly when all remaining models agree on the task.
    Every outgoing branch is indexed only by the returned target vector. -/
inductive Tree (T : V → Prop) (k : Nat) :
    Nat → (Edges V K → Prop) → Prop where
  | done {d S} (solved : ∀ B C, S B → S C → Same B C T k) : Tree T k d S
  | step {d S} (q : Q V) (ok : Legal k q)
      (branches : ∀ a : Subtype T → K, Tree T k d (fun B => S B ∧ ask T B q = a)) :
      Tree T k (d+1) S

def Possible (K : Type) [Lean.Grind.Field K] (T : V → Prop) (k d : Nat) :=
  Tree T k d (Graph (K := K))

theorem batch {S : Edges V K → Prop} (qs : List (Q V))
    (legal : ∀ q ∈ qs, Legal k q)
    (finish : ∀ P : Edges V K → Prop,
        (∀ B, P B → S B) →
        (∀ B C, P B → P C → ∀ q ∈ qs, ask T B q = ask T C q) →
        Tree T k d P) :
    Tree T k (qs.length + d) S := by
  induction qs generalizing S with
  | nil => simpa using finish S (fun _ => id) (by simp)
  | cons q l ih =>
    rw [List.length_cons, Nat.succ_add]
    apply Tree.step q (legal q List.mem_cons_self)
    intro a
    apply ih (fun x hx => legal x (List.mem_cons_of_mem _ hx))
    intro P hsub h
    apply finish P (fun B hb => (hsub B hb).1)
    intro B C hb hc p hp
    rcases List.mem_cons.mp hp with e | m
    · subst p
      exact (hsub B hb).2.trans (hsub C hc).2.symm
    · exact h B C hb hc p m

theorem lower_tree {S : Edges V K → Prop} (p : Tree T k d S)
    (base : Edges V K) (alt : Q V → Edges V K) (tag : Q V → Q V)
    (xs : List (Q V)) (nd : xs.Nodup)
    (inBase : S base) (inAlt : ∀ x ∈ xs, S (alt x))
    (diff : ∀ x ∈ xs, ¬ Same base (alt x) T k)
    (sep : ∀ x ∈ xs, ∀ q, Legal k q → x ≠ tag q → ask T (alt x) q = ask T base q) :
    xs.length ≤ d := by
  induction p generalizing xs with
  | done solved =>
    cases xs with
    | nil => simp
    | cons x l =>
      exact False.elim (diff x List.mem_cons_self
        (solved _ _ inBase (inAlt x List.mem_cons_self)))
  | step q ok _ ih =>
    have sub : ∀ x ∈ xs.erase (tag q), x ∈ xs := fun _ m => List.mem_of_mem_erase m
    have h := ih (ask T base q) (xs.erase (tag q)) (nd.erase _) ⟨inBase, rfl⟩
      (fun x m => ⟨inAlt x (sub x m), sep x (sub x m) q ok
        (by intro e; subst x; exact nd.not_mem_erase m)⟩)
      (fun x m => diff x (sub x m)) (fun x m => sep x (sub x m))
    by_cases mem : tag q ∈ xs
    · rw [List.length_erase_of_mem mem] at h; omega
    · rw [List.erase_of_not_mem mem] at h; omega

end Query
