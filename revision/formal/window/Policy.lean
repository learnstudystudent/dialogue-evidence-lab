import Needed

namespace Window

/-- A deterministic adaptive strategy. Every next query and final output
    may depend arbitrarily on earlier replies. Repeats are allowed. -/
inductive Plan (α β : Type) where
  | done (answer : β)
  | ask (i : Nat) (next : Option α → Plan α β)

variable {α β : Type}

def run (x : History α) : Plan α β → List Nat × β
  | .done b => ([],b)
  | .ask i next =>
    let tail := run x (next (label x i))
    (i::tail.1,tail.2)

/-- A single decoder must handle all allowed distinct deletion sets and
    all candidate histories. No constraint on how the answer is encoded. -/
def Correct (F : History α → Prop) (k : Nat) (T : Plan α β) :=
  ∃ decode : β → List Nat → Option (Event α),
    ∀ x, F x → ∀ D : List Nat, D.Nodup → D.length ≤ k →
      decode (run x T).2 D = response x D

def prepend (x : Option α) : Plan α (History α) → Plan α (History α)
  | .done b => .done (x::b)
  | .ask i next => .ask i (fun v => prepend x (next v))

theorem run_prepend (x : History α) (a : Option α) (T : Plan α (History α)) :
    run x (prepend a T) = ((run x T).1,a::(run x T).2) := by
  induction T with
  | done => rfl
  | ask i next ih => simp only [prepend,run,ih]

/-- Actual decision tree, constructed only from the draft, budget and
    fixed confidence mask. It has no access to the truth before a reply. -/
def policy (low : Low) : Nat → Nat → History α → Plan α (History α)
  | 0,_,d => .done d
  | _+1,_,[] => .done []
  | n+1,p,a::ds =>
    if low p then .ask p (fun v => prepend v (policy low (spend n v) (p+1) ds))
    else prepend a (policy low (spend n a) (p+1) ds)

def strategy (low : Low) (k : Nat) (d : History α) :=
  policy low (k+1) 0 d

theorem run_policy (low : Low) (n p : Nat) (d x xs : History α)
    (len : xs.length = d.length) (same : ∀ i, label x (p+i) = label xs i) :
    run x (policy low n p d) = ((scan low n p d xs).asked,(scan low n p d xs).final) := by
  induction d generalizing xs n p with
  | nil => cases n <;> rfl
  | cons a ds ih =>
    cases xs with
    | nil => simp at len
    | cons v vs =>
      cases n with
      | zero => rfl
      | succ n =>
        have here : label x p = v := by simpa [label_zero] using same 0
        have rest (m : Nat) := ih m (p+1) vs (by simpa using len) (by
          intro i
          rw [show p+1+i = p+(i+1) by omega,same,label_succ])
        cases h : low p <;>
          simp only [policy,h,Bool.false_eq_true,ite_false,ite_true,scan,record,
            askAt,run,here,run_prepend,rest]

theorem run_strategy (low : Low) (k : Nat) (d x : History α)
    (len : x.length = d.length) :
    run x (strategy low k d) = ((audit low k d x).asked,(audit low k d x).final) :=
  run_policy low _ _ _ _ _ len (fun _ => by simp)

theorem strategy_correct {F : History α → Prop} {low : Low} {d : History α} (k : Nat)
    (lock : ∀ x, F x → Locked low d x) : Correct F k (strategy low k d) := by
  refine ⟨response,?_⟩
  intro x legal D nd small
  have ok := lock x legal
  have same := (success_iff low k d x ok.1).mpr (fun i inside => ok.2 i inside.1)
  rw [run_strategy low k d x ok.1]
  exact (same D nd small).symm

theorem indistinguishable {x y : History α} (T : Plan α β)
    (same : ∀ i ∈ (run x T).1, label x i = label y i) :
    run x T = run y T := by
  induction T with
  | done => rfl
  | ask i next ih =>
    have eq : label x i = label y i := same i List.mem_cons_self
    have tail := ih (label x i) (fun j m => same j (List.mem_cons_of_mem _ m))
    simp only [run,←eq,tail]

theorem equal_output {F : History α → Prop} {k : Nat} {T : Plan α β}
    (correct : Correct F k T) {x y : History α} (a : F x) (b : F y)
    (same : (run x T).2 = (run y T).2) : Equivalent k x y := by
  obtain ⟨decode,works⟩ := correct
  intro D nd size
  rw [←works x a D nd size,←works y b D nd size,same]

#print axioms run_strategy
#print axioms strategy_correct
#print axioms indistinguishable
end Window
