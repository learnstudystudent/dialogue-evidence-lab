import OrderUpper

namespace Query.Ordered
open FieldEffect
variable {n k d : Nat} {K : Type} [Lean.Grind.Field K] {T : Fin n → Prop}
variable [DecidablePred T] {m : Fin n}

def base (T : Fin n → Prop) [DecidablePred T] (m : Fin n) : Edges (Fin n) K :=
  fun i j => if ¬ T i ∧ i.val < m.val ∧ j = m then 1 else 0

def change (T : Fin n → Prop) [DecidablePred T] (m a : Fin n)
    (f : Fin n → K) : Edges (Fin n) K :=
  fun i j => base T m i j + if i = a then f j else 0

def spread (T : Fin n → Prop) [DecidablePred T] (m a x : Fin n) : K :=
  if x = m ∨ (¬T x ∧ a.val < x.val ∧ x.val < m.val) then 1 else 0

def variant (T : Fin n → Prop) [DecidablePred T] (m : Fin n) :
    Q (Fin n) → Edges (Fin n) K
  | (a,none) => change T m a (spread T m a)
  | (a,some j) => change T m a (delta j)

def assign (T : Fin n → Prop) [DecidablePred T] (m : Fin n) :
    Q (Fin n) → Q (Fin n)
  | (i,none) => (i,none)
  | (i,some j) =>
    if ¬T j ∧ i.val < j.val ∧ j.val < m.val then (i,some j) else (i,none)

theorem base_ordered : ordered (base (K:=K) T m) := by
  intro i j nz
  unfold base at nz
  split at nz <;> grind

theorem change_ordered {a : Fin n} {f : Fin n → K}
    (ok : ∀ j, f j ≠ 0 → a.val < j.val) : ordered (change T m a f) := by
  intro i j nz
  by_cases e : base (K:=K) T m i j = 0
  · by_cases ia : i = a
    · subst i
      apply ok
      intro z
      simp [change,e,z,Lean.Grind.Semiring.add_zero] at nz
    · simp [change,e,ia,Lean.Grind.Semiring.add_zero] at nz
  · exact base_ordered e

theorem miss {a i : Fin n} {f : Fin n → K}
    (im : a.val < m.val) (ne : i ≠ a) (o : Option (Fin n)) :
    ask T (change T m a f) (i,o) = ask T (base T m) (i,o) := by
  funext x
  cases o with
  | none => simp [ask,cut,change,ne,Lean.Grind.Semiring.add_zero]
  | some j =>
    by_cases ja : j = a
    · subst j
      have am : a ≠ m := by omega
      simp [ask,cut,change,base,am,ne,Lean.Grind.Semiring.add_zero,Lean.Grind.Semiring.zero_mul]
    · simp [ask,cut,change,ne,ja,Lean.Grind.Semiring.add_zero]

def ValidOrder (K : Type) [Lean.Grind.Field K] (T : Fin n → Prop)
    [DecidablePred T] (m : Fin n) (x : Q (Fin n)) : Prop :=
  ordered (variant (K:=K) T m x) ∧
  ask T (variant (K:=K) T m x) x ≠ ask T (base T m) x ∧
  ∀ q, x ≠ assign T m q → ask T (variant (K:=K) T m x) q = ask T (base T m) q

theorem spread_valid {a : Fin n} (tm : T m) (am : a.val < m.val) :
    ValidOrder K T m (a,none) := by
  have ne : a ≠ m := by omega
  simp only [ValidOrder,variant]
  refine ⟨change_ordered ?_,?_,?_⟩
  · intro j nz
    unfold spread at nz
    split at nz <;> grind
  · intro e
    have c := congrFun e ⟨m,tm⟩
    rw [ask_single tm ne, ask_single tm ne] at c
    simp [change,spread] at c
    grind
  · rintro ⟨i,o⟩ e
    by_cases ia : i = a
    · subst i
      cases o with
      | none => exact False.elim (e rfl)
      | some y =>
        have ok : ¬T y ∧ a.val < y.val ∧ y.val < m.val := by
          apply Classical.byContradiction
          intro bad
          exact e (by simp [assign,bad])
        have ya : y ≠ a := by omega
        have ym : y ≠ m := by omega
        funext x
        have xt := x.property
        by_cases ax : a = x.val
        · simp [ask,ax]
        have yx : y ≠ x.val := fun h => ok.1 (h ▸ xt)
        rw [ask_pair xt ax yx,ask_pair xt ax yx]
        by_cases xm : x.val = m
        · simp [change,base,spread,xm,ya,ok,ym] <;> grind
        · simp [change,base,spread,xm,ya,xt] <;> grind
    · exact miss am ia o

theorem delta_valid {a j : Fin n} (tm : T m) (hj : ¬T j) (aj : a.val < j.val)
    (jm : j.val < m.val) : ValidOrder K T m (a,some j) := by
  have ja : j ≠ a := by omega
  have jt : j ≠ m := by omega
  have am : a ≠ m := by omega
  simp only [ValidOrder,variant]
  refine ⟨change_ordered ?_,?_,?_⟩
  · intro y nz
    unfold delta at nz
    split at nz <;> grind
  · intro e
    have c := congrFun e ⟨m,tm⟩
    rw [ask_pair tm am jt, ask_pair tm am jt] at c
    simp [change,delta,base,jm,Ne.symm jt,jt,hj,ja] at c
    grind
  · rintro ⟨i,o⟩ e
    by_cases ia : i = a
    · subst i
      funext x
      have xj : x.val ≠ j := fun h => hj (h ▸ x.property)
      cases o with
      | none => simp [ask,cut,change,delta,xj,Lean.Grind.Semiring.add_zero]
      | some y =>
        have yj : y ≠ j := by
          intro h; subst y
          exact e (by simp [assign,hj,aj,jm])
        simp [ask,cut,change,delta,xj,yj,Lean.Grind.Semiring.add_zero]
    · exact miss (Nat.lt_trans aj jm) ia o

theorem require_list (tm : T m) (tr : OrderedPossible K T k d)
    (xs : List (Q (Fin n))) (nd : xs.Nodup)
    (ok : ∀ x ∈ xs, Legal k x)
    (sub : ∀ x ∈ xs, x ∈ singles m ++ doubles T m) : xs.length ≤ d := by
  have val (x : Q (Fin n)) (hx : x ∈ xs) : ValidOrder K T m x := by
    obtain ⟨a,o⟩ := x
    rcases List.mem_append.mp (sub _ hx) with l | r
    · obtain ⟨rfl,am⟩ := mem_single.mp l
      exact spread_valid tm am
    · obtain ⟨j,rfl,hj,aj,jm⟩ := mem_double.mp r
      exact delta_valid tm hj aj jm
  refine lower_tree (order_bridge.mp tr) (base T m) (variant T m) (assign T m) xs nd
      base_ordered (fun x h => (val x h).1) ?_ ?_
  · intro x m' same
    exact (val x m').2.1 (ask_eq ⟨_,base_ordered⟩ ⟨_,(val x m').1⟩ same x (ok x m')).symm
  · exact fun x m' q _ => (val x m').2.2 q

theorem known_one (K : Type) [Lean.Grind.Field K] (tm : T m)
    (top : ∀ t, T t → t.val ≤ m.val) : OrderedPossible K T 1 d ↔ m.val ≤ d := by
  refine ⟨fun tr => ?_,upper_one K top⟩
  have e := require_list tm tr _ (singles_nd m) (singles_legal m (by decide))
        (fun _ h => List.mem_append.mpr (.inl h))
  rwa [singles_len] at e

theorem known_two (K : Type) [Lean.Grind.Field K] (tm : T m)
    (top : ∀ t, T t → t.val ≤ m.val) : OrderedPossible K T 2 d ↔ cost T m ≤ d := by
  refine ⟨fun tr => ?_,upper_two K top⟩
  have e := require_list tm tr _ (joint_nd (T:=T) m)
        (fun q h => (List.mem_append.mp h).elim (singles_legal m (by decide) q)
          (doubles_legal m q)) (fun _ => id)
  rwa [List.length_append,singles_len,doubles_len] at e

#print axioms known_one
#print axioms known_two
end Query.Ordered
