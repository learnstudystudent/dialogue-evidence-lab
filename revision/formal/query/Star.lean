import Schedule
namespace Query
open FieldEffect

variable {V K : Type} [DecidableEq V] [Lean.Grind.Field K] {T : V → Prop}
variable [DecidablePred T]

def star (p : Layout T) : Edges V K := fun i j =>
  if ¬ T i ∧ j = p.t then 1 else 0

def bump (p : Layout T) (a : V) (f : V → K) : Edges V K := fun i j =>
  star p i j + if i = a then f j else 0

def broad (p : Layout T) (a : V) (x : V) : K :=
  if x ≠ a ∧ (x = p.t ∨ ¬T x) then 1 else 0

def delta (j x : V) : K := if x = j then 1 else 0

def alt (p : Layout T) : Q V → Edges V K
  | (a,none) => if a = p.t then bump p p.t (delta p.s) else bump p a (broad p a)
  | (a,some j) => bump p a (delta j)

def tag (p : Layout T) : Q V → Q V
  | (i,none) => (i, none)
  | (i,some j) =>
    if i = p.t ∨ j = p.t then (p.t, none)
    else if T j then (i,none) else (i,some j)

theorem star_graph (p : Layout T) : Graph (star (K:=K) p) := by
  refine ⟨fun x => if x = p.t then 1 else 0, ?_⟩
  intro i j nz
  have := p.ht
  unfold star at nz
  split at nz <;> grind

theorem bump_graph (p : Layout T) {a : V} (at' : a ≠ p.t)
    (f : V → K) (h : f a = 0) : Graph (bump p a f) := by
  refine ⟨fun x => if x = a then 0 else if x = p.t then 2 else 1, ?_⟩
  intro i j nz
  have := p.ht
  unfold bump star at nz
  split at nz <;> split at nz <;> grind

theorem extra_graph (p : Layout T) (hs : p.t ≠ p.s) :
    Graph (bump (K:=K) p p.t (delta p.s)) := by
  refine ⟨fun x => if x = p.s then 2 else if x = p.t then 1 else 0, ?_⟩
  intro i j nz
  have := p.hs
  have := p.ht
  unfold bump star delta at nz
  split at nz <;> split at nz <;> grind

theorem bump_miss (p : Layout T) {a i : V} (f : V → K) (ne : i ≠ a)
    (o : Option V) (no : a ≠ p.t ∨ o ≠ some a) :
    ask T (bump p a f) (i,o) = ask T (star p) (i,o) := by
  funext x
  cases o with
  | none => simp [ask,cut,bump,ne,Lean.Grind.Semiring.add_zero]
  | some j =>
    by_cases ja : j = a
    · subst j
      have at' := no.resolve_right (fun u => u rfl)
      simp [ask,cut,bump,star,at',ne,Lean.Grind.Semiring.add_zero,
            Lean.Grind.Semiring.zero_mul]
    · simp [ask,cut,bump,ne,ja,Lean.Grind.Semiring.add_zero]

theorem delta_sep (p : Layout T) {a j : V} (at' : a ≠ p.t)
    (hj : ¬ T j) (q : Q V) (e : (a,some j) ≠ tag p q) :
    ask T (bump (K:=K) p a (delta j)) q = ask T (star p) q := by
  obtain ⟨i,o⟩ := q
  by_cases ia : i = a
  · subst i
    funext x
    have xj : x.val ≠ j := fun h => hj (h ▸ x.property)
    have jt : j ≠ p.t := fun h => hj (h.symm ▸ p.ht)
    cases o with
    | none => simp [ask,cut,bump,delta,xj,Lean.Grind.Semiring.add_zero]
    | some y =>
      have yj : y ≠ j := by
        intro z; subst y
        exact e (by simp [tag,at',jt,hj])
      simp [ask,cut,bump,delta,xj,yj,Lean.Grind.Semiring.add_zero]
  · exact bump_miss p _ ia o (.inl at')

theorem broad_sep (p : Layout T) {a : V} (at' : a ≠ p.t)
    (q : Q V) {k : Nat} (ok : Legal k q) (e : (a,none) ≠ tag p q) :
    ask T (bump (K:=K) p a (broad p a)) q = ask T (star p) q := by
  obtain ⟨i,o⟩ := q
  by_cases ia : i = a
  · subst i
    cases o with
    | none => exact False.elim (e rfl)
    | some y =>
      have ay : a ≠ y := by simpa using ok.2
      have ya := Ne.symm ay
      have h : y = p.t ∨ ¬ T y := by
        by_cases yt : y = p.t
        · exact Or.inl yt
        · right; intro hy
          exact e (by simp [tag,at',yt,hy])
      funext x
      have xt := x.property
      by_cases xa : x.val = a
      · simp [ask,xa]
      by_cases eq : x.val = y
      · simp [ask,eq,ay]
      by_cases xT : x.val = p.t
      · have yt : y ≠ p.t := fun e => eq (xT.trans e.symm)
        have ny := h.resolve_left yt
        rw [ask_pair xt (Ne.symm xa) (Ne.symm eq),ask_pair xt (Ne.symm xa) (Ne.symm eq)]
        simp [bump,broad,star,ya,ny,yt,xT,Ne.symm at'] <;> grind
      · rw [ask_pair xt (Ne.symm xa) (Ne.symm eq),ask_pair xt (Ne.symm xa) (Ne.symm eq)]
        simp [bump,broad,star,ya,xt,xT] <;> grind
  · exact bump_miss p _ ia o (.inl at')

theorem extra_sep (p : Layout T) (q : Q V) (e : (p.t,none) ≠ tag p q) :
    ask T (bump (K:=K) p p.t (delta p.s)) q = ask T (star p) q := by
  obtain ⟨i,o⟩ := q
  have it : i ≠ p.t := by intro z; subst i; cases o <;> apply e <;> simp [tag]
  have no : o ≠ some p.t := by intro z; subst o; apply e; simp [tag]
  exact bump_miss p _ it o (.inr no)

end Query
