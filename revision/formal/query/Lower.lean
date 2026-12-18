import Star
import Upper

namespace Query
open FieldEffect

variable {V K : Type} [DecidableEq V] [Lean.Grind.Field K] {T : V → Prop}
variable {B C : Edges V K} {k d : Nat}

theorem ask_eq (hb : Graph B) (hc : Graph C) (same : Same B C T k)
    (q : Q V) (legal : Legal k q) : ask T B q = ask T C q := by
  obtain ⟨r,h⟩ := hb
  obtain ⟨s,g⟩ := hc
  funext x
  unfold ask
  split
  · rfl
  · next ne =>
    split
    · rfl
    · next nt =>
      have nd : q.2.toList.Nodup := by cases q.2 <;> simp
      exact sufficient h g same _ _ _ x.property legal.1 nd legal.2 nt ne

def labels (p : Layout T) (k : Nat) :=
  if k = 1 then one p else one p ++ pairs p (fun _ => p.t)

theorem labels_legal (p : Layout T) (hk : k = 1 ∨ k = 2) :
    ∀ q ∈ labels p k, Legal k q := by
  rcases hk with rfl | rfl
  · exact one_legal p (Nat.le_refl _)
  · intro q m
    simp only [labels, show ¬ (2:Nat) = 1 by decide, ite_false, List.mem_append] at m
    exact m.elim (one_legal p (by decide) q) (pairs_legal p _ q)

theorem labels_nd (p : Layout T) : (labels p k).Nodup := by
  unfold labels; split
  · exact one_nd p
  · exact joint_nd _ _

theorem labels_len (p : Layout T) :
    (labels p k).length = if k = 1 then oneCost p else twoCost p := by
  unfold labels
  split
  · exact one_len p
  · rw [List.length_append, one_len, pairs_len _ _ (fun _ => p.ht)]; rfl

section
variable [DecidablePred T]

def Valid (K : Type) [Lean.Grind.Field K] (p : Layout T) (x : Q V) : Prop :=
  Graph (alt (K:=K) p x) ∧
  ask T (alt (K:=K) p x) x ≠ ask T (star p) x ∧
  ∀ q k, Legal k q → x ≠ tag p q → ask T (alt (K:=K) p x) q = ask T (star p) q

theorem valid_one (p : Layout T) (a : V) (ha : a ≠ p.t ∨ p.t ≠ p.s) :
    Valid K p (a,none) := by
  unfold Valid
  by_cases at' : a = p.t
  · subst a
    have ts := ha.resolve_left (fun f => f rfl)
    simp only [alt, ite_true]
    refine ⟨extra_graph p ts,?_,fun q _ _ => extra_sep p q⟩
    intro e
    have c := congrFun e ⟨p.s,p.hs⟩
    rw [ask_single p.hs ts, ask_single p.hs ts] at c
    simp only [bump, delta, ite_true] at c
    grind
  · simp only [alt, at', ite_false]
    refine ⟨bump_graph p at' _ (by simp [broad]),?_,fun q _ ok => broad_sep p at' q ok⟩
    intro e
    have c := congrFun e ⟨p.t,p.ht⟩
    rw [ask_single p.ht at', ask_single p.ht at'] at c
    simp [bump,broad,Ne.symm at'] at c
    grind

theorem valid_pair (p : Layout T) (a j : V) (hj : ¬T j) (aj : a ≠ j)
    (at' : a ≠ p.t) : Valid K p (a,some j) := by
  have jt : j ≠ p.t := fun e => hj (e.symm ▸ p.ht)
  simp only [Valid,alt]
  refine ⟨bump_graph p at' _ (by simp [delta, aj]),?_,fun q _ _ => delta_sep p at' hj q⟩
  intro e
  have c := congrFun e ⟨p.t,p.ht⟩
  rw [ask_pair p.ht at' jt, ask_pair p.ht at' jt] at c
  simp [bump,delta,star,Ne.symm jt,jt,hj,Ne.symm aj] at c
  grind

theorem valid_labels (p : Layout T) (x : Q V) (m : x ∈ labels p k) : Valid K p x := by
  obtain ⟨a,o⟩ := x
  have single (m : (a,o) ∈ one p) : Valid K p (a,o) := by
    obtain ⟨rfl,e⟩ := (one_mem p a o).mp m
    exact valid_one p _ e
  unfold labels at m
  split at m
  · exact single m
  · rcases List.mem_append.mp m with h | h
    · exact single h
    · obtain ⟨j,rfl,hj,aj,at'⟩ := (pairs_mem p _ a o).mp h
      exact valid_pair p a j hj aj at'

end

theorem lower (p : Layout T) (hk : k = 1 ∨ k = 2) (tree : Possible K T k d) :
    (if k = 1 then oneCost p else twoCost p) ≤ d := by
  classical
  rw [← labels_len]
  have val (x : Q V) (m : x ∈ labels p k) : Valid K p x := valid_labels p x m
  refine lower_tree tree (star p) (alt p) (tag p) _ (labels_nd p) (star_graph p)
    (fun x m => (val x m).1) ?_ ?_
  · intro x m same
    exact (val x m).2.1 (ask_eq (star_graph p) (val x m).1 same x (labels_legal p hk x m)).symm
  · exact fun x m q => (val x m).2.2 q k

theorem optimal_one (K : Type) [Lean.Grind.Field K] (p : Layout T) :
    Possible K T 1 d ↔ oneCost p ≤ d :=
  ⟨lower p (Or.inl rfl), one_upper K p⟩

theorem optimal_two (K : Type) [Lean.Grind.Field K] (p : Layout T) :
    Possible K T 2 d ↔ twoCost p ≤ d :=
  ⟨lower p (Or.inr rfl), two_upper K p⟩

#print axioms optimal_one
#print axioms optimal_two

end Query
