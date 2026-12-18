import Kernel

namespace Marked.System
open FieldEffect
variable {E V K : Type} [Lean.Grind.Field K] [DecidableEq V]
variable (D : System V E K)
noncomputable section

/-- Displaced equations expressed entirely through the input parameters.
    Every unedited field keeps its nominal equation. -/
def Obeys (s : List E) (z : V → K) : Prop :=
  (∀ e ∈ s, z (D.site e) = D.r e + D.dot z (D.replace e)) ∧
  (∀ j, (∀ e ∈ s, D.site e ≠ j) → z j = D.dot z (D.col j))

def Affine (s : List E) (x : V → K) : Prop :=
  D.Obeys s (fun i => x i - D.b i)

def state (s : List E) (i : V) := D.b i + D.y s i

omit [DecidableEq V] in
theorem distinct {s : List E} (o : D.Ordered s) : (s.map D.site).Nodup := by
  induction s with
  | nil => simp
  | cons e s ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp o
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih b⟩
    intro h
    obtain ⟨f,mem,eq⟩ := List.mem_map.mp h
    exact Nat.ne_of_lt (a f mem) (congrArg D.rank eq)

theorem y_obeys {s : List E} (o : D.Ordered s) : D.Obeys s (D.y s) := by
  induction s with
  | nil =>
    constructor
    · intro _ h
      contradiction
    · intro j _
      exact (total_zero (l := D.nodes) (f := fun i => D.y [] i * D.col j i)
        (fun _ _ => Lean.Grind.Semiring.zero_mul _)).symm
  | cons e s ih =>
    obtain ⟨earlier,ord⟩ := List.pairwise_cons.mp o
    obtain ⟨changed,kept⟩ := ih ord
    constructor
    · intro f mem
      rcases List.mem_cons.mp mem with eq | mem
      · subst f
        have old := kept (D.site e) (fun g h ne =>
          Nat.ne_of_lt (earlier g h) (congrArg D.rank ne))
        have z := D.no_dot (D.replace e) (D.forward e) (Nat.le_refl _)
        rw [D.update,D.dot_update,D.diag,z,D.residual]
        grind
      · have lt := earlier f mem
        have z := D.no_dot (D.replace f) (D.forward f) (Nat.le_of_lt lt)
        rw [D.update,D.dot_update,D.earlier lt,z,changed f mem]
        grind
    · intro j untouched
      have old := kept j (fun g h => untouched g (List.mem_cons_of_mem _ h))
      have ne := untouched e List.mem_cons_self
      rw [D.update,D.dot_update,old,D.nominal ne]

omit [DecidableEq V] in
theorem same_dot {a b : V → K} {j : V} (c : V → K)
    (early : ∀ i, c i ≠ 0 → D.rank i < D.rank j)
    (agree : ∀ i, D.rank i < D.rank j → a i = b i) : D.dot a c = D.dot b c := by
  apply total_eq
  intro i _
  by_cases z : c i = 0
  · rw [z,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.mul_zero]
  · rw [agree i (early i z)]

omit [DecidableEq V] in
theorem unique {s : List E} {a b : V → K} (ha : D.Obeys s a) (hb : D.Obeys s b) :
    a = b := by
  funext j
  induction j using (measure D.rank).wf.induction with
  | h j ih =>
    by_cases choice : ∃ e ∈ s, D.site e = j
    · obtain ⟨e,mem,rfl⟩ := choice
      rw [ha.1 e mem,hb.1 e mem,D.same_dot _ (D.forward e) ih]
    · have kept : ∀ e ∈ s, D.site e ≠ j := fun e mem eq => choice ⟨e,mem,eq⟩
      rw [ha.2 j kept,hb.2 j kept]
      exact D.same_dot _ (j := j) (fun _ ne => D.ac ne) ih

theorem affine_state {s : List E} (o : D.Ordered s) : D.Affine s (D.state s) := by
  have eq : (fun i => D.state s i - D.b i) = D.y s := by
    funext i
    rw [state]
    grind
  rw [Affine,eq]
  exact D.y_obeys o

theorem state_iff {s : List E} (o : D.Ordered s) (x : V → K) :
    D.Affine s x ↔ x = D.state s := by
  constructor
  · intro hx
    have eq := D.unique (a := fun i => x i - D.b i) hx (D.y_obeys o)
    funext i
    have := congrFun eq i
    rw [state]
    grind
  · rintro rfl
    exact D.affine_state o

omit [DecidableEq V] in
theorem shared_ordered {s : List E} (o : D.Ordered s) (p : E → Bool) :
    D.Ordered (shared p s) :=
  List.Pairwise.filter _ o

theorem actual_difference {s : List E} (o : D.Ordered s) (p : E → Bool)
    {x z : V → K} (hx : D.Affine s x) (hz : D.Affine (shared p s) z) (t : V) :
    x t - z t = zeta (marked p (chain D.r D.W (D.terminal t))) s := by
  rw [(D.state_iff o x).mp hx,(D.state_iff (D.shared_ordered o p) z).mp hz]
  rw [state,state,←difference]
  unfold y
  grind

#print axioms distinct
#print axioms state_iff
#print axioms actual_difference
end
end Marked.System
