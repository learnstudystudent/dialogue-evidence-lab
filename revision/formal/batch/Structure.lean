import Exact
import FieldCriterion

namespace Batch.Structural
open FieldEffect
abbrev Vertex (m : Nat) := Option (Fin m)
abbrev Matrix (m : Nat) (K : Type) := Edges (Vertex m) K

def nodes (m : Nat) : List (Vertex m) := none :: (List.finRange m).map some
variable {m : Nat} {K : Type}

theorem all_nodes (v : Vertex m) : v ∈ nodes m := by
  cases v <;> simp [nodes]

theorem nodes_nd (m : Nat) : (nodes m).Nodup := by
  have nd (l : List (Fin m)) (h : l.Nodup) : (l.map some).Nodup := by
    induction l with
    | nil => simp
    | cons x l ih =>
      obtain ⟨p,q⟩ := List.nodup_cons.mp h
      simpa [p] using ih q
  simp [nodes, nd _ (List.nodup_finRange m)]

variable [Lean.Grind.Field K]

/-- B is the strict total-effect matrix. Its coefficients against the sole
    target none and directed products on inputs give the reduced model. -/
def project (B : Matrix m K) : Model m K where
  a := fun i => B (some i) none
  w := fun e => (B (some e.i) (some e.j) * B (some e.j) none,
                 B (some e.j) (some e.i) * B (some e.i) none)

def breakTies (r : Vertex m → Nat) (i : Fin m) := r (some i) * m + i.val

theorem strict {r : Vertex m → Nat} {i j : Fin m} (h : r (some i) < r (some j)) :
    breakTies r i < breakTies r j := by
  have f := Nat.mul_le_mul_right m h
  rw [Nat.succ_mul] at f
  unfold breakTies
  omega

theorem refined (r : Vertex m → Nat) : Total (breakTies r) := by
  intro i j h
  rcases Nat.lt_trichotomy (r (some i)) (r (some j)) with p | p | p
  · exact False.elim ((Nat.ne_of_lt (strict p)) h)
  · unfold breakTies at h
    rw [p] at h
    omega
  · exact False.elim ((Nat.ne_of_lt (strict p)) h.symm)

theorem project_valid {B : Matrix m K} {r : Vertex m → Nat} (h : Acyclic B r) :
    Valid (project B) := by
  refine ⟨_,refined r,?_⟩
  have ok (i j : Fin m) (ne : B (some i) (some j) * B (some j) none ≠ 0) :
      breakTies r i < breakTies r j ∧ B (some j) none ≠ 0 := by
    have a : B (some i) (some j) ≠ 0 := by
      intro z
      rw [z, Lean.Grind.Semiring.zero_mul] at ne
      contradiction
    refine ⟨strict (h a),?_⟩
    intro z
    rw [z,Lean.Grind.Semiring.mul_zero] at ne
    contradiction
  intro e
  exact ⟨ok e.i e.j,ok e.j e.i⟩

def coeff (M : Model m K) (i j : Fin m) : K :=
  if lt : i.val < j.val then (M.w ⟨i,j,lt⟩).1
  else if gt : j.val < i.val then (M.w ⟨j,i,gt⟩).2
  else 0

def expand (M : Model m K) : Matrix m K
  | none, _ => 0
  | some i, none => M.a i
  | some i, some j => coeff M i j * (M.a j)⁻¹

theorem directed {M : Model m K} {r : Fin m → Nat} (h : Consistent r M) {i j : Fin m}
    (nz : coeff M i j ≠ 0) : r i < r j ∧ M.a j ≠ 0 := by
  unfold coeff at nz
  split at nz
  · next lt => exact (h ⟨i,j,lt⟩).1 nz
  split at nz
  · next gt => exact (h ⟨j,i,gt⟩).2 nz
  · contradiction

theorem cancel {M : Model m K} (v : Valid M) (i j : Fin m) :
    expand M (some i) (some j) * expand M (some j) none = coeff M i j := by
  obtain ⟨_,_,h⟩ := v
  simp only [expand]
  by_cases z : coeff M i j = 0
  · simp only [z,Lean.Grind.Semiring.zero_mul]
  · have inv := Lean.Grind.Field.mul_inv_cancel (directed h z).2
    grind

theorem recover {M : Model m K} (v : Valid M) : project (expand M) = M := by
  have w : (project (expand M)).w = M.w := by
    funext e
    simp only [project,cancel v,coeff,dite_eq_left e.lt,
      dite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt e.lt))]
  exact congrArg (Model.mk M.a) w

def sinkRank (r : Fin m → Nat) : Vertex m → Nat
  | none => ((List.finRange m).map r).sum + 1
  | some i => r i

theorem sink_gt (r : Fin m → Nat) (i : Fin m) : sinkRank r (some i) < sinkRank r none := by
  have le (l : List Nat) (mem : r i ∈ l) : r i ≤ l.sum := by
    induction l with
    | nil => contradiction
    | cons x l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp mem with h | h
      · omega
      · have := ih h
        omega
  exact Nat.lt_succ_of_le (le _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))

theorem expand_acyclic {M : Model m K} {r : Fin m → Nat} (h : Consistent r M) :
    Acyclic (expand M) (sinkRank r) := by
  intro i j nz
  cases i with
  | none => exact False.elim (nz rfl)
  | some i =>
    cases j with
    | none => exact sink_gt r i
    | some j =>
      have nz' : coeff M i j ≠ 0 := by
        intro z
        exact nz (by simp only [expand,z,Lean.Grind.Semiring.zero_mul])
      exact (directed h nz').1

#print axioms project_valid
#print axioms recover
#print axioms expand_acyclic
end Batch.Structural
