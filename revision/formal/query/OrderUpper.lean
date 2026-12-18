import Ordered
namespace Query.Ordered
open FieldEffect
variable {n k d : Nat} {K : Type} [Lean.Grind.Field K] {T : Fin n → Prop}
variable {m : Fin n}

def ordered (B : Edges (Fin n) K) := Acyclic B Fin.val

def OrderedPossible (K : Type) [Lean.Grind.Field K] (T : Fin n → Prop) (k d : Nat) :=
  DirectTree (List.finRange n) T k d (ordered (K:=K))

theorem order_bridge :
    OrderedPossible K T k d ↔ Tree T k d (ordered (K:=K)) := by
  constructor
  · intro tr
    apply from_direct tr (List.nodup_finRange n) List.mem_finRange
    intro B b
    exact ⟨⟨_,b⟩,cut_acyclic b _⟩
  · intro tr
    apply to_direct tr
    intro A a
    exact ⟨_,a,induced_acyclic a _⟩

theorem col {B C : Edges (Fin n) K} (hb : ordered B) (hc : ordered C)
    (top : ∀ t, T t → t.val ≤ m.val)
    (e : ∀ q ∈ singles m, ask T B q = ask T C q) (t : Fin n) (ht : T t) (i : Fin n) :
    B i t = C i t := by
  by_cases less : i.val < t.val
  · have ne : i ≠ t := by omega
    have mem := (mem_single (m:=m) (i:=i)).mpr ⟨rfl,Nat.lt_of_lt_of_le less (top t ht)⟩
    have a := congrFun (e _ mem) ⟨t,ht⟩
    rwa [ask_single ht ne, ask_single ht ne] at a
  · have le : t.val ≤ i.val := by omega
    exact (back_zero hb le).trans (back_zero hc le).symm

theorem upper_one (K : Type) [Lean.Grind.Field K]
    (top : ∀ t, T t → t.val ≤ m.val) (h : m.val ≤ d) : OrderedPossible K T 1 d := by
  rw [order_bridge]
  have n := singles_len m
  rw [show d = (singles m).length + (d - m.val) by omega]
  apply batch _ (singles_legal m (by decide))
  intro P hp e
  apply Tree.done
  intro B C b c
  have v (M : Edges (Fin _ ) K) (j : Fin _) : Visible M T 1 j ↔ T j := by simp [Visible]
  exact ⟨fun j => (v B j).trans (v C j).symm,
    fun j hj => col (hp _ b) (hp _ c) top (e _ _ b c) j ((v B j).mp hj)⟩

variable [DecidablePred T]

theorem upper_two (K : Type) [Lean.Grind.Field K]
    (top : ∀ t, T t → t.val ≤ m.val) (h : cost T m ≤ d) : OrderedPossible K T 2 d := by
  rw [order_bridge]
  unfold cost at h
  have len := singles_len m
  have len' := doubles_len (T:=T) m
  rw [show d = (singles m).length + ((doubles T m).length + (d - cost T m)) by
        unfold cost; omega]
  apply batch _ (singles_legal m (by decide))
  intro S sub eq
  apply batch _ (doubles_legal m)
  intro P hp pair
  apply Tree.done
  intro B C b c
  have hb := sub _ (hp _ b)
  have hc := sub _ (hp _ c)
  have columns := col hb hc top (eq _ _ (hp _ b) (hp _ c))
  apply necessary hb hc
  intro l i t ht hl _ hi htl hit
  cases l with
  | nil => exact columns _ ht i
  | cons j l =>
    have nl : l = [] := List.eq_nil_of_length_eq_zero (by simp at hl; omega)
    subst l
    have eqj := columns j
    have c1 := columns _ ht i
    have c2 := columns _ ht j
    simp only [cut,c1,c2]
    by_cases zero : C j t = 0
    · rw [zero,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.mul_zero]
    by_cases jt : T j
    · rw [eqj jt i]
    by_cases ij : i.val < j.val
    · have ne : j ≠ t := by intro e; subst j; exact jt ht
      have jm : j.val < m.val := Nat.lt_of_lt_of_le (hc zero) (top t ht)
      have mem : (i,some j) ∈ doubles T m := mem_double.mpr ⟨j,rfl,jt,ij,jm⟩
      have a := congrFun (pair _ _ b c _ mem) ⟨t,ht⟩
      rwa [ask_pair ht hit ne,ask_pair ht hit ne,c1,c2] at a
    · have le := Nat.le_of_not_gt ij
      rw [back_zero hb le,back_zero hc le]

#print axioms upper_two
end Query.Ordered
