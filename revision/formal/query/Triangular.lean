import OrderLower
namespace Query.Ordered
variable {n d : Nat}

theorem before_values (m : Fin n) : (before m).map Fin.val = List.range m.val := by
  apply List.ext_getElem
  · simp [before]
  · intro i hi hj
    simp [before]

theorem sum_range (r : Nat) : 2 * (r + (List.range r).sum) = (r+1)*r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ,List.sum_append,List.sum_singleton]
    grind

theorem single_cost (m : Fin n) :
    cost (fun i => i = m) m = ((m.val+1)*m.val)/2 := by
  have e : middle (fun i => i = m) m = before m := by
    apply List.filter_eq_self.mpr
    intro i hi
    have lt := (before_mem _ _).mp hi
    apply decide_eq_true
    intro eq
    subst i
    omega
  rw [cost,e,before_values,← sum_range]
  omega

theorem known_terminal (K : Type) [Lean.Grind.Field K] (m : Fin n)
    (endpt : m.val + 1 = n) :
    OrderedPossible K (fun i => i = m) 2 d ↔ n*(n-1)/2 ≤ d := by
  have top : ∀ i : Fin n, i = m → i.val ≤ m.val := by intro i e; rw [e]; omega
  rw [known_two K (T:=fun i => i=m) (m:=m) rfl top,single_cost,endpt,
    show n-1=m.val by omega]

#print axioms known_terminal
end Query.Ordered
