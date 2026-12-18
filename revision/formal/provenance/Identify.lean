import Fixed

namespace Provenance
open FieldEffect
variable {V K : Type} [Lean.Grind.Field K]
variable {D : DAG V K} {p q : Table V K} {i j : V} {u v : V → K}

private theorem isolate {l : List V} {f g : V → K} (nd : l.Nodup) (inside : i ∈ l)
    (rest : ∀ a, a ≠ i → f a = g a) (eq : total l f = total l g) : f i = g i := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨outside,nd⟩ := List.nodup_cons.mp nd
    rw [total,total] at eq
    by_cases same : a = i
    · subst a
      have tail : total l f = total l g := total_eq (fun b m =>
        rest b (fun e => outside (e ▸ m)))
      grind
    · rw [rest a same] at eq
      exact ih nd ((List.mem_cons.mp inside).resolve_left (Ne.symm same)) (by grind)

theorem one_parent {x y : V → K} (edge : D.A i j ≠ 0)
    (rest : ∀ a, a ≠ i → D.A a j ≠ 0 → x a = y a)
    (eq : original D x j = original D y j) : x i = y i := by
  unfold original at eq
  have same : total D.nodes (term D x j) = total D.nodes (term D y j) := by grind
  have hit := isolate D.nd (D.cover i) (f:=term D x j) (g:=term D y j) (by
    intro a ne
    unfold term
    by_cases z : D.A a j = 0
    · simp only [z,Lean.Grind.Semiring.mul_zero]
    · rw [rest a ne z]) same
  unfold term at hit
  have inv := Lean.Grind.Field.mul_inv_cancel edge
  grind

/-- If only one side pins a non-root j, keep j free in both experiments
    and assign every other node directly. Change exactly one parent. -/
theorem mismatch (sep : ∀ a, u a ≠ v a) (same : SameAt D u v p q j)
    (edge : D.A i j ≠ 0) (nativeP : p j = none) {b : K} (fixedQ : q j = some b) : False := by
  classical
  let f : Table V K := fun a => if a = j then none else some (u a)
  let g : Table V K := fun a =>
    if a = j then none else some (if a = i then v a else u a)
  have lf : Levels u v f := by
    intro a z h
    unfold f at h
    split at h
    · contradiction
    · exact Or.inl (Option.some.inj h).symm
  have lg : Levels u v g := by
    intro a z h
    unfold g at h
    split at h
    · contradiction
    · have eq := (Option.some.inj h).symm
      split at eq <;> grind
  have freeF : f j = none := by simp [f]
  have freeG : g j = none := by simp [g]
  have eq : original D (value D p f) j = original D (value D p g) j := by
    rw [←native freeF nativeP,←native freeG nativeP,same f lf,same g lg,
        fixed freeF fixedQ,fixed freeG fixedQ]
  have hit := one_parent edge (x:=value D p f) (y:=value D p g) (by
    intro a ne parent
    have nj : a ≠ j := fun e => Nat.ne_of_lt (D.forward parent) (congrArg D.rank e)
    have pf : f a = some (u a) := by simp [f,nj]
    have pg : g a = some (u a) := by simp [g,nj,ne]
    rw [imposed pf,imposed pg]) eq
  have nj : i ≠ j := fun e => Nat.ne_of_lt (D.forward edge) (congrArg D.rank e)
  have fi : f i = some (u i) := by simp [f,nj]
  have gi : g i = some (v i) := by simp [g,nj]
  rw [imposed fi,imposed gi] at hit
  exact sep i hit

theorem nonroot_pin (sep : ∀ a, u a ≠ v a) (same : SameAt D u v p q j)
    (parent : ¬ Root D j) : p j = q j := by
  have ex : ∃ i, D.A i j ≠ 0 := by
    apply Classical.byContradiction
    intro no
    exact parent (fun i => Classical.byContradiction (fun nz => no ⟨i,nz⟩))
  obtain ⟨i,edge⟩ := ex
  cases a : p j <;> cases b : q j
  · rfl
  · exact False.elim (mismatch sep same edge a b)
  · exact False.elim (mismatch sep (p:=q) (q:=p) (fun f test => (same f test).symm) edge b a)
  · have eq := same _ (vacant u v)
    rw [fixed (f:=fun _ => none) rfl a,fixed (f:=fun _ => none) rfl b] at eq
    exact congrArg some eq

theorem root_effective (same : SameAt D u v p q j) (root : Root D j) :
    effective D p j = effective D q j := by
  have eq := same _ (vacant u v)
  rwa [root_value root rfl,root_value root rfl] at eq

#print axioms one_parent
#print axioms nonroot_pin
#print axioms root_effective
end Provenance
