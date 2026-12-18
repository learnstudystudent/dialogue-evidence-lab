import Extension
namespace Batch
variable {m : Nat} {K : Type} [Lean.Grind.Field K]

/-- Change the singleton and every coefficient on the source's outgoing row.
    All simultaneous two-input answers stay exactly the same. -/
def liftSource (M : Model m K) (v : Fin m) : Model m K where
  a := fun x => if x = v then M.a x + 1 else M.a x
  w := fun e => (if e.i = v then (M.w e).1 + 1 else (M.w e).1,
                  if e.j = v then (M.w e).2 + 1 else (M.w e).2)

theorem source_valid (M : Model m K) (v : Fin m)
    (c : Consistent (src v) M) (nz : ∀ x, M.a x ≠ 0) : Valid (liftSource M v) := by
  refine ⟨_,src_total v,?_⟩
  intro e
  have e0 := c e
  have lt := e.lt
  have a := nz e.i
  have b := nz e.j
  by_cases ix : e.i = v
  · have jx : e.j ≠ v := by omega
    have d : src v e.i < src v e.j := by rw [ix]; exact src_less v e.j jx
    simp only [liftSource,ix,jx,ite_false,ite_true]
    grind
  · by_cases jx : e.j = v
    · have d : src v e.j < src v e.i := by rw [jx]; exact src_less v e.i ix
      simp only [liftSource,ix,jx,ite_false,ite_true]
      grind
    · simpa [liftSource,ix,jx] using e0

theorem source_same (M : Model m K) (v : Fin m) {L : Batch m K}
    (missing : ¬Covered L v) : Agree L M (liftSource M v) := by
  intro q mem
  cases q with
  | single i x =>
    by_cases h : i = v
    · subst i
      have zero : x = 0 := Classical.byContradiction (fun nz => missing ⟨x,nz,mem⟩)
      simp only [answer,zero,Lean.Grind.Semiring.mul_zero]
    · simp [answer,liftSource,h]
  | pair e x y =>
    simp only [answer,liftSource]
    split <;> split <;> grind

theorem singleton_required {P : Policy m K} (ok : Correct P) (v : Fin m) :
    Covered (joint P) v := by
  apply Classical.byContradiction
  intro missing
  let M := extend P.first (src v)
  have h := extend_ok P.first (src_total v)
  have valid := source_valid M v h (fun _ => neq_one)
  have eq := on_branch ok M (liftSource M v) (extend_valid _ (src_total _))
    valid (src v) (fun _ _ => rfl) (source_same _ _ missing)
  have clash := recover_a eq v
  simp only [liftSource,ite_true] at clash
  grind

#print axioms singleton_required
end Batch
