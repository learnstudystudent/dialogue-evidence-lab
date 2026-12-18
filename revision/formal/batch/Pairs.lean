import Singles
namespace Batch
variable {m : Nat} {K : Type} [Lean.Grind.Field K]

def set (M : Model m K) (e : Edge m) (v : K × K) : Model m K where
  a := M.a
  w := fun g => if g = e then v else M.w g

def Points (r : Fin m → Nat) (e : Edge m) (v : K × K) :=
  (v.1 ≠ 0 → r e.i < r e.j) ∧ (v.2 ≠ 0 → r e.j < r e.i)

theorem replace_valid (L : Batch m K) {r : Fin m → Nat} (hr : Total r)
    (e : Edge m) (v : K × K) (points : Points r e v) :
    Valid (set (extend L r) e v) := by
  refine ⟨r,hr,?_⟩
  intro g
  by_cases same : g = e
  · subst g
    simp only [set,ite_true,extend]
    exact ⟨fun ne => ⟨points.1 ne,neq_one⟩,fun ne => ⟨points.2 ne,neq_one⟩⟩
  · simpa [set,same] using extend_ok L hr g

theorem uniqueness {P : Policy m K} (ok : Correct P) (e : Edge m)
    {r s : Fin m → Nat} (hr : Total r) (hs : Total s)
    (rest : ∀ g : Edge m, g ≠ e → (r g.i < r g.j ↔ s g.i < s g.j))
    (v : K × K) (points : Points s e v)
    (eq : ∀ x y, Probe.pair e x y ∈ joint P →
       ((extend P.first r).w e).1 * x + ((extend P.first r).w e).2 * y =
       v.1 * x + v.2 * y) :
    (extend P.first r).w e = v := by
  have a := extend_valid P.first hr
  have b := replace_valid P.first hs e v points
  have both : Agree (joint P) (extend P.first r) (set (extend P.first s) e v) := by
    intro q mem
    cases q with
    | single => rfl
    | pair g x y =>
      by_cases same : g = e
      · subst g
        have c := eq x y mem
        simp only [answer,set,ite_true, c]
        rfl
      · simp only [answer,set,same,ite_false,extend,rest g same]
  have id := on_branch ok _ _ a b r (fun _ _ => rfl) both
  simpa only [set,ite_true] using recover_w id e

theorem rank_required {P : Policy m K} (ok : Correct P) (e : Edge m) :
    RankTwo (joint P) e := by
  intro a b ker
  let l := lead e.i e.j
  let r := lead e.j e.i
  have hl : Total l := lead_total _ _
  have hr : Total r := lead_total _ _
  have lt : l e.i < l e.j := left_first e
  have gt : r e.j < r e.i := right_first e
  have rev : ¬ r e.i < r e.j := Nat.not_lt_of_ge (Nat.le_of_lt gt)
  have val_l : (extend P.first l).w e = ((weights P.first e).1,0) := by simp [extend,lt]
  have val_r : (extend P.first r).w e = (0,(weights P.first e).2) := by simp [extend,rev]
  by_cases za : a = 0
  · by_cases zb : b = 0
    · exact ⟨za,zb⟩
    have eq := uniqueness ok e hr hr (fun _ _ => Iff.rfl)
      (0,(weights P.first e).2 + b) ⟨fun h => False.elim (h rfl),fun _ => gt⟩ (by
        intro x y mem
        rw [val_r]
        have kill := ker x y mem
        simp only
        grind)
    rw [val_r] at eq
    have bad := congrArg Prod.snd eq
    simp only at bad
    grind
  by_cases zb : b = 0
  · have eq := uniqueness ok e hl hl (fun _ _ => Iff.rfl)
      ((weights P.first e).1 + a,0) ⟨fun _ => lt,fun h => False.elim (h rfl)⟩ (by
        intro x y mem
        rw [val_l]
        have kill := ker x y mem
        simp only
        grind)
    rw [val_l] at eq
    have bad := congrArg Prod.fst eq
    simp only at bad
    grind
  have nz := (wt_nonzero (both_of_joint za zb ker)).1
  have eq := uniqueness ok e hl hr (fun _ ne => same_order ne)
    (0,(weights P.first e).1 * b * a⁻¹) ⟨fun h => False.elim (h rfl),fun _ => gt⟩ (by
      intro x y mem
      rw [val_l]
      have kill := ker x y mem
      have inv := Lean.Grind.Field.mul_inv_cancel za
      simp only
      grind)
  rw [val_l] at eq
  exact False.elim (nz (congrArg Prod.fst eq))

#print axioms rank_required
end Batch
