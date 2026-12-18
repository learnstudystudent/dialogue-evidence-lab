import Count

namespace Batch
variable {m : Nat} {K : Type} [Lean.Grind.Field K]

def basis (z : Slot m) : Probe m K :=
  if h : z.1.val < z.2.val then .pair ⟨z.1,z.2,h⟩ 1 0
  else if g : z.2.val < z.1.val then .pair ⟨z.2,z.1,g⟩ 0 1
  else .single z.1 1

/-- The upper bound is nonadaptive and independent of the unknown order. -/
def direct (m : Nat) (K : Type) [Lean.Grind.Field K] : Policy m K :=
  ⟨(slots m).map basis,fun _ => []⟩

theorem identified {M N : Model m K}
    (h : Agree (probes (direct m K) M) M N) : answer M = answer N := by
  have listed (i j : Fin m) : answer M (basis (i,j)) = answer N (basis (i,j)) := by
    apply h
    exact List.mem_append_left _ (List.mem_map.mpr ⟨(i,j),all_slots i j,rfl⟩)
  have aeq (i : Fin m) : M.a i = N.a i := by
    have c := listed i i
    simp [basis,answer] at c
    grind
  have weq (e : Edge m) : M.w e = N.w e := by
    have c := listed e.i e.j
    have d := listed e.j e.i
    have i := aeq e.i
    have j := aeq e.j
    simp [basis,e.lt,Nat.not_lt.mpr (Nat.le_of_lt e.lt),answer] at c d
    cases e
    apply Prod.ext <;> grind
  funext q
  cases q <;> simp only [answer,aeq,weq]

theorem direct_correct (m : Nat) (K : Type) [Lean.Grind.Field K] :
    Correct (direct m K) :=
  fun _ _ _ _ h => identified h

theorem direct_cost (M : Model m K) :
    (probes (direct m K) M).length = m^2 := by
  simp [probes,direct,slots_length]

theorem exact_cost (m : Nat) (K : Type) [Lean.Grind.Field K] (d : Nat) :
    Feasible m K d ↔ m^2 ≤ d := by
  constructor
  · rintro ⟨P,h,q⟩
    exact lower h q
  · intro h
    exact ⟨direct m K,direct_correct m K,fun M _ => (direct_cost M).symm ▸ h⟩

#print axioms exact_cost
end Batch
