import Reduction

namespace Hard
variable {A B C : Type} {G : Trip A B C} {D : Choice A B C} {k : Nat}

/-- Same menu of k+1 shared actions, but every subset now fits. -/
def Unrestricted (gate : Gate) (G : Trip A B C) (k : Nat) (D : Choice A B C) :=
  ∀ P S, P.series.length = k → Available D S →
    output gate G S P = output gate G (noneChosen A B C) P

def MiddleAndAC (G : Trip A B C) (D : Choice A B C) :=
  (∀ b, D.b b = true) ∧
  (∀ a c, G.ac a c = true → D.a a = true ∨ D.c c = true)

theorem one_more (pos : 0 < k) :
    Unrestricted soft G k D ↔ MiddleAndAC G D := by
  constructor
  · intro ok
    have safe : Safe soft G k D := fun p s h => ok p s h.1
    refine ⟨?_,(safe_cover pos safe).2.1⟩
    intro b
    cases db : D.b b
    · let p : Menu := ⟨(onlyU k).series,true⟩
      have no := (ok p (rest D) (onlyU_ok k).1 (rest_available D)).trans (unchanged _ _)
      have le := output_b G (rest D) (P:=p) rfl b
      have selected : (rest D).b b = true := by simp [rest,db]
      have chain : runU soft p.series = 1 := all_true pos
      rw [no,b_on selected,chain] at le
      have := incoming_nn (v:=G.left) (edge:=fun i => G.ab i b) (a_nn (rest D))
      omega
    · rfl
  · rintro ⟨all,cover⟩ p s _ ⟨avail,free,openC⟩
    have zeroB (b : B) : xB soft G s p b = 0 := by
      have off : s.b b = false := by
        cases h : s.b b
        · rfl
        · have clash := free b h
          rw [all b] at clash
          contradiction
      exact b_off off
    have zeroC (c : C) : xC soft G s p c = 0 := by
      cases h : s.c c
      · exact c_off h
      have off := openC c h
      have zeroA (a : A) (edge : G.ac a c = true) : xA soft s a = 0 := by
        have taken := (cover a c edge).resolve_right (by rw [off]; decide)
        cases hs : s.a a
        · exact a_off hs
        · have clash := avail a hs
          rw [taken] at clash
          contradiction
      rw [c_on h,incoming_zero (edge:=fun i => G.ac i c) zeroA,
          incoming_zero (edge:=fun i => G.bc i c) (fun i _ => zeroB i)]
      rfl
    rw [unchanged,output,tally_zero (fun i _ => zeroB i),tally_zero (fun i _ => zeroC i)]
    cases p.v <;> rfl

theorem hard_one_more (pos : 0 < k) :
    Unrestricted hard G k D ↔ MiddleAndAC G D := by rw [hard_eq_soft]; exact one_more pos

#print axioms one_more
#print axioms hard_one_more
end Hard
