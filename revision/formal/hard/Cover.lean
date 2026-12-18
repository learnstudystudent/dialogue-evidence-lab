import Gates

namespace Hard
variable {A B C : Type} {G : Trip A B C} {D S : Choice A B C} {P : Menu}
variable {a : A} {b : B} {c : C} {k : Nat}

theorem a_nn (S : Choice A B C) (a : A) : 0 ≤ xA soft S a := by
  cases h : S.a a <;> simp [xA,soft,bit,h]

theorem a_on (h : S.a a = true) : xA soft S a = 1 := by simp [xA,soft,bit,h]
theorem a_off (h : S.a a = false) : xA soft S a = 0 := by simp [xA,soft,h]

theorem b_on (h : S.b b = true) :
    xB soft G S P b =
      runU soft P.series + incoming G.left (fun a => G.ab a b) (xA soft S) := by
  simp [xB,soft,bit,h]
theorem b_off (h : S.b b = false) : xB soft G S P b = 0 := by simp [xB,soft,h]

theorem c_on (h : S.c c = true) :
    xC soft G S P c =
      incoming G.left (fun a => G.ac a c) (xA soft S) +
      incoming G.middle (fun b => G.bc b c) (xB soft G S P) := by
  simp [xC,soft,bit,h]
theorem c_off (h : S.c c = false) : xC soft G S P c = 0 := by simp [xC,soft,h]

theorem b_nn (G : Trip A B C) (S : Choice A B C) (P : Menu) (b : B) :
    0 ≤ xB soft G S P b := by
  cases h : S.b b
  · rw [b_off h]; exact Int.le_refl _
  · rw [b_on h]
    exact Int.add_nonneg (chain_nn _) (incoming_nn (a_nn _))

theorem c_nn (G : Trip A B C) (S : Choice A B C) (P : Menu) (c : C) :
    0 ≤ xC soft G S P c := by
  cases h : S.c c
  · rw [c_off h]; exact Int.le_refl _
  · rw [c_on h]
    exact Int.add_nonneg (incoming_nn (a_nn _)) (incoming_nn (b_nn _ _ _))

theorem output_b (G : Trip A B C) (S : Choice A B C) (h : P.v = true) (b : B) :
    xB soft G S P b ≤ output soft G S P := by
  have le := tally_ge (b_nn G S P) (G.middle.all b)
  have nn := tally_nn (l:=G.right.xs) (c_nn G S P)
  rw [output,h]
  change _ ≤ 0 + tally G.middle.xs (xB soft G S P) + tally G.right.xs (xC soft G S P)
  omega

theorem output_c (G : Trip A B C) (S : Choice A B C) (h : P.v = false) (c : C) :
    xC soft G S P c ≤ output soft G S P := by
  rw [output,h]
  change _ ≤ 0 + tally G.right.xs (xC soft G S P)
  rw [Int.zero_add]
  exact tally_ge (c_nn G S P) (G.right.all c)

private theorem excluded {x y s : Bool} (covered : x = true ∨ y = true)
    (off : y = false) (rem : s = true → x = false) : s = false := by
  cases s <;> grind

theorem covered_safe (cover : Cover G D) : Safe soft G k D := by
  intro P S legal available
  have zeroC (c : C) : xC soft G S P c = 0 := by
    cases h : S.c c
    · exact c_off h
    have dc := available.2.2 c h
    have za (a : A) (edge : G.ac a c = true) : xA soft S a = 0 :=
      a_off (excluded (cover.2.1 a c edge) dc (available.1 a))
    have zb (b : B) (edge : G.bc b c = true) : xB soft G S P b = 0 :=
      b_off (excluded (cover.2.2 b c edge) dc (available.2.1 b))
    rw [c_on h,incoming_zero (edge:=fun a => G.ac a c) za,
      incoming_zero (edge:=fun b => G.bc b c) zb]
    rfl
  rw [unchanged,output,tally_zero (fun i _ => zeroC i)]
  cases on : P.v
  · rfl
  have zeroB (b : B) : xB soft G S P b = 0 := by
    cases h : S.b b
    · exact b_off h
    have db := available.2.1 b h
    have za (a : A) (edge : G.ab a b = true) : xA soft S a = 0 :=
      a_off (excluded (cover.1 a b edge) db (available.1 a))
    rw [b_on h,budget_exclusion legal on,incoming_zero (edge:=fun a => G.ab a b) za]
    rfl
  rw [tally_zero (fun i _ => zeroB i)]
  rfl

theorem ab_test (pos : 0 < k) (edge : G.ab a b = true)
    (ha : S.a a = true) (hb : S.b b = true) :
    1 ≤ output soft G S (onlyV k) := by
  have le := output_b G S (P:=onlyV k) rfl b
  rw [b_on hb,budget_exclusion (onlyV_ok pos) rfl] at le
  have hit := incoming_ge (v:=G.left) (edge:=fun i => G.ab i b)
    (i:=a) (a_nn S) edge
  rw [a_on ha] at hit
  omega

theorem ac_test (k : Nat) (edge : G.ac a c = true)
    (ha : S.a a = true) (hc : S.c c = true) :
    1 ≤ output soft G S (blank k) := by
  have le := output_c G S (P:=blank k) rfl c
  rw [c_on hc] at le
  have hit := incoming_ge (v:=G.left) (edge:=fun i => G.ac i c)
    (i:=a) (a_nn S) edge
  rw [a_on ha] at hit
  have nn := incoming_nn (v:=G.middle) (edge:=fun i => G.bc i c) (b_nn G S (blank k))
  omega

theorem bc_test (pos : 0 < k) (edge : G.bc b c = true)
    (hb : S.b b = true) (hc : S.c c = true) :
    1 ≤ output soft G S (onlyU k) := by
  have le := output_c G S (P:=onlyU k) rfl c
  rw [c_on hc] at le
  have hit := incoming_ge (v:=G.middle) (edge:=fun i => G.bc i c)
    (i:=b) (b_nn G S (onlyU k)) edge
  rw [b_on hb,all_true pos] at hit
  have a := incoming_nn (v:=G.left) (edge:=fun i => G.ab i b) (a_nn S)
  have b := incoming_nn (v:=G.left) (edge:=fun i => G.ac i c) (a_nn S)
  omega

theorem safe_cover (pos : 0 < k) (safe : Safe soft G k D) : Cover G D := by
  have zero (P : Menu) (ok : Legal k P) : output soft G (rest D) P = 0 :=
    (safe P _ ok (rest_available D)).trans (unchanged _ _)
  refine ⟨?_,?_,?_⟩
  · intro a b edge
    cases left : D.a a
    · cases right : D.b b
      · have hit := ab_test (S:=rest D) pos edge
          (by simp [rest,left]) (by simp [rest,right])
        rw [zero _ (onlyV_ok pos)] at hit
        omega
      · exact Or.inr rfl
    · exact Or.inl rfl
  · intro a c edge
    cases left : D.a a
    · cases right : D.c c
      · have hit := ac_test (S:=rest D) k edge
          (by simp [rest,left]) (by simp [rest,right])
        rw [zero _ (blank_ok k)] at hit
        omega
      · exact Or.inr rfl
    · exact Or.inl rfl
  · intro b c edge
    cases left : D.b b
    · cases right : D.c c
      · have hit := bc_test (S:=rest D) pos edge
          (by simp [rest,left]) (by simp [rest,right])
        rw [zero _ (onlyU_ok k)] at hit
        omega
      · exact Or.inr rfl
    · exact Or.inl rfl

theorem soft_iff (pos : 0 < k) :
    Safe soft G k D ↔ Cover G D := ⟨safe_cover pos,covered_safe⟩

theorem hard_iff (pos : 0 < k) :
    Safe hard G k D ↔ Cover G D := by rw [hard_eq_soft]; exact soft_iff pos

#print axioms covered_safe
#print axioms safe_cover
#print axioms soft_iff
#print axioms hard_iff
end Hard
