import Policy

namespace Window
variable {α β : Type}

/-- Every unlocked coordinate has an alternative with all other replies
    unchanged. The low alternatives may depend on the position. -/
def Independent (low : Low) (F : History α → Prop) :=
  ∀ x, F x → ∀ i, i < x.length → low i = true →
    ∃ y, F y ∧ x.length = y.length ∧ label x i ≠ label y i ∧
      ∀ j, j ≠ i → label x j = label y j

def Product (low : Low) (d : History α) (options : Nat → Option α → Prop) (x : History α) :=
  Locked low d x ∧ ∀ i, i < x.length → low i = true → options i (label x i)

def Rich (low : Low) (d : History α) (options : Nat → Option α → Prop) :=
  ∀ i, i < d.length → low i = true →
    ∃ v w, options i v ∧ options i w ∧ v ≠ w

variable {F : History α → Prop} {low : Low} {d x : History α} {k : Nat}

theorem independent_product {options : Nat → Option α → Prop} (rich : Rich low d options) :
    Independent low (Product low d options) := by
  rintro x ⟨⟨len,high⟩,allowed⟩ i bound unlocked
  obtain ⟨v,w,vok,wok,ne⟩ := rich i (len ▸ bound) unlocked
  have alt : ∃ u, options i u ∧ label x i ≠ u := by
    by_cases eq : label x i = v
    · exact ⟨w,wok,eq.symm ▸ ne⟩
    · exact ⟨v,vok,eq⟩
  obtain ⟨u,ok,diff⟩ := alt
  have atI : label (x.set i u) i = u := by simp [label,bound]
  have other (j : Nat) (h : j ≠ i) : label x j = label (x.set i u) j := by
    simp [label,Ne.symm h]
  refine ⟨x.set i u,⟨⟨by simpa using len,?_⟩,?_⟩,by simp,by rwa [atI],other⟩
  · intro j hj locked
    have ne : j ≠ i := by intro eq; subst j; rw [unlocked] at locked; contradiction
    rw [←other j ne]
    exact high j (by simpa using hj) locked
  · intro j hj free
    by_cases eq : j = i
    · subst j
      rwa [atI]
    · rw [←other j eq]
      exact allowed j (by simpa using hj) free

theorem independent_locked [Nonempty α] (low : Low) (d : History α) :
    Independent low (Locked low d) := by
  let options : Nat → Option α → Prop := fun _ _ => True
  have rich : Rich low d options := by
    intro i _ _
    exact ⟨none,some (Classical.choice ‹Nonempty α›),trivial,trivial,by simp⟩
  have eq : Product low d options = Locked low d := by
    funext x
    simp [Product,options]
  rw [←eq]
  exact independent_product rich

theorem must_ask (independent : Independent low F) (legal : F x)
    {T : Plan α β} (correct : Correct F k T) {i : Nat}
    (inside : WindowAt k x i) (unlocked : low i = true) :
    i ∈ (run x T).1 := by
  apply Classical.byContradiction
  intro missed
  obtain ⟨y,valid,len,diff,other⟩ := independent x legal i inside.1 unlocked
  have trace : run x T = run y T := by
    apply indistinguishable
    intro j mem
    exact other j (fun eq => missed (eq ▸ mem))
  have obs := equal_output correct legal valid (congrArg Prod.snd trace)
  exact diff ((window_iff k x y len).mp obs i inside)

theorem strategy_questions (ok : Locked low d x) (k : Nat) :
    (run x (strategy low k d)).1 = required low k x := by
  rw [run_strategy _ _ _ _ ok.1]
  exact asked_exact ok k

theorem necessary (independent : Independent low F) (legal : F x)
    {T : Plan α β} (correct : Correct F k T) :
    required low k x ⊆ (run x T).1 := by
  intro i mem
  obtain ⟨inside,unlocked⟩ := (required_mem low k x i).mp mem
  exact must_ask independent legal correct inside unlocked

theorem instance_optimal (independent : Independent low F)
    (lock : ∀ x, F x → Locked low d x) (legal : F x) (k : Nat) :
    Correct F k (strategy low k d) ∧
    (run x (strategy low k d)).1 = required low k x ∧
    ∀ (γ : Type) (T : Plan α γ), Correct F k T →
      (run x (strategy low k d)).1.length ≤ (run x T).1.length := by
  have trace := strategy_questions (lock x legal) k
  refine ⟨strategy_correct k lock,trace,?_⟩
  intro γ T correct
  rw [trace]
  exact List.Nodup.length_le_of_subset (needed_nd _ _ _ _) (necessary independent legal correct)

theorem product_optimal {options : Nat → Option α → Prop} (rich : Rich low d options)
    (legal : Product low d options x) (k : Nat) :
    Correct (Product low d options) k (strategy low k d) ∧
    (run x (strategy low k d)).1 = required low k x ∧
    ∀ (γ : Type) (T : Plan α γ), Correct (Product low d options) k T →
      (run x (strategy low k d)).1.length ≤ (run x T).1.length :=
  instance_optimal (independent_product rich) (fun _ h => h.1) legal k

#print axioms independent_product
#print axioms independent_locked
#print axioms must_ask
#print axioms instance_optimal
#print axioms product_optimal
end Window
