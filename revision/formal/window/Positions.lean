import Optimal

namespace Window
variable {α β σ : Type}

/-- Deletion lists can also be required to stay inside the given history. -/
def Valid (n : Nat) (D : List Nat) := ∀ i ∈ D, i < n

def restrict (n : Nat) (D : List Nat) := D.filter (fun i => decide (i < n))

theorem restrict_valid (n : Nat) (D : List Nat) : Valid n (restrict n D) :=
  fun _ mem => of_decide_eq_true (List.mem_filter.mp mem).2

theorem restricted (x : History α) (n : Nat) (len : x.length = n) (D : List Nat) :
    response x (restrict n D) = response x D := by
  apply view_congr
  intro e mem
  have lt := (positions _ _ mem).2
  have bound : e.1 < n := by omega
  simp [restrict,bound]

theorem valid_iff (k : Nat) (x y : History α) (len : x.length = y.length) :
    Equivalent k x y ↔
    ∀ D, Valid x.length D → D.Nodup → D.length ≤ k → response x D = response y D := by
  constructor
  · exact fun yes D _ => yes D
  · intro yes D nd cost
    have sub : List.Sublist (restrict x.length D) D := List.filter_sublist
    have h := yes _ (restrict_valid _ _) (List.Nodup.sublist sub nd)
      (Nat.le_trans sub.length_le cost)
    rwa [restricted x _ rfl,restricted y _ len.symm] at h

/-- Even a decoder guaranteed only on in-bounds deletion sets extends
    without more questions when the common length is known. -/
theorem decoder_extension {n k : Nat} {T : Plan α β} {F : History α → Prop}
    (len : ∀ x, F x → x.length = n)
    (decode : β → List Nat → Option (Event α))
    (works : ∀ x, F x → ∀ D, Valid n D → D.Nodup → D.length ≤ k →
      decode (run x T).2 D = response x D) : Correct F k T := by
  refine ⟨fun b D => decode b (restrict n D),?_⟩
  intro x legal D nd cost
  have sub : List.Sublist (restrict n D) D := List.filter_sublist
  exact (works x legal _ (restrict_valid n D) (List.Nodup.sublist sub nd)
    (Nat.le_trans sub.length_le cost)).trans (restricted x n (len x legal) D)

/-- A general confidence threshold, including ties among the questions.
    The statement needs only the comparison relation, no distributional
    assumptions about scores and no correctness assumption for high scores. -/
theorem threshold_iff [LE σ] (low : Low) (score : Nat → σ) (q : σ)
    (threshold : ∀ i, low i = true ↔ score i ≤ q)
    (k : Nat) (d x : History α) (len : x.length = d.length) :
    Equivalent k x (audit low k d x).final ↔
    ∀ i, WindowAt k x i → label x i ≠ label d i → score i ≤ q := by
  rw [success_iff _ _ _ _ len]
  constructor
  · intro ok i inside diff
    apply (threshold i).mp
    cases h : low i
    · exact False.elim (diff (ok i inside h))
    · rfl
  · intro all i inside off
    apply Classical.byContradiction
    intro ne
    have conflict := (threshold i).mpr (all i inside ne)
    rw [off] at conflict
    contradiction

#print axioms valid_iff
#print axioms decoder_extension
#print axioms threshold_iff
end Window
