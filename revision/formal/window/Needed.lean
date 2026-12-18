import Scan
namespace Window
variable {α : Type}

def Locked (low : Low) (d x : History α) :=
  x.length = d.length ∧
    ∀ i, i < x.length → low i = false → label x i = label d i

/-- This ideal list is a function of the hidden truth. It is used to
    count and characterize required questions, not to implement scanning. -/
def needed (low : Low) : Nat → Nat → History α → List Nat
  | 0,_,_ => []
  | _+1,_,[] => []
  | n+1,p,x::xs => askAt p (low p) (needed low (spend n x) (p+1) xs)

def required (low : Low) (k : Nat) (x : History α) := needed low (k+1) 0 x

theorem askAt_mem (j p : Nat) (b : Bool) (qs : List Nat) :
    j ∈ askAt p b qs ↔ (j = p ∧ b = true) ∨ j ∈ qs := by
  cases b <;> simp [askAt]

theorem needed_ge {low : Low} {n p i : Nat} {x : History α}
    (mem : i ∈ needed low n p x) : p ≤ i := by
  induction x generalizing n p with
  | nil => cases n <;> contradiction
  | cons x xs ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [needed,askAt_mem] at mem
      rcases mem with ⟨rfl,_⟩|tail
      · exact Nat.le_refl _
      · have := ih tail
        omega

theorem needed_nd (low : Low) (n p : Nat) (x : History α) :
    (needed low n p x).Nodup := by
  induction x generalizing n p with
  | nil => cases n <;> simp [needed]
  | cons x xs ih =>
    cases n with
    | zero => simp [needed]
    | succ n =>
      have tail := ih (spend n x) (p+1)
      rw [needed,askAt]
      split
      · exact List.nodup_cons.mpr ⟨fun mem => Nat.not_succ_le_self _ (needed_ge mem),tail⟩
      · exact tail

theorem needed_mem (low : Low) (n p : Nat) (x : History α) (i : Nat) :
    p+i ∈ needed low n p x ↔ Inside n x i ∧ low (p+i) = true := by
  induction x generalizing n p i with
  | nil => cases n <;> simp [needed,Inside]
  | cons x xs ih =>
    cases n with
    | zero => simp [needed,Inside]
    | succ n =>
      rw [needed,askAt_mem]
      cases i with
      | zero =>
        have out : p ∉ needed low (spend n x) (p+1) xs :=
          fun m => Nat.not_succ_le_self _ (needed_ge m)
        simp [out,inside_zero]
      | succ i =>
        have ne : p+(i+1) ≠ p := by omega
        simp only [ne,false_and,false_or,inside_succ]
        rw [show p+(i+1)=p+1+i by omega,ih]

theorem required_mem (low : Low) (k : Nat) (x : History α) (i : Nat) :
    i ∈ required low k x ↔ WindowAt k x i ∧ low i = true := by
  simpa [required,inside_iff] using needed_mem low (k+1) 0 x i

/-- The scan visits exactly this set whenever there is no high-confidence
    error in the truth window, even if the draft has older errors. -/
theorem questions (low : Low) (n p : Nat) (d x : History α)
    (len : x.length = d.length) (ok : Trusted low n p d x) :
    (scan low n p d x).asked = needed low n p x := by
  induction x generalizing n p d with
  | nil => cases d <;> cases n <;> rfl
  | cons x xs ih =>
    cases d with
    | nil => simp at len
    | cons a ds =>
      cases n with
      | zero => rfl
      | succ n =>
        obtain ⟨good,tail⟩ := (trusted_cons _ _ _ _ _ _ _).mp ok
        have same : (if low p then x else a) = x := by
          cases h : low p
          · exact (good h).symm
          · rfl
        have rest := ih _ _ ds (by simpa using len) tail
        simp only [scan,record,same,needed,rest]

theorem locked_trusted {low : Low} {d x : History α} (ok : Locked low d x) (k : Nat) :
    Trusted low (k+1) 0 d x := by
  intro i inside off
  exact ok.2 i inside.1 (by simpa using off)

theorem asked_exact {low : Low} {d x : History α} (ok : Locked low d x) (k : Nat) :
    (audit low k d x).asked = required low k x :=
  questions low _ _ _ _ ok.1 (locked_trusted ok k)

#print axioms required_mem
#print axioms asked_exact
end Window
