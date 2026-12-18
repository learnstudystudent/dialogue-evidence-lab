import Deletion
namespace Window
variable {α : Type}

def label (x : History α) (i : Nat) : Option α := x[i]?.join

def writes : History α → Nat
  | [] => 0
  | none::xs => writes xs
  | some _::xs => writes xs + 1

/-- n is the maximum number of writes still of interest. -/
def spend (n : Nat) (x : Option α) := if x.isSome then n else n+1

def Inside (n : Nat) (x : History α) (i : Nat) :=
  i < x.length ∧ writes (x.take i) < n

def WindowAt (k : Nat) (x : History α) (i : Nat) :=
  i < x.length ∧ writes (x.take i) ≤ k

def Matches (n : Nat) (x y : History α) :=
  ∀ i, Inside n x i → label x i = label y i

theorem inside_iff (k : Nat) (x : History α) (i : Nat) :
    Inside (k+1) x i ↔ WindowAt k x i := by
  unfold Inside WindowAt
  omega

theorem label_zero (x : Option α) (xs : History α) : label (x::xs) 0 = x := by
  simp [label]

theorem label_succ (x : Option α) (xs : History α) (i : Nat) :
    label (x::xs) (i+1) = label xs i := by simp [label]

theorem inside_zero (x : Option α) (xs : History α) (n : Nat) :
    Inside (n+1) (x::xs) 0 := by simp [Inside,writes]

theorem inside_succ (x : Option α) (xs : History α) (n i : Nat) :
    Inside (n+1) (x::xs) (i+1) ↔ Inside (spend n x) xs i := by
  cases x <;> simp [Inside,writes,spend]

theorem matches_cons (x y : Option α) (xs ys : History α) (n : Nat) :
    Matches (n+1) (x::xs) (y::ys) ↔ x = y ∧ Matches (spend n x) xs ys := by
  constructor
  · intro h
    refine ⟨by simpa [label_zero] using h 0 (inside_zero _ _ _),?_⟩
    intro i hi
    simpa [label_succ] using h (i+1) ((inside_succ _ _ _ _).mpr hi)
  · rintro ⟨eq,h⟩ i hi
    cases i with
    | zero => simpa [label_zero] using eq
    | succ i =>
      simpa [label_succ] using h i ((inside_succ _ _ _ _).mp hi)

private theorem no_head {p n : Nat} (xs : History α) (a : α) :
    (p,a) ∉ (entries (p+1) xs).take n := by
  intro h
  have mem := List.mem_of_mem_take h
  have bad : p+1 ≤ p := (positions _ _ mem).1
  omega

theorem entries_cons (x y : Option α) (xs ys : History α) (n p : Nat) :
    (entries p (x::xs)).take (n+1) = (entries p (y::ys)).take (n+1) ↔
      x = y ∧ (entries (p+1) xs).take (spend n x) =
              (entries (p+1) ys).take (spend n x) := by
  cases x <;> cases y
  · simp [entries,spend]
  · rename_i a
    simp [entries]
    intro eq
    exact no_head (p:=p) (n:=n+1) xs a (eq.symm ▸ List.mem_cons_self)
  · rename_i a
    simp [entries]
    intro eq
    exact no_head (p:=p) (n:=n+1) ys a (eq ▸ List.mem_cons_self)
  · simp [entries,spend]

theorem entries_iff (n p : Nat) (x y : History α) (aligned : x.length = y.length) :
    (entries p x).take n = (entries p y).take n ↔ Matches n x y := by
  induction x generalizing n p y with
  | nil => cases y <;> simp [Matches,Inside] at *
  | cons x xs ih =>
    cases y with
    | nil => simp at aligned
    | cons y ys =>
      cases n with
      | zero => simp [Matches,Inside]
      | succ n =>
        rw [entries_cons,matches_cons,ih _ _ _ (by simpa using aligned)]

theorem window_iff (k : Nat) (x y : History α) (aligned : x.length = y.length) :
    Equivalent k x y ↔ ∀ i, WindowAt k x i → label x i = label y i := by
  rw [signature_iff]
  unfold signature
  rw [entries_iff _ _ _ _ aligned]
  simp only [Matches,inside_iff]

#print axioms entries_iff
#print axioms window_iff
end Window
