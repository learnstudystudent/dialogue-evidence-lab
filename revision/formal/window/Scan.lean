import Prefix

namespace Window
variable {α : Type}
abbrev Low := Nat → Bool

structure Result (α : Type) where
  asked : List Nat
  final : History α

def askAt (p : Nat) (ask : Bool) (qs : List Nat) := if ask then p::qs else qs
def record (p : Nat) (ask : Bool) (v : Option α) (r : Result α) : Result α :=
  ⟨askAt p ask r.asked,v::r.final⟩

/-- Start at position p. n is the number of further writes to collect.
    When n reaches zero, retain the rest of the draft without querying it. -/
def scan (low : Low) : Nat → Nat → History α → History α → Result α
  | 0,_,d,_ => ⟨[],d⟩
  | _+1,_,[],_ => ⟨[],[]⟩
  | _+1,_,a::ds,[] => ⟨[],a::ds⟩
  | n+1,p,a::ds,x::xs =>
    let v := if low p then x else a
    record p (low p) v (scan low (spend n v) (p+1) ds xs)

def audit (low : Low) (k : Nat) (draft truth : History α) :=
  scan low (k+1) 0 draft truth

def Trusted (low : Low) (n p : Nat) (d x : History α) :=
  ∀ i, Inside n x i → low (p+i) = false → label x i = label d i

theorem trusted_cons (low : Low) (n p : Nat) (a x : Option α) (ds xs : History α) :
    Trusted low (n+1) p (a::ds) (x::xs) ↔
      (low p = false → x = a) ∧ Trusted low (spend n x) (p+1) ds xs := by
  constructor
  · intro h
    refine ⟨fun off => ?_,?_⟩
    · simpa [label_zero] using h 0 (inside_zero _ _ _) off
    · intro i inside off
      have e : p+(i+1) = p+1+i := by omega
      simpa [label_succ] using h (i+1) ((inside_succ _ _ _ _).mpr inside) (by rwa [e])
  · rintro ⟨head,tail⟩ i inside off
    cases i with
    | zero => simpa [label_zero] using head off
    | succ i =>
      have e : p+(i+1) = p+1+i := by omega
      rw [e] at off
      simpa [label_succ] using tail i ((inside_succ _ _ _ _).mp inside) off

theorem scan_length (low : Low) (n p : Nat) (d x : History α) :
    (scan low n p d x).final.length = d.length := by
  induction x generalizing d n p with
  | nil => cases d <;> cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => cases d <;> rfl
    | succ n =>
      cases d with
      | nil => rfl
      | cons a ds => simp only [scan,record,List.length_cons,ih]

theorem scan_matches (low : Low) (n p : Nat) (d x : History α) (len : x.length = d.length) :
    Matches n x (scan low n p d x).final ↔ Trusted low n p d x := by
  induction x generalizing d n p with
  | nil => simp [Matches,Trusted,Inside]
  | cons x xs ih =>
    cases d with
    | nil => simp at len
    | cons a ds =>
      have aligned : xs.length = ds.length := by simpa using len
      cases n with
      | zero => simp [Matches,Trusted,Inside]
      | succ n =>
        rw [trusted_cons]
        simp only [scan,record,matches_cons]
        cases h : low p with
        | true => simp [ih _ _ _ aligned]
        | false =>
          by_cases eq : x = a
          · subst a
            simp [ih _ _ _ aligned]
          · simp [eq]

theorem success_iff (low : Low) (k : Nat) (d x : History α) (len : x.length = d.length) :
    Equivalent k x (audit low k d x).final ↔
    ∀ i, WindowAt k x i → low i = false → label x i = label d i := by
  have aligned : x.length = (audit low k d x).final.length :=
    len.trans (scan_length _ _ _ _ _).symm
  rw [signature_iff]
  unfold signature
  rw [entries_iff _ _ _ _ aligned]
  unfold audit
  rw [scan_matches _ _ _ _ _ len]
  simp only [Trusted,inside_iff,Nat.zero_add]

theorem error_iff (low : Low) (k : Nat) (d x : History α) (len : x.length = d.length) :
    ¬Equivalent k x (audit low k d x).final ↔
    ∃ i, WindowAt k x i ∧ low i = false ∧ label x i ≠ label d i := by
  rw [success_iff _ _ _ _ len]
  constructor
  · intro no
    apply Classical.byContradiction
    intro none
    exact no (fun i inside off => Classical.byContradiction
      (fun ne => none ⟨i,inside,off,ne⟩))
  · rintro ⟨i,inside,off,ne⟩ h
    exact ne (h i inside off)

#print axioms success_iff
#print axioms error_iff
end Window
