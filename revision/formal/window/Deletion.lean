import Std

namespace Window
abbrev History (α : Type) := List (Option α)
abbrev Event (α : Type) := Nat × α
variable {α : Type}

/-- Position 0 is the newest entry. Absence still consumes a position. -/
def entries (p : Nat) : History α → List (Event α)
  | [] => []
  | none :: xs => entries (p+1) xs
  | some a :: xs => (p,a) :: entries (p+1) xs

def view (D : List Nat) : List (Event α) → Option (Event α)
  | [] => none
  | e :: es => if e.1 ∈ D then view D es else some e

def response (x : History α) (D : List Nat) := view D (entries 0 x)

def Equivalent (k : Nat) (x y : History α) :=
  ∀ D : List Nat, D.Nodup → D.length ≤ k → response x D = response y D

def signature (k : Nat) (x : History α) := (entries 0 x).take (k+1)

def Ordered (es : List (Event α)) := es.Pairwise (fun e f => e.1 < f.1)

theorem positions (p : Nat) (x : History α) {e : Event α} (mem : e ∈ entries p x) :
    p ≤ e.1 ∧ e.1 < p + x.length := by
  induction x generalizing p with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.length_cons]
    cases a with
    | none =>
      have h := ih (p+1) mem
      omega
    | some a =>
      rw [entries] at mem
      rcases List.mem_cons.mp mem with eq | m
      · subst e
        simp
      · have h := ih (p+1) m
        omega

theorem ordered (p : Nat) (x : History α) : Ordered (entries p x) := by
  induction x generalizing p with
  | nil => exact .nil
  | cons a xs ih =>
    cases a with
    | none => exact ih (p+1)
    | some a =>
      exact .cons (fun e m => (positions _ _ m).1) (ih (p+1))

theorem view_congr {l : List (Event α)} {D F : List Nat}
    (h : ∀ e ∈ l, e.1 ∈ D ↔ e.1 ∈ F) : view D l = view F l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [view,h e List.mem_cons_self,ih (fun f m => h f (List.mem_cons_of_mem _ m))]

theorem ignore_head {e : Event α} {l : List (Event α)} (ord : Ordered (e::l))
    (D : List Nat) : view (e.1::D) (e::l) = view D l := by
  rw [view,ite_eq_left List.mem_cons_self]
  apply view_congr
  intro f m
  have ne : f.1 ≠ e.1 := Nat.ne_of_gt ((List.pairwise_cons.mp ord).1 f m)
  simp [ne]

theorem delete_head {e : Event α} {l : List (Event α)} (ord : Ordered (e::l))
    {D : List Nat} (m : e.1 ∈ D) : view D (e::l) = view (D.erase e.1) l := by
  rw [view,ite_eq_left m]
  apply view_congr
  intro f inside
  have ne : f.1 ≠ e.1 := Nat.ne_of_gt ((List.pairwise_cons.mp ord).1 f inside)
  exact (List.mem_erase_of_ne ne).symm

/-- Deletion sets are lists of distinct positions. -/
theorem take_iff (n : Nat) (l r : List (Event α)) (a : Ordered l) (b : Ordered r) :
    (∀ D : List Nat, D.Nodup → D.length < n → view D l = view D r) ↔ l.take n = r.take n := by
  induction n generalizing l r with
  | zero => simp
  | succ n ih =>
    constructor
    · intro all
      have head := all [] (by simp) (Nat.succ_pos _)
      cases l <;> cases r
      · rfl
      · simp [view] at head
      · simp [view] at head
      · rename_i e l f r
        have eq : e = f := by simpa [view] using head
        subst f
        rw [List.take_succ_cons,List.take_succ_cons]
        apply congrArg (List.cons e)
        apply (ih l r (List.pairwise_cons.mp a).2 (List.pairwise_cons.mp b).2).mp
        intro D nd small
        by_cases mem : e.1 ∈ D
        · have drop := all D nd (by omega)
          simpa [view,mem] using drop
        · have drop := all (e.1::D) (List.nodup_cons.mpr ⟨mem,nd⟩) (Nat.succ_lt_succ small)
          rwa [ignore_head a,ignore_head b] at drop
    · intro eq D nd small
      cases l <;> cases r
      · rfl
      · simp at eq
      · simp at eq
      · rename_i e l f r
        simp only [List.take_succ_cons,List.cons.injEq] at eq
        obtain ⟨rfl,eq⟩ := eq
        by_cases m : e.1 ∈ D
        · rw [delete_head a m,delete_head b m]
          apply (ih l r (List.pairwise_cons.mp a).2 (List.pairwise_cons.mp b).2).mpr eq
          · exact List.Nodup.sublist List.erase_sublist nd
          rw [List.length_erase_of_mem m]
          have := List.length_pos_of_mem m
          omega
        · simp [view,m]

theorem signature_iff (k : Nat) (x y : History α) :
    Equivalent k x y ↔ signature k x = signature k y := by
  have t := take_iff (k+1) _ _ (ordered 0 x) (ordered 0 y)
  constructor
  · intro all
    exact t.mp (fun D nd small => all D nd (Nat.le_of_lt_succ small))
  · intro eq D nd small
    exact t.mpr eq D nd (Nat.lt_succ_of_le small)

#print axioms signature_iff
end Window
