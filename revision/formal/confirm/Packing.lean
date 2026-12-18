import Hitting

namespace Confirm
open FieldEffect Marked
variable {E V K T X : Type}

structure Challenge (E : Type) where
  amount : Rat
  test : List E

structure Receipt (V E : Type) where
  fields : List V
  cost : Rat
  packing : List (Challenge E)

open Classical in
/-- Per test and field, include the amount once iff a private event at
    that field is present. No charge for a shared event at the same site. -/
noncomputable def load (site : E → V) (p : E → Bool) (q : Challenge E) (j : V) : Rat :=
  if Uses site p q.test j then q.amount else 0

def RealTests (F : List E → Prop) (target : T → V)
    (x z : List E → V → K) (L : List (Challenge E)) :=
  ∀ q ∈ L, 0 < q.amount ∧ Changes F target x z q.test

def Within (site : E → V) (p : E → Bool) (c : V → Rat) (L : List (Challenge E)) :=
  ∀ j, PrivateField site p j → total L (fun q => load site p q j) ≤ c j

def Optimal (site : E → V) (p : E → Bool) (F : List E → Prop)
    (target : T → V) (x z : List E → V → K) (c : V → Rat) (A : List V) :=
  Allowed site p A ∧ Sufficient site p F target x z A ∧
    ∀ B, Allowed site p B → Sufficient site p F target x z B → total A c ≤ total B c

private theorem sum_le (l : List X) (f g : X → Rat)
    (h : ∀ x ∈ l, f x ≤ g x) : total l f ≤ total l g := by
  induction l with
  | nil => exact Rat.le_refl
  | cons x l ih =>
    have a := h x List.mem_cons_self
    have b := ih (fun y mem => h y (List.mem_cons_of_mem _ mem))
    rw [total,total]
    exact Rat.le_trans (Rat.add_le_add_right.mpr a) (Rat.add_le_add_left.mpr b)

private theorem sum_nn (l : List X) (f : X → Rat)
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ total l f := by
  have z : total l (fun _ => (0 : Rat)) = 0 := total_zero (fun _ _ => rfl)
  rw [←z]
  exact sum_le _ _ _ h

private theorem term_le {j : X} {l : List X} {f : X → Rat}
    (h : ∀ x ∈ l, 0 ≤ f x) (mem : j ∈ l) : f j ≤ total l f := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    have tail := fun (y : X) (m : y ∈ l) => h y (List.mem_cons_of_mem _ m)
    rw [total]
    rcases List.mem_cons.mp mem with eq | mem
    · subst j
      calc
        _ = f x + 0 := (Rat.add_zero _).symm
        _ ≤ _ := Rat.add_le_add_left.mpr (sum_nn l _ tail)
    · calc
        _ ≤ total l f := ih tail mem
        _ = 0 + total l f := (Rat.zero_add _).symm
        _ ≤ _ := Rat.add_le_add_right.mpr (h x List.mem_cons_self)

private theorem swap {Y : Type} (l : List X) (m : List Y) (f : X → Y → Rat) :
    total l (fun x => total m (f x)) = total m (fun y => total l (fun x => f x y)) := by
  induction l with
  | nil =>
    simp only [total]
    exact (total_zero (fun _ _ => rfl)).symm
  | cons x l ih =>
    simp only [total,ih]
    exact (total_add _ (f x) (fun y => total l (fun x => f x y))).symm

variable {site : E → V} {p : E → Bool} {F : List E → Prop} {target : T → V}
variable {x z : List E → V → K} {c : V → Rat}
variable {A : List V} {L : List (Challenge E)}

theorem challenge_le {q : Challenge E} (positive : 0 < q.amount)
    (touch : Touched site p A q.test) : q.amount ≤ total A (load site p q) := by
  obtain ⟨j,mem,use⟩ := touch
  have eq : load site p q j = q.amount := by simp [load,use]
  rw [←eq]
  apply term_le _ mem
  intro i _
  unfold load
  split
  · exact Rat.le_of_lt positive
  · exact Rat.le_refl

/-- A weighted list of actual counterexamples charges at least its weight
    to every sufficient set, and at most the set's total price. -/
theorem lower (tests : RealTests F target x z L) (cap : Within site p c L)
    (allowed : Allowed site p A) (ok : Sufficient site p F target x z A) :
    total L Challenge.amount ≤ total A c := by
  calc
    _ ≤ total L (fun q => total A (load site p q)) := by
      apply sum_le
      intro q mem
      obtain ⟨pos,real⟩ := tests q mem
      exact challenge_le pos (touches_tests target ok real)
    _ = total A (fun j => total L (fun q => load site p q j)) :=
      swap L A (load site p)
    _ ≤ total A c := sum_le _ _ _ (fun j mem => cap j (allowed.2 j mem))

theorem prices_nonneg (tests : RealTests F target x z L) (cap : Within site p c L)
    (j : V) (privateSite : PrivateField site p j) : 0 ≤ c j := by
  apply Rat.le_trans _ (cap j privateSite)
  apply sum_nn
  intro q mem
  unfold load
  split
  · exact Rat.le_of_lt (tests q mem).1
  · exact Rat.le_refl

theorem optimal (tests : RealTests F target x z L) (cap : Within site p c L)
    (allowed : Allowed site p A) (ok : Sufficient site p F target x z A)
    (tight : total A c = total L Challenge.amount) :
    Optimal site p F target x z c A := by
  refine ⟨allowed,ok,?_⟩
  intro B legal solves
  rw [tight]
  exact lower tests cap legal solves

#print axioms lower
#print axioms prices_nonneg
#print axioms optimal
end Confirm
