/- Lean 4.36, core library only.
Each observed output has a path (nearest first). A command assigns an absolute
shift relative to the baseline. "none" differs from "some 0". -/
namespace Revision

abbrev Command := Nat → Option Int

def response : List Nat → Command → Int
  | [], _ => 0
  | x :: xs, f => (f x).getD (response xs f)

def one (f : Command) : Prop := ∃ i, ∀ x, x ≠ i → f x = none
def two (f : Command) : Prop := ∃ i j, ∀ x, x ≠ i → x ≠ j → f x = none

def pulse (i : Nat) (d : Int) : Command :=
  fun x => if x = i then some d else none

theorem pulse_eval (xs : List Nat) (i : Nat) (d : Int) :
    response xs (pulse i d) = if i ∈ xs then d else 0 := by
  induction xs with
  | nil => simp [response]
  | cons a xs ih =>
    by_cases h : a = i
    · subst a
      simp [response, pulse]
    · rw [response, ih]
      simp [pulse, h, Ne.symm h]

theorem empty_eval (xs : List Nat) : response xs (fun _ => none) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa [response] using ih

theorem single_iff (xs ys : List Nat) :
    (∀ f, one f → response xs f = response ys f) ↔ (∀ i, i ∈ xs ↔ i ∈ ys) := by
  constructor
  · intro h i
    have e := h (pulse i 1) ⟨i, by intro x hx; simp [pulse, hx]⟩
    rw [pulse_eval, pulse_eval] at e
    by_cases hx : i ∈ xs <;> by_cases hy : i ∈ ys <;> simp_all
  · intro sets f hf
    obtain ⟨i, hi⟩ := hf
    cases v : f i with
    | none =>
      have h : f = (fun _ => none) := by
        funext x
        by_cases hx : x = i
        · exact hx ▸ v
        · exact hi x hx
      rw [h, empty_eval, empty_eval]
    | some d =>
      have h : f = pulse i d := by
        funext x
        by_cases hx : x = i
        · subst x
          simp [pulse, v]
        · simp [pulse, hx, hi x hx]
      simp only [h, pulse_eval, sets i]

def without (a : Nat) (f : Command) : Command :=
  fun x => if x = a then none else f x

theorem absent (a : Nat) (xs : List Nat) (f : Command) (h : a ∉ xs) :
    response xs (without a f) = response xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at h
    rw [response, response, ih h.2]
    simp [without, Ne.symm h.1]

theorem two_iff (xs ys : List Nat) (hx : xs.Nodup) (hy : ys.Nodup) :
    (∀ f, two f → response xs f = response ys f) ↔ xs = ys := by
  refine ⟨?_, fun h _ _ => by rw [h]⟩
  induction xs generalizing ys with
  | nil =>
    intro e
    cases ys with
    | nil => rfl
    | cons b bs =>
      have p := e (pulse b 1) ⟨b, b, by intro x h _; simp [pulse, h]⟩
      simp [response, pulse] at p
  | cons a xs ih =>
    intro e
    cases ys with
    | nil =>
      have p := e (pulse a 1) ⟨a, a, by intro x h _; simp [pulse, h]⟩
      simp [response, pulse] at p
    | cons b bs =>
      by_cases h : a = b
      · subst b
        obtain ⟨hax, hxs⟩ := List.nodup_cons.mp hx
        obtain ⟨hab, hbs⟩ := List.nodup_cons.mp hy
        apply congrArg (List.cons a)
        apply ih bs hxs hbs
        intro f hf
        obtain ⟨i, j, hs⟩ := hf
        have ht : two (without a f) := by
          exact ⟨i, j, by intro x hi hj; simp [without, hs x hi hj]⟩
        have v := e (without a f) ht
        rw [response, response, absent a xs f hax, absent a bs f hab] at v
        simpa [without] using v
      · let g : Command := fun x => if x = a then some 1 else if x = b then some 2 else none
        have p := e g ⟨a, b, by intro x ha hb; simp [g, ha, hb]⟩
        simp [response, g, Ne.symm h] at p

theorem saturation (xs ys : List Nat) (hx : xs.Nodup) (hy : ys.Nodup) :
    (∀ f, two f → response xs f = response ys f) ↔
    (∀ f, response xs f = response ys f) := by
  constructor
  · intro h f
    rw [(two_iff xs ys hx hy).mp h]
  · exact fun h f _ => h f

theorem strict_example :
    (∀ f, one f → response [0,1,2] f = response [0,2,1] f) ∧
    ¬ (∀ f, two f → response [0,1,2] f = response [0,2,1] f) := by
  constructor
  · apply (single_iff _ _).mpr
    intro i
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact or_congr Iff.rfl or_comm
  · rw [two_iff _ _ (by decide) (by decide)]
    decide

#print axioms single_iff
#print axioms two_iff
#print axioms saturation
#print axioms strict_example
end Revision
