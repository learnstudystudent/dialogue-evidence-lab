import Std

namespace Hard

/-- A finite vertex or edge type, explicitly enumerated. The parts may
    have different types or be empty. -/
structure Enum (V : Type) where
  xs : List V
  nd : xs.Nodup
  all : ∀ i, i ∈ xs

structure Trip (A B C : Type) where
  left : Enum A
  middle : Enum B
  right : Enum C
  ab : A → B → Bool
  ac : A → C → Bool
  bc : B → C → Bool

structure Choice (A B C : Type) where
  a : A → Bool
  b : B → Bool
  c : C → Bool

variable {A B C V : Type}

def Cover (G : Trip A B C) (D : Choice A B C) :=
  (∀ a b, G.ab a b = true → D.a a = true ∨ D.b b = true) ∧
  (∀ a c, G.ac a c = true → D.a a = true ∨ D.c c = true) ∧
  (∀ b c, G.bc b c = true → D.b b = true ∨ D.c c = true)

def size (l : List V) (f : V → Bool) := (l.filter f).length

def price (G : Trip A B C) (D : Choice A B C) :=
  size G.left.xs D.a + size G.middle.xs D.b + size G.right.xs D.c

def Available (D S : Choice A B C) :=
  (∀ a, S.a a = true → D.a a = false) ∧
  (∀ b, S.b b = true → D.b b = false) ∧
  (∀ c, S.c c = true → D.c c = false)

def noneChosen (A B C : Type) : Choice A B C :=
  ⟨fun _ => false, fun _ => false, fun _ => false⟩

def rest (D : Choice A B C) : Choice A B C :=
  ⟨fun a => !(D.a a),fun b => !(D.b b),fun c => !(D.c c)⟩

theorem rest_available (D : Choice A B C) : Available D (rest D) := by
  simp [Available,rest]

/-- A right-associated sequence of binary additions can implement this
    expression with one auxiliary sum node per element. -/
def tally (l : List V) (f : V → Int) : Int :=
  match l with
  | [] => 0
  | a::s => f a + tally s f

theorem tally_zero {l : List V} {f : V → Int} (h : ∀ i ∈ l, f i = 0) :
    tally l f = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [tally,h a List.mem_cons_self,ih (fun i m => h i (List.mem_cons_of_mem _ m))]
    rfl

theorem tally_nn {l : List V} {f : V → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ tally l f := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a _ ih =>
    rw [tally]
    have := h a
    omega

theorem tally_ge {l : List V} {f : V → Int} (h : ∀ i, 0 ≤ f i)
    {a : V} (mem : a ∈ l) : f a ≤ tally l f := by
  induction l with
  | nil => contradiction
  | cons b s ih =>
    rw [tally]
    rcases List.mem_cons.mp mem with eq | m
    · subst a
      have := tally_nn (l:=s) h
      omega
    · have := ih m
      have := h b
      omega

def incoming (v : Enum V) (edge : V → Bool) (x : V → Int) :=
  tally v.xs (fun i => if edge i then x i else 0)

theorem incoming_zero {v : Enum V} {edge : V → Bool} {x : V → Int}
    (zero : ∀ i, edge i = true → x i = 0) : incoming v edge x = 0 := by
  apply tally_zero
  intro i _
  split
  · exact zero i ‹_›
  · rfl

theorem incoming_nn {v : Enum V} {edge : V → Bool} {x : V → Int}
    (nn : ∀ i, 0 ≤ x i) : 0 ≤ incoming v edge x := by
  apply tally_nn
  intro i
  split
  · exact nn i
  · exact Int.le_refl _

theorem incoming_ge {v : Enum V} {edge : V → Bool} {x : V → Int}
    (nn : ∀ i, 0 ≤ x i) {i : V} (linked : edge i = true) :
    x i ≤ incoming v edge x := by
  have eligible (j) : 0 ≤ if edge j then x j else 0 := by
    split
    · exact nn j
    · exact Int.le_refl _
  have h := tally_ge eligible (v.all i)
  simpa [linked,incoming] using h

end Hard
