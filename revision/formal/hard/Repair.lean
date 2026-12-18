import Subdivision

namespace Hard.Graph
variable {V E : Type} [DecidableEq V]
def addOne (i : V) (D : V → Bool) (x : V) := if x = i then true else D x

theorem add_le (i : V) (D : V → Bool) (l : List V) (nd : l.Nodup) :
    size l (addOne i D) ≤ size l D + 1 := by
  induction l with
  | nil => simp [size]
  | cons x l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    rw [size_cons,size_cons]
    by_cases eq : x = i
    · subst x
      have same := size_congr l (addOne i D) D (by
        intro j m
        have h : j ≠ i := fun e => ne (e ▸ m)
        simp [addOne,h])
      rw [same]
      simp [flag,addOne]
    · have := ih nd
      have h : addOne i D x = D x := by simp [addOne,eq]
      rw [h]
      omega

variable (G : Graph V E)

/-- Add one left endpoint per originally missed edge. Duplicated
    endpoints are inserted only once in the vertex set. -/
def repair (D : V → Bool) : List E → V → Bool
  | [] => D
  | e::l =>
    if G.missed D e then addOne (G.lo e) (repair D l) else repair D l

theorem keep {x : V} {D : V → Bool} (yes : D x = true) (l : List E) :
    G.repair D l x = true := by
  induction l with
  | nil => exact yes
  | cons e l ih =>
    rw [repair]
    split
    · simp [addOne,ih]
    · exact ih

theorem repair_edge (D : V → Bool) (l : List E) (e : E) (mem : e ∈ l) :
    G.repair D l (G.lo e) = true ∨ G.repair D l (G.hi e) = true := by
  induction l with
  | nil => contradiction
  | cons f l ih =>
    rw [repair]
    rcases List.mem_cons.mp mem with eq | m
    · subst f
      cases h : G.missed D e
      · have good : D (G.lo e) = true ∨ D (G.hi e) = true := by
          cases a : D (G.lo e) <;> cases b : D (G.hi e) <;> simp [missed,a,b] at *
        exact good.imp (fun le => G.keep le l) (fun ri => G.keep ri l)
      · exact Or.inl (by simp [addOne])
    · split
      · rcases ih m with left | right
        · exact Or.inl (by simp [addOne,left])
        · exact Or.inr (by simp [addOne,right])
      · exact ih m

theorem repair_covers (D : V → Bool) : G.Covers (G.repair D G.edges.xs) :=
  fun e => G.repair_edge D _ e (G.edges.all e)

theorem repair_le (D : V → Bool) (l : List E) :
    G.cost (G.repair D l) ≤ G.cost D + size l (G.missed D) := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons e l ih =>
    rw [size_cons,repair]
    cases h : G.missed D e
    · exact ih
    · have le : G.cost (addOne (G.lo e) (G.repair D l)) ≤ G.cost (G.repair D l) + 1 :=
        add_le _ _ _ G.vertices.nd
      simp only [ite_true,flag]
      omega

variable [DecidableEq E]

theorem repair_price {S : Choice V E E} (ok : Cover G.subdivide S) :
    G.edges.xs.length + G.cost (G.repair S.a G.edges.xs) ≤ price G.subdivide S := by
  have := G.cost_floor ok
  have := G.repair_le S.a G.edges.xs
  omega

theorem twice_subdivided (n : Nat) :
    (∃ D, G.Covers D ∧ G.cost D ≤ n) ↔
      ∃ S, Cover G.subdivide S ∧ price G.subdivide S ≤ G.edges.xs.length + n := by
  constructor
  · rintro ⟨D,ok,le⟩
    exact ⟨G.extend D,G.extend_cover D,by rw [G.cover_price ok]; omega⟩
  · rintro ⟨S,ok,le⟩
    have := G.repair_price ok
    exact ⟨_,G.repair_covers S.a,by omega⟩

theorem min_transfer {D : V → Bool} (ok : G.Covers D)
    (best : ∀ Y, G.Covers Y → G.cost D ≤ G.cost Y) :
    Cover G.subdivide (G.extend D) ∧
    price G.subdivide (G.extend D) = G.edges.xs.length + G.cost D ∧
    ∀ S, Cover G.subdivide S → G.edges.xs.length + G.cost D ≤ price G.subdivide S := by
  refine ⟨G.extend_cover D,G.cover_price ok,?_⟩
  intro S cov
  have := best _ (G.repair_covers S.a)
  have := G.repair_price cov
  omega

#print axioms repair_price
#print axioms twice_subdivided
#print axioms min_transfer
end Hard.Graph
