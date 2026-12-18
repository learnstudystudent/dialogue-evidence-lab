import Gates
namespace Hard
variable {V E : Type}

theorem size_cons (l : List V) (f : V → Bool) (i : V) :
    size (i::l) f = size l f + flag (f i) := by
  cases h : f i <;> simp [size,flag,h]

theorem size_congr (l : List V) (f g : V → Bool) (h : ∀ i ∈ l, f i = g i) :
    size l f = size l g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [size_cons,size_cons,h i List.mem_cons_self,ih (fun x m => h x (List.mem_cons_of_mem _ m))]

/-- A directed endpoint convention for an undirected graph. No simplicity
    assumption is needed by the size proof. -/
structure Graph (V E : Type) where
  vertices : Enum V
  edges : Enum E
  lo : E → V
  hi : E → V

namespace Graph
variable (G : Graph V E)

def Covers (D : V → Bool) := ∀ e, D (G.lo e) = true ∨ D (G.hi e) = true
def cost (D : V → Bool) := size G.vertices.xs D
def missed (D : V → Bool) (e : E) := !(D (G.lo e)) && !(D (G.hi e))

variable [DecidableEq V] [DecidableEq E]

/-- For every edge e use lo(e)-p(e)-q(e)-hi(e). Both new vertex
    enumerations use the original edge labels in separate parts. -/
def subdivide : Trip V E E where
  left := G.vertices
  middle := G.edges
  right := G.edges
  ab v e := decide (v = G.lo e)
  ac v e := decide (v = G.hi e)
  bc e f := decide (e = f)

def extend (D : V → Bool) : Choice V E E where
  a := D
  b e := !(D (G.lo e))
  c e := D (G.lo e) || !(D (G.hi e))

theorem extend_cover (D : V → Bool) : Cover G.subdivide (G.extend D) := by
  simp only [Cover,subdivide,extend,decide_eq_true_eq]
  refine ⟨?_,?_,?_⟩
  · rintro v e rfl
    cases D (G.lo e) <;> simp
  · rintro v e rfl
    cases D (G.hi e) <;> simp
  · rintro e f rfl
    cases D (G.lo e) <;> simp

omit [DecidableEq V] [DecidableEq E] in
theorem extend_count (D : V → Bool) (l : List E) :
    size l (G.extend D).b + size l (G.extend D).c =
      l.length + size l (G.missed D) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have step : flag ((G.extend D).b e) + flag ((G.extend D).c e) =
        1 + flag (G.missed D e) := by
      cases h : D (G.lo e) <;> cases t : D (G.hi e) <;> simp [extend,flag,missed,h,t]
    rw [size_cons,size_cons,size_cons,List.length_cons]
    omega

theorem extend_price (D : V → Bool) :
    price G.subdivide (G.extend D) =
      G.edges.xs.length + G.cost D + size G.edges.xs (G.missed D) := by
  have eq := G.extend_count D G.edges.xs
  unfold price
  rw [Nat.add_assoc]
  change G.cost D + (size G.edges.xs (G.extend D).b + size G.edges.xs (G.extend D).c) = _
  rw [eq]
  omega

theorem cover_price {D : V → Bool} (ok : G.Covers D) :
    price G.subdivide (G.extend D) = G.edges.xs.length + G.cost D := by
  have z : G.missed D = fun _ => false := by
    funext e
    rcases ok e with h | h <;> simp [missed,h]
  rw [G.extend_price,z]
  simp [size]

theorem cost_floor {S : Choice V E E} (ok : Cover G.subdivide S) :
    G.edges.xs.length + G.cost S.a + size G.edges.xs (G.missed S.a) ≤ price G.subdivide S := by
  have step (e : E) :
      1 + flag (G.missed S.a e) ≤ flag (S.b e) + flag (S.c e) := by
    have left := ok.1 (G.lo e) e (by simp [subdivide])
    have right := ok.2.1 (G.hi e) e (by simp [subdivide])
    have mid := ok.2.2 e e (by simp [subdivide])
    cases a : S.a (G.lo e) <;> cases b : S.a (G.hi e) <;>
      cases x : S.b e <;> cases y : S.c e <;>
      simp [flag,missed,a,b,x,y] at *
  have sum (l : List E) : l.length + size l (G.missed S.a) ≤ size l S.b + size l S.c := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons e l ih =>
      have := step e
      rw [size_cons,size_cons,size_cons,List.length_cons]
      omega
  have := sum G.edges.xs
  change _ ≤ G.cost S.a + size G.edges.xs S.b + size G.edges.xs S.c
  omega

#print axioms extend_cover
#print axioms cover_price
#print axioms cost_floor
end Graph
end Hard
