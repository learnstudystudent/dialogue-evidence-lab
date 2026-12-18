import Focused
open Lean.Grind FieldEffect
namespace AffineAudit

variable {K V : Type} [Field K] [DecidableEq V] {A D B : Edges V K}
         {r s : V → Nat} {b c u v : V → K} {T X : V → Prop} {vs l : List V}

/-- Absolute assignment, written solely with the direct local equations. -/
def Fits (vs : List V) (A : Edges V K) (b : V → K) (l : List V) (u y : V → K) :=
  ∀ j, y j = if j ∈ l then u j else
    b j + total vs (fun i => (y i - b i) * A i j)

theorem shifts {y : V → K} :
    Fits vs A b l u y ↔
      Solves vs A l (fun i => u i - b i) (fun i => y i - b i) := by
  unfold Fits Solves
  constructor
  · intro hyp j
    have e:=hyp j
    split <;> split at e <;> grind
  · intro hyp j
    have e:=hyp j
    split <;> split at e <;> grind

theorem fits_value (h : Acyclic B r) (e : Expands vs A B) (nd : l.Nodup) :
    Fits vs A b l u (value B b l u) := by
  rw [shifts]
  have x : (fun i => value B b l u i - b i) = answer B l (fun i => u i - b i) := by
    funext i
    unfold value
    grind
  rw [x]
  exact answer_solves h e l _ nd

theorem fits_unique (h : Acyclic A r) {y z : V → K}
    (hy : Fits vs A b l u y) (hz : Fits vs A b l u z) : y=z := by
  have e:=unique_solution h (shifts.mp hy) (shifts.mp hz)
  funext i
  have f:=congrFun e i
  grind

def Witness (vs : List V) (A D : Edges V K) (b c : V → K) (T : V → Prop) (l : List V) :=
  l.Nodup ∧ ∃ u y z t, T t ∧ Fits vs A b l u y ∧ Fits vs D c l u z ∧ y t ≠ z t

theorem direct_signal (h : Acyclic A r) (g : Acyclic D s) :
    Witness vs A D b c T l ↔
    Signal (induced A r h vs) (induced D s g vs) b c T l := by
  have hx:=induced_acyclic h vs
  have gx:=induced_acyclic g vs
  have he:=induced_eq h vs
  have ge:=induced_eq g vs
  constructor
  · rintro ⟨nd,w,y,z,t,ht,fy,fz,nz⟩
    rw [fits_unique h fy (fits_value hx he nd),fits_unique g fz (fits_value gx ge nd)] at nz
    exact ⟨nd,w,t,ht,nz⟩
  · rintro ⟨nd,w,t,ht,nz⟩
    exact ⟨nd,w,_,_,t,ht,fits_value hx he nd,fits_value gx ge nd,nz⟩

theorem direct_policy (vs : List V) (h : Acyclic A r) (g : Acyclic D s)
    {F : List V → Prop} (hf : Down F) :
    Admits F (Witness vs A D b c T) ↔
      Admits F (Cert (induced A r h vs) (induced D s g vs) b c T) := by
  have rwit : Witness vs A D b c T =
      Signal (induced A r h vs) (induced D s g vs) b c T :=
    funext fun _ => propext (direct_signal h g)
  rw [rwit]
  exact policy_criterion (induced_acyclic h vs) (induced_acyclic g vs) hf

theorem direct_two_level (vs : List V) (h : Acyclic A r) (g : Acyclic D s)
    {F : List V → Prop} (hf : Down F) (ne : ∀ i, u i ≠ v i) :
    Admits F (Witness vs A D b c T) ↔
      Admits F (Binary (induced A r h vs) (induced D s g vs) b c u v T) :=
  (direct_policy vs h g hf).trans
    (binary_policy (induced_acyclic h vs) (induced_acyclic g vs) ne hf).symm

#print axioms fits_unique
#print axioms direct_policy
#print axioms direct_two_level
end AffineAudit
