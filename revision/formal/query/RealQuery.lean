import Triangular
import Mathlib.Basic.Real.Basic

namespace Query.RealQuery
open Ordered
variable {n d : Nat} {T : Fin n → Prop} {m : Fin n}

theorem unknown_single (ts : List (Fin n)) (nd : ts.Nodup) (ne : ts ≠ []) :
    DirectPossible ℝ (List.finRange n) (fun i => i ∈ ts) 1 d ↔
      n - (if ts.length = 1 then 1 else 0) ≤ d :=
  unknown_one ℝ ts nd ne

theorem unknown_pair (ts : List (Fin n)) (nd : ts.Nodup) (ne : ts ≠ []) :
    DirectPossible ℝ (List.finRange n) (fun i => i ∈ ts) 2 d ↔
      n - (if ts.length = 1 then 1 else 0) + (n-ts.length)*(n-2) ≤ d :=
  unknown_two ℝ ts nd ne

theorem unknown_terminal (t : Fin n) (hn : 2 ≤ n) :
    DirectPossible ℝ (List.finRange n) (fun i => i = t) 2 d ↔ (n-1)^2 ≤ d :=
  single_output ℝ t hn

theorem ordered_single [DecidablePred T] (tm : T m) (top : ∀ t, T t → t.val ≤ m.val) :
    OrderedPossible ℝ T 1 d ↔ m.val ≤ d :=
  known_one ℝ tm top

theorem ordered_pair [DecidablePred T] (tm : T m) (top : ∀ t, T t → t.val ≤ m.val) :
    OrderedPossible ℝ T 2 d ↔
      m.val + ((middle T m).map (fun i => i.val)).sum ≤ d :=
  known_two ℝ tm top

theorem ordered_terminal (t : Fin n) (endpt : t.val + 1 = n) :
    OrderedPossible ℝ (fun i => i = t) 2 d ↔ n*(n-1)/2 ≤ d :=
  known_terminal ℝ t endpt

#print axioms unknown_single
#print axioms unknown_pair
#print axioms unknown_terminal
#print axioms ordered_single
#print axioms ordered_pair
#print axioms ordered_terminal
end Query.RealQuery
