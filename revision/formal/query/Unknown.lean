import DirectTree
namespace Query

variable {V : Type} {n d : Nat}

theorem keep_nd (l : List V) (nd : l.Nodup) (f : V → Bool) : (l.filter f).Nodup := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
    rw [List.filter_cons]
    split
    · exact List.nodup_cons.mpr ⟨fun h => na (List.mem_filter.mp h).1,ih nl⟩
    · exact ih nl

def singleCount (n t : Nat) := n - if t = 1 then 1 else 0
def pairCount (n t : Nat) := singleCount n t + (n-t)*(n-2)

theorem finite_layout (ts : List (Fin n)) (nd : ts.Nodup) (ne : ts ≠ []) :
    ∃ p : Layout (fun i => i ∈ ts),
      oneCost p = singleCount n ts.length ∧ twoCost p = pairCount n ts.length := by
  let vs := List.finRange n
  let h := vs.filter (fun i => decide (i ∉ ts))
  have hn : h.Nodup := keep_nd _ (List.nodup_finRange n) _
  have hm : ∀ i, i ∈ h ↔ i ∉ ts := by simp [h,vs,List.mem_finRange]
  have hlen : h.length = n - ts.length := by
    have both : (ts ++ h).Nodup := by
      apply List.nodup_append.mpr
      exact ⟨nd,hn,fun i hi j hj eq => (hm j).mp hj (eq ▸ hi)⟩
    have le := both.length_le_of_subset (l₂ := vs) (fun {_} _ => List.mem_finRange _)
    have ge := (List.nodup_finRange n).length_le_of_subset (l₂ := ts ++ h)
      (fun {i} _ => List.mem_append.mpr (by rw [hm]; exact Classical.em _))
    simp only [vs,List.length_append,List.length_finRange] at le ge
    omega
  have select : ∃ t ∈ ts, ∃ s ∈ ts,
      (t = s ↔ ts.length = 1) ∧ (t = s → ∀ x ∈ ts, x = t) := by
    match ts with
    | [] => contradiction
    | [a] => exact ⟨a,by simp,a,by simp,by simp,by simp⟩
    | a::b::l =>
      have ab : a ≠ b := by
        intro eq
        exact (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl eq))
      exact ⟨a,by simp,b,by simp,by simp [ab],fun e => False.elim (ab e)⟩
  obtain ⟨t,ht,s,hs,eq,un⟩ := select
  let p : Layout (fun i => i ∈ ts) := ⟨vs,List.nodup_finRange _,List.mem_finRange,
      h,hn,hm,t,s,ht,hs,un⟩
  refine ⟨p, ?_, ?_⟩ <;>
    simp only [p,oneCost,twoCost,pairCount,singleCount,eq,hlen,vs,List.length_finRange]

theorem unknown_one (K : Type) [Lean.Grind.Field K] (ts : List (Fin n))
    (nd : ts.Nodup) (ne : ts ≠ []) :
    DirectPossible K (List.finRange n) (fun i => i ∈ ts) 1 d ↔
      singleCount n ts.length ≤ d := by
  obtain ⟨p,e,_⟩ := finite_layout ts nd ne
  rw [direct_bridge (List.nodup_finRange n) List.mem_finRange,optimal_one K p,e]

theorem unknown_two (K : Type) [Lean.Grind.Field K] (ts : List (Fin n))
    (nd : ts.Nodup) (ne : ts ≠ []) :
    DirectPossible K (List.finRange n) (fun i => i ∈ ts) 2 d ↔
      pairCount n ts.length ≤ d := by
  obtain ⟨p,_,e⟩ := finite_layout ts nd ne
  rw [direct_bridge (List.nodup_finRange n) List.mem_finRange,optimal_two K p,e]

theorem single_output (K : Type) [Lean.Grind.Field K] (t : Fin n) (hn : 2 ≤ n) :
    DirectPossible K (List.finRange n) (fun i => i = t) 2 d ↔
      (n-1)^2 ≤ d := by
  have count : pairCount n 1 = (n-1)^2 := by
    simp only [pairCount,singleCount,ite_true,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    have h : n-1 = (n-2)+1 := by omega
    calc
      _ = (n-1) * ((n-2)+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]
      _ = (n-1) * (n-1) := by rw [← h]
  simpa [count] using (unknown_two (d:=d) K [t] (by simp) (by simp))

#print axioms unknown_one
#print axioms unknown_two
#print axioms single_output
end Query
