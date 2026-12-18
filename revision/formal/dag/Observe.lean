import Criterion

namespace Effect

variable {V : Type} {B C : Edges V} {T : V → Prop} {r s : V → Nat} {k : Nat}

theorem erase_early [DecidableEq V] (h : Acyclic B r) (l : List V) (a i t : V)
    (le : r a ≤ r i) : cut B l i t = cut B (l.erase a) i t := by
  induction l generalizing i t with
  | nil => rfl
  | cons j l ih =>
    by_cases e : j = a
    · subst j
      have p := back_zero (cut_acyclic h l) le
      rw [List.erase_cons_head]
      simp only [cut, p]
      grind
    · rw [List.erase_cons_tail (by simpa using e)]
      simp only [cut]
      rw [ih i t le, ih i j le]
      by_cases e' : cut B (l.erase a) i j = 0
      · simp only [e', Rat.zero_mul]
      · rw [ih j t (Nat.le_trans le (Nat.le_of_lt (cut_acyclic h _ e')))]

theorem total_zero {l : List V} {f : V → Rat} (h : ∀ a ∈ l, f a = 0) :
    total l f = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [total, h x List.mem_cons_self, Rat.zero_add]
    exact ih (fun a hx => h a (List.mem_cons_of_mem _ hx))

variable [DecidableEq V]

/-- The change at t given all simultaneous assignments u on distinct fields l. -/
def answer (B : Edges V) (l : List V) (u : V → Rat) (t : V) :=
  if t ∈ l then u t else total l (fun i => u i * cut B l i t)

def Observed (B C : Edges V) (T : V → Prop) (k : Nat) : Prop :=
  ∀ (l : List V), l.length ≤ k → l.Nodup → ∀ (u : V → Rat) (t : V),
    T t → answer B l u t = answer C l u t

def pulse (i : V) (x : V) : Rat := if i = x then 1 else 0

theorem single_response (h : Acyclic B r) (i t : V) (l : List V)
    (ni : i ∉ l) (nt : t ∉ l) (ne : i ≠ t) :
    answer B (i::l) (pulse i) t = cut B l i t := by
  have z : total l (fun j => pulse i j * cut B (i :: l) j t) = 0 := by
    apply total_zero
    intro a ha
    have ha' : i ≠ a := fun e => ni (e.symm ▸ ha)
    simp only [pulse, ite_eq_right ha', Rat.zero_mul]
  have diag := back_zero (cut_acyclic h l) (Nat.le_refl (r i))
  have drop : cut B (i::l) i t = cut B l i t := by simp only [cut, diag]; grind
  rw [answer, ite_eq_right (by simp [Ne.symm ne, nt]), total, z, Rat.add_zero, drop]
  simp [pulse, Rat.one_mul]

theorem response_criterion (h : Acyclic B r) (g : Acyclic C s) :
    Observed B C T k ↔ Same B C T k := by
  constructor
  · intro all
    apply necessary h g
    intro l i t ht hl hn hi htl hit
    have e := all (i::l) (by simp; omega) (List.nodup_cons.mpr ⟨hi,hn⟩) (pulse i) t ht
    rwa [single_response h i t l hi htl hit, single_response g i t l hi htl hit] at e
  · intro same l hl _ u t ht
    unfold answer
    split
    · rfl
    · apply total_eq
      intro i hi
      have short : 1 + (l.erase i).length ≤ k := by
        have := List.length_pos_of_mem hi
        rw [List.length_erase_of_mem hi]
        omega
      have v : Visible B T 1 t := Or.inl ht
      rw [erase_early h l i i t (Nat.le_refl _), erase_early g l i i t (Nat.le_refl _)]
      rw [cut_visible h g same _ _ _ t v (Nat.le_refl _) short]

#print axioms response_criterion

end Effect
