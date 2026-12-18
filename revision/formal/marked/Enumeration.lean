import Equivalence

namespace Marked
open List FieldEffect
variable {E V K : Type} [Lean.Grind.Field K]

/-- Include-or-skip enumeration. It also covers the empty subsequence,
    whose chain contribution is always zero. -/
def parts : List E → List (List E)
  | [] => [[]]
  | e::s => parts s ++ (parts s).map (e :: ·)

theorem in_parts {u s : List E} : u ∈ parts s ↔ u <+ s := by
  induction s generalizing u with
  | nil => simp [parts]
  | cons e s ih =>
    rw [parts,List.mem_append,List.mem_map]
    constructor
    · rintro (h | ⟨v,h,rfl⟩)
      · exact (ih.mp h).cons e
      · exact (ih.mp h).cons_cons e
    · intro h
      cases h with
      | cons _ sub => exact Or.inl (ih.mpr sub)
      | cons_cons _ sub => exact Or.inr ⟨_,ih.mpr sub,rfl⟩

theorem parts_nd {s : List E} (d : s.Nodup) : (parts s).Nodup := by
  induction s with
  | nil => simp [parts]
  | cons e s ih =>
    have clean (l : List (List E)) (h : l.Nodup) : (l.map (e::·)).Nodup := by
      induction l with
      | nil => simp
      | cons x l rec =>
        obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
        simpa [ne] using rec nd
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp d
    rw [parts,List.nodup_append]
    refine ⟨ih nd,clean _ (ih nd),?_⟩
    intro u hu v hv eq
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    rw [eq] at hu
    exact ne (List.mem_of_cons_sublist (in_parts.mp hu))

private theorem total_split (a b : List (List E)) (f : List E → K) :
    total (a ++ b) f = total a f + total b f := by
  induction a with
  | nil => simp only [List.nil_append,total]; grind
  | cons _ _ ih => simp only [List.cons_append,total,ih]; grind

private theorem total_head (e : E) (a : List (List E)) (f : List E → K) :
    total (a.map (e::·)) f = total a (fun u => f (e::u)) := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,total,ih]

theorem zeta_total (s : List E) (f : List E → K) : zeta f s = total (parts s) f := by
  induction s generalizing f with
  | nil => simp only [zeta,parts,total]; grind
  | cons e s ih => rw [zeta,parts,total_split,total_head,ih,ih]

namespace System
variable (D : System V E K)

theorem ordered_nd {s : List E} (o : D.Ordered s) : s.Nodup := by
  induction s with
  | nil => simp
  | cons e s ih =>
    obtain ⟨smaller,ord⟩ := List.pairwise_cons.mp o
    exact List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl _ (smaller e h),ih ord⟩

/-- Two lists respecting the same strict rank and containing the same
    event labels coincide, even when the catalogue has alternatives. -/
theorem order_unique {s u : List E} (a : D.Ordered s) (b : D.Ordered u)
    (same : ∀ i, i ∈ s ↔ i ∈ u) : s = u := by
  induction s generalizing u with
  | nil =>
    cases u with
    | nil => rfl
    | cons f u => exact False.elim (List.not_mem_nil ((same f).mpr List.mem_cons_self))
  | cons e s ih =>
    cases u with
    | nil => exact False.elim (List.not_mem_nil ((same e).mp List.mem_cons_self))
    | cons f u =>
      obtain ⟨lt,os⟩ := List.pairwise_cons.mp a
      obtain ⟨gt,ou⟩ := List.pairwise_cons.mp b
      have eq : e = f := by
        apply Classical.byContradiction
        intro ne
        have mem := (List.mem_cons.mp ((same e).mp List.mem_cons_self)).resolve_left ne
        have mem' := (List.mem_cons.mp ((same f).mpr List.mem_cons_self)).resolve_left (Ne.symm ne)
        exact Nat.lt_asymm (lt f mem') (gt e mem)
      subst f
      apply congrArg (List.cons e)
      apply ih os ou
      intro x
      by_cases h : x = e
      · subst x
        exact iff_of_false (fun m => Nat.lt_irrefl _ (lt _ m)) (fun m => Nat.lt_irrefl _ (gt _ m))
      · simpa [h] using same x

theorem once_each {s : List E} (o : D.Ordered s) :
    (parts s).Nodup ∧
    ∀ u ∈ parts s, ∀ v ∈ parts s, (∀ e, e ∈ u ↔ e ∈ v) → u = v := by
  refine ⟨parts_nd (D.ordered_nd o),?_⟩
  intro u hu v hv
  exact D.order_unique (List.Pairwise.sublist (in_parts.mp hu) o)
                      (List.Pairwise.sublist (in_parts.mp hv) o)

variable [DecidableEq V]

theorem explicit_sum {s : List E} (o : D.Ordered s) (p : E → Bool)
    {x z : V → K} (hx : D.Affine s x) (hz : D.Affine (shared p s) z) (t : V) :
    x t - z t = total (parts s) (marked p (chain D.r D.W (D.terminal t))) :=
  (D.actual_difference o p hx hz t).trans (zeta_total _ _)

#print axioms once_each
#print axioms explicit_sum
end System
end Marked
