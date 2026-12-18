import Supports
open Lean.Grind FieldEffect
namespace AffineAudit
variable {K V : Type} [Field K]
variable {B C : Edges V K} {r s : V → Nat} {b c u v : V → K} {T X : V → Prop}

theorem Joint.probe (h : Acyclic B r) (g : Acyclic C s) {j}
    (p : Joint B C T X j) (b : V → K) : BackProbe B b b T X r s j := by
  induction p with
  | target ht => exact .inl ht
  | step xi nz e _ ih => exact ih.grow h xi nz (g (e ▸ nz)) rfl

/-- For a fixed incoming column entry, it suffices to know slopes with
source i plus the lower-dimensional tests omitting i. -/
theorem focused_column (h : Acyclic B r) (g : Acyclic C s) (i j : V)
    (xi : X i) (hj : Joint B C T X j)
    (sl : ∀ (l : List V) (a t : V), T t → X a → Within X l → l.Nodup →
      a ∉ l → t ∉ l → a ≠ t → i ∉ l → cut B l a t = cut C l a t) :
    B i j = C i j := by
  by_cases ij : i=j
  · subst i
    exact (back_zero h (Nat.le_refl (r j))).trans (back_zero g (Nat.le_refl (s j))).symm
  rcases hj.probe h g (fun _ => (0:K)) with ht | ⟨xj,t,l,ht,nd,nt,wl,_,ha,hcut⟩
  · exact sl [] i j ht xi (by simp [Within]) (by simp) (by simp) (by simp) ij (by simp)
  by_cases hi : i ∈ t::l
  · exact (back_zero h (Nat.le_of_lt (ha i hi).1)).trans
      (back_zero g (Nat.le_of_lt (ha i hi).2)).symm
  have nj : j ∉ t::l := fun m => Nat.lt_irrefl _ (ha _ m).1
  simp only [List.mem_cons,_root_.not_or] at nj hi
  have a := sl l i t ht xi wl nd hi.2 nt hi.1 hi.2
  have d := sl l j t ht xj wl nd nj.2 nt nj.1 hi.2
  have ni : i ∉ j::l := by simp [ij,hi.2]
  have e := sl (j::l) i t ht xi (wl.cons xj) (List.nodup_cons.mpr ⟨nj.2,nd⟩)
      ni (by simp [Ne.symm nj.1,nt]) hi.1 ni
  have x := cut_late h i j l (fun a m => Nat.le_of_lt (ha a (List.mem_cons_of_mem _ m)).1)
  have y := cut_late g i j l (fun a m => Nat.le_of_lt (ha a (List.mem_cons_of_mem _ m)).2)
  simp only [cut,x,y,← a,← d] at e
  grind

variable [DecidableEq V]

def Exposes (B C : Edges V K) (b c u v : V → K) (T : V → Prop) (i : V) (l : List V) : Prop :=
  l.Nodup ∧ i ∈ l ∧ ∃ t, T t ∧
    (value B b l u t ≠ value C c l u t ∨
     value B b l (bump u v i) t ≠ value C c l (bump u v i) t)

/-- If no smaller support can discriminate, only one designated coordinate
needs to be varied. The output test may order its entries differently. -/
theorem edge_two_levels (h : Acyclic B r) (g : Acyclic C s) (ne : ∀ i, u i ≠ v i)
    {i j : V} {l : List V} (e : B i j ≠ C i j) (path : Tail B C T j l)
    (small : Minimal (Cert B C b c T) (i::l)) :
    ∃ d, d ⊆ (i::l) ∧ (i::l) ⊆ d ∧ Exposes B C b c u v T i d := by
  let X := fun x => x ∈ i::l
  have xi : X i := List.mem_cons_self
  have hj : Joint B C T X j := path.joint (fun _ m => List.mem_cons_of_mem _ m)
  have sub : ∀ d, Signal B C b c T d → Within X d → i::l ⊆ d := by
    intro d sig w
    obtain ⟨k,z,ck⟩ := (signal_iff (X:=fun x => x ∈ d) h g).mp
      ⟨d,fun _ m => m,sig⟩
    exact List.Subset.trans (small.2 k ck (fun {_} m => w _ (z _ m))) (fun {_} m => z _ m)
  apply Classical.byContradiction
  intro no
  apply e
  apply focused_column h g i j xi hj
  intro tail a t ht xa wt nd na nt at' ni
  have nd' := List.nodup_cons.mpr ⟨na,nd⟩
  have wa := wt.cons xa
  have quiet : ∀ w, w=u ∨ w=bump u v a →
      value B b (a::tail) w t = value C c (a::tail) w t := by
    intro w ew
    apply Classical.byContradiction
    intro diff
    have sig : Signal B C b c T (a::tail) := ⟨nd',w,t,ht,diff⟩
    have full := sub (a::tail) sig wa
    have m := full List.mem_cons_self
    have ia := (List.mem_cons.mp m).resolve_right ni
    apply no
    refine ⟨a::tail,fun {_} h' => wa _ h',full,nd',m,t,ht,?_⟩
    subst a
    rcases ew with eq | eq
    · exact .inl (eq ▸ diff)
    · exact .inr (eq ▸ diff)
  have eq := difference h b u v a t tail na nt at'
  rw [quiet u (.inl rfl),quiet (bump u v a) (.inr rfl),difference g c u v a t tail na nt at'] at eq
  have n := ne a
  grind

omit [DecidableEq V] in
private theorem total_minus (l : List V) (f g : V → K) :
    total l f - total l g = total l (fun i => f i - g i) := by
  induction l with
  | nil => simp only [total]; grind
  | cons a l ih => simp only [total]; grind

theorem offset_change (hm : Matches B C b b T X)
    (l : List V) (wl : Within X l) (u w c : V → K) (t : V) (ht : T t) :
    value B b l w t - value B b l u t = value C c l w t - value C c l u t := by
  have cancel (x y z : K) : (x+y)-(x+z)=y-z := by grind
  simp only [value,cancel,answer]
  split
  · grind
  · rw [total_minus,total_minus]
    apply total_eq
    intro i hi
    have eq := (cut_matches hm l wl i t (wl i hi) (.target ht)).1
    grind

/-- With no edge discrepancy on the support, one arbitrary anchor suffices
for any minimal baseline discrepancy. -/
theorem baseline_one_level (h : Acyclic B r) (g : Acyclic C s)
    {j : V} {l : List V} (e : b j ≠ c j) (path : Tail B C T j l)
    (small : Minimal (Cert B C b c T) l)
    (columns : Matches B C b b T (fun x => x ∈ l)) (u : V → K) :
    ∃ d, d ⊆ l ∧ l ⊆ d ∧ d.Nodup ∧ ∃ t, T t ∧ value B b d u t ≠ value C c d u t := by
  apply Classical.byContradiction
  intro no
  apply e
  have agr : Agree B C b c T (fun x => x ∈ l) := by
    intro d nd w v t ht
    have diff := offset_change columns d w u v c t ht
    have anchor : value B b d u t = value C c d u t := by
      apply Classical.byContradiction
      intro bad
      have sig : Signal B C b c T d := ⟨nd,u,t,ht,bad⟩
      obtain ⟨k,z,ck⟩ := (signal_iff (X:=fun x => x ∈ d) h g).mp
        ⟨d,fun _ m => m,sig⟩
      have full := List.Subset.trans (small.2 k ck (fun {_} m => w _ (z _ m)))
        (show k ⊆ d from fun {_} m => z _ m)
      exact no ⟨d,fun {_} m => w _ m,full,nd,t,ht,bad⟩
    grind
  exact ((affine_criterion h g).mp agr j (path.joint (fun _ m => m))).1

#print axioms edge_two_levels
#print axioms baseline_one_level
end AffineAudit
