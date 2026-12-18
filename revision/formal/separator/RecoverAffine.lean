import Affine
open Lean.Grind FieldEffect
namespace AffineAudit
variable {K V : Type} [Field K]
variable {B C : Edges V K} {r s : V → Nat} {b c u v : V → K} {T X : V → Prop}

/-- To read a column we retain a nonzero path experiment. All auxiliary
vertices are strictly later in both systems and have certified baselines. -/
def BackProbe (B : Edges V K) (b c : V → K) (T X : V → Prop) (r s : V → Nat) (j : V) : Prop :=
  T j ∨ X j ∧ ∃ (t : V) (l : List V), T t ∧ l.Nodup ∧ t ∉ l ∧
     Within X l ∧ (∀ a ∈ l, b a = c a) ∧
     (∀ a ∈ t :: l, r j < r a ∧ s j < s a) ∧ cut B l j t ≠ 0

private theorem early {j : V} {xs : List V}
    (h : ∀ a ∈ xs, r j < r a ∧ s j < s a) : j ∉ xs :=
  fun e => Nat.lt_irrefl _ (h _ e).1

theorem BackProbe.grow {i j : V} (p : BackProbe B b c T X r s j)
    (h : Acyclic B r) (xi : X i) (nz : B i j ≠ 0) (fs : s i < s j)
    (base : b j = c j) : BackProbe B b c T X r s i := by
  have fr := h nz
  refine .inr ⟨xi,?_⟩
  rcases p with ht | ⟨xj,t,l,ht,nd,nt,wl,eqs,ha,hcut⟩
  · refine ⟨j,[],ht,by simp,by simp,by simp [Within],by simp,?_,nz⟩
    simpa using And.intro fr fs
  have after : ∀ a ∈ t :: l, r i < r a ∧ s i < s a :=
    fun a m => ⟨Nat.lt_trans fr (ha a m).1, Nat.lt_trans fs (ha a m).2⟩
  by_cases skip : cut B l i t = 0
  · have nj : j ∉ t::l := early ha
    simp only [List.mem_cons, _root_.not_or] at nj
    refine ⟨t,j::l,ht,List.nodup_cons.mpr ⟨nj.2,nd⟩,
      by simp [Ne.symm nj.1,nt],wl.cons xj,?_,?_,?_⟩
    · intro a m
      rcases List.mem_cons.mp m with h' | h'
      · subst a
        exact base
      · exact eqs a h'
    · intro a m
      rcases List.mem_cons.mp m with m' | m'
      · exact after a (List.mem_cons.mpr (.inl m'))
      rcases List.mem_cons.mp m' with hj | hl
      · subst a
        exact ⟨fr,fs⟩
      · exact after a (List.mem_cons_of_mem _ hl)
    · have late := cut_late h i j l (fun a m => Nat.le_of_lt (ha a (List.mem_cons_of_mem _ m)).1)
      simp only [cut,skip,late]
      have nonzero : B i j * cut B l j t ≠ 0 := fun hz =>
        (Field.of_mul_eq_zero hz).elim nz hcut
      grind
  · exact ⟨t,l,ht,nd,nt,wl,eqs,after,skip⟩

theorem BackProbe.column {j : V} (p : BackProbe B b c T X r s j)
    (h : Acyclic B r) (g : Acyclic C s) (sl : Slopes B C T X) :
    ∀ i, X i → B i j = C i j := by
  intro i xi
  by_cases ij : i=j
  · subst i
    exact (back_zero h (Nat.le_refl (r j))).trans (back_zero g (Nat.le_refl (s j))).symm
  rcases p with ht | ⟨xj,t,l,ht,nd,nt,wl,_,ha,hcut⟩
  · exact sl [] i j ht xi (by simp [Within]) (by simp) (by simp) (by simp) ij
  by_cases hi : i ∈ t::l
  · exact (back_zero h (Nat.le_of_lt (ha i hi).1)).trans
      (back_zero g (Nat.le_of_lt (ha i hi).2)).symm
  have nj : j ∉ t::l := early ha
  simp only [List.mem_cons,_root_.not_or] at nj hi
  have a := sl l i t ht xi wl nd hi.2 nt hi.1
  have d := sl l j t ht xj wl nd nj.2 nt nj.1
  have e := sl (j::l) i t ht xi (wl.cons xj) (List.nodup_cons.mpr ⟨nj.2,nd⟩)
      (by simp [ij,hi.2]) (by simp [Ne.symm nj.1,nt]) hi.1
  have x := cut_late h i j l (fun a m => Nat.le_of_lt (ha a (List.mem_cons_of_mem _ m)).1)
  have y := cut_late g i j l (fun a m => Nat.le_of_lt (ha a (List.mem_cons_of_mem _ m)).2)
  simp only [cut,x,y,← a,← d] at e
  grind

variable [DecidableEq V]

theorem Checks.initial (hc : Checks B C b c u v T X) {t : V} (ht : T t) :
    b t = c t := by
  have e := (hc [] (by simp) (by simp [Within]) t ht).1
  simpa [value,answer,total,Semiring.add_zero] using e

theorem Slopes.assigned (sl : Slopes B C T X) (h : Acyclic B r) (g : Acyclic C s)
    (l : List V) (nd : l.Nodup) (wl : Within X l) (i t : V)
    (mem : i ∈ l) (ht : T t) (nt : t ∉ l) : cut B l i t = cut C l i t := by
  have hit : i ≠ t := fun e => nt (e ▸ mem)
  rw [erase_early h l i i t (Nat.le_refl _), erase_early g l i i t (Nat.le_refl _)]
  exact sl (l.erase i) i t ht (wl i mem)
    (fun a m => wl a (List.mem_of_mem_erase m)) (nd.erase i)
    (nd.not_mem_erase) (fun m => nt (List.mem_of_mem_erase m)) hit

theorem BackProbe.baseline {j : V} (p : BackProbe B b c T X r s j)
    (h : Acyclic B r) (g : Acyclic C s)
    (hc : Checks B C b c u v T X) (sl : Slopes B C T X) :
    b j = c j := by
  rcases p with ht | ⟨xj,t,l,ht,nd,nt,wl,eqs,ha,hcut⟩
  · exact hc.initial ht
  have nj : j ∉ t::l := early ha
  simp only [List.mem_cons,_root_.not_or] at nj
  have nt' : t ∉ j::l := by simp [Ne.symm nj.1,nt]
  have nd' := List.nodup_cons.mpr ⟨nj.2,nd⟩
  have eq := (hc (j::l) nd' (wl.cons xj) t ht).1
  have terms : total l (fun a => (u a - b a) * cut B (j::l) a t) =
      total l (fun a => (u a - c a) * cut C (j::l) a t) := by
    apply total_eq
    intro a m
    rw [eqs a m, sl.assigned h g _ nd' (wl.cons xj) a t (List.mem_cons_of_mem _ m) ht nt']
  have sc := sl l j t ht xj wl nd nj.2 nt nj.1
  have db : cut B (j::l) j t = cut B l j t := by
    simp only [cut,back_zero (cut_acyclic h l) (Nat.le_refl (r j))]
    grind
  have dc : cut C (j::l) j t = cut C l j t := by
    simp only [cut,back_zero (cut_acyclic g l) (Nat.le_refl (s j))]
    grind
  simp only [value,answer,ite_eq_right nt',total,hc.initial ht,terms,db,dc,← sc] at eq
  grind

theorem required (h : Acyclic B r) (g : Acyclic C s)
    (hc : Checks B C b c u v T X) (ne : ∀ i, X i → u i ≠ v i) :
    Matches B C b c T X := by
  have sl := hc.slopes h g ne
  have probes : ∀ j, Joint B C T X j → BackProbe B b c T X r s j := by
    intro j hj
    induction hj with
    | target ht => exact .inl ht
    | step xi nz e _ ih =>
      exact ih.grow h xi nz (g (e ▸ nz)) (ih.baseline h g hc sl)
  intro j hj
  exact ⟨(probes j hj).baseline h g hc sl,(probes j hj).column h g sl⟩

/-- It suffices to test two absolute levels, even when the two current states,
their graph orders and all untested values differ. -/
theorem binary_criterion (h : Acyclic B r) (g : Acyclic C s)
    (ne : ∀ i, X i → u i ≠ v i) :
    Checks B C b c u v T X ↔ Matches B C b c T X :=
  ⟨fun hc => required h g hc ne,fun hm => (enough hm).checks⟩

theorem affine_criterion (h : Acyclic B r) (g : Acyclic C s) :
    Agree B C b c T X ↔ Matches B C b c T X := by
  constructor
  · intro ha
    have ne : ∀ i, X i → (fun _ : V => (0 : K)) i ≠ (fun _ => (1 : K)) i := by
      intro i _
      grind
    exact required h g ha.checks ne
  · exact enough

#print axioms binary_criterion
#print axioms affine_criterion
end AffineAudit
