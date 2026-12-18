import FieldCriterion

/- Proven on exactly n labelled fields. A list enumerates the complement of T. -/
namespace FieldWidth
open FieldEffect
variable (K : Type) [Lean.Grind.Field K] {n t k m : Nat} {V : Type} {B C : Edges V K} {T : V → Prop} {r s : V → Nat}

theorem shorten (h : Acyclic B r) {j : V} (v : Visible B T m j) (l : List V)
    (covers : ∀ i, r j ≤ r i → ¬T i → i ∈ l) :
    Visible B T (l.length + 1) j := by
  classical
  induction m generalizing j l with
  | zero => exact False.elim v
  | succ d ih =>
    by_cases target : T j
    · exact Or.inl target
    rcases v with a | ⟨y, hy, vy⟩
    · exact False.elim (target a)
    have rank : r j < r y := h hy
    have mem := covers j (Nat.le_refl _) target
    have short := ih vy (l.erase j) (by
      intro i hi nti
      rw [List.mem_erase_of_ne (show i ≠ j from by intro e; subst i; omega)]
      exact covers i (by omega) nti)
    have pos : 0 < l.length := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem mem] at short
    exact Or.inr ⟨y,hy,visible_mono short (by omega)⟩

def Bound (n t : Nat) := min (n-1) (n-t+1)
def Hidden (T : Fin n → Prop) (h : Nat) : Prop :=
  ∃ l : List (Fin n), l.Nodup ∧ l.length = h ∧ ∀ i, i ∈ l ↔ ¬ T i

/-- The label universe, target set and rankings are not fixed by the example. -/
def Universal (n t k : Nat) : Prop :=
  ∀ (B C : Edges (Fin n) K) (r s : Fin n → Nat) (T : Fin n → Prop),
    Acyclic B r → Acyclic C s → Hidden T (n-t) →
    Tests B C T k → ∀ m, Tests B C T m

theorem upper (enough : Bound n t ≤ k) : Universal K n t k := by
  intro B C r s T h g hidden test m
  unfold Bound at enough
  by_cases hn : n-1 ≤ k
  · intro l i j tj _ nd ni nj ne
    have nd' : (i :: j :: l).Nodup := by simp [ne, ni, nj, nd]
    have le := nd'.length_le_of_subset (l₂ := List.finRange n)
      (fun {x} _ => List.mem_finRange x)
    rw [List.length_finRange, List.length_cons, List.length_cons] at le
    exact test l i j tj (by omega) nd ni nj ne
  · obtain ⟨l,_,len,covers⟩ := hidden
    have same := (exact_criterion h g).mp test
    have liftB (j) (v : Visible B T m j) : Visible B T k j :=
      visible_mono (shorten K h v l (fun i _ nt => (covers i).mpr nt)) (by omega)
    have liftC (j) (v : Visible C T m j) : Visible C T k j :=
      visible_mono (shorten K g v l (fun i _ nt => (covers i).mpr nt)) (by omega)
    by_cases mk : m ≤ k
    · exact test.weaken mk
    apply (exact_criterion h g).mpr
    exact ⟨fun j => ⟨fun v => visible_mono ((same.1 j).mp (liftB j v)) (by omega),
                       fun v => visible_mono ((same.1 j).mpr (liftC j v)) (by omega)⟩,
           fun j v => same.2 j (liftB j v)⟩

/-- Total-effect matrices minus I. The second chain lacks just the first edge. -/
def chain (start : Nat) : Edges (Fin n) K := fun i j =>
  if start ≤ i.val ∧ i.val+1 = j.val then 1 else 0

theorem chain_edge (a : Nat) (i j : Fin n) :
    chain K a i j ≠ 0 ↔ a ≤ i.val ∧ i.val+1 = j.val := by
  simp [chain, Ne.symm (Lean.Grind.Field.zero_ne_one (α := K))]

theorem chain_ok (a : Nat) : Acyclic (chain K (n:=n) a) Fin.val := by
  intro i j e
  have := (chain_edge K a i j).mp e
  omega

def marks (offset stop : Nat) (i : Fin n) : Prop :=
  i.val < offset ∨ stop ≤ i.val

theorem size_marks (o u : Nat) (a : o ≤ u) (b : u ≤ n) :
    Hidden (n:=n) (marks o u) (u-o) := by
  let f : Fin (u-o) → Fin n := fun i => ⟨o+i.val, by omega⟩
  refine ⟨List.ofFn f, ?_, List.length_ofFn, ?_⟩
  · unfold List.Nodup
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    rw [List.getElem_ofFn, List.getElem_ofFn]
    intro eq
    have := congrArg Fin.val eq
    simp [f] at this
    omega
  · intro i
    rw [List.mem_ofFn]
    unfold marks
    constructor
    · rintro ⟨x,rfl⟩
      simp only [f]
      omega
    · intro hi
      refine ⟨⟨i.val-o, by omega⟩, ?_⟩
      apply Fin.ext
      simp only [f]
      omega

theorem reach {o u a : Nat} {j : Fin n} (v : Visible (chain K a) (marks o u) k j)
    (after : o ≤ j.val) : u < j.val + k := by
  induction k generalizing j with
  | zero => exact False.elim v
  | succ d ih =>
    rcases v with (less|more) | ⟨y,hy,vy⟩
    · omega
    · omega
    · have := (chain_edge K a j y).mp hy
      have : u < y.val + d := ih vy (by omega)
      omega

theorem climb {o u a : Nat} (stop : u < n) (j : Fin n)
    (start : a ≤ j.val) (len : u < j.val + k) (pos : 0 < k) :
    Visible (chain K a) (marks o u) k j := by
  induction k generalizing j with
  | zero => omega
  | succ d ih =>
    by_cases endpt : u ≤ j.val
    · exact Or.inl (Or.inr endpt)
    let y : Fin n := ⟨j.val+1, by omega⟩
    have hy : y.val = j.val+1 := rfl
    exact Or.inr ⟨y, (chain_edge K a j y).mpr ⟨start,rfl⟩,
      ih y (by omega) (by omega) (by omega)⟩

theorem low {o u : Nat} (first : o ≤ 1) (small : k < u) :
    Same (chain K (n:=n) 0) (chain K 1) (marks o u) k := by
  have col : ∀ j, Visible (chain K (n:=n) 0) (marks o u) k j →
      ∀ i, chain K 0 i j = chain K 1 i j := by
    intro j v i
    have bad : j.val ≠ 1 := by
      intro e
      have := reach K v (by omega)
      omega
    unfold chain
    split <;> split <;> first | rfl | omega
  induction k with
  | zero => exact ⟨fun _ => Iff.rfl, col⟩
  | succ d ih =>
    have prev := ih (by omega) (fun j v => col j (visible_mono v (by omega)))
    refine ⟨fun j => ?_, col⟩
    rw [Visible,Visible]
    constructor
    · rintro (h | ⟨y,e,v⟩)
      · exact Or.inl h
      have eq := prev.2 y v j
      exact Or.inr ⟨y,eq ▸ e,(prev.1 y).mp v⟩
    · rintro (h | ⟨y,e,v⟩)
      · exact Or.inl h
      have h := (prev.1 y).mpr v
      have eq := prev.2 y h j
      exact Or.inr ⟨y,eq.symm ▸ e,h⟩

theorem sharp (hn : 2 ≤ n) (ht : 1 ≤ t) (le : t ≤ n) :
    Universal K n t k ↔ Bound n t ≤ k := by
  refine ⟨?_,upper K⟩
  intro univ
  apply Classical.byContradiction
  intro small
  let u := Bound n t
  let o := u-(n-t)
  have facts : 0 < u ∧ u < n ∧ o ≤ 1 ∧ o ≤ u ∧ u-o = n-t ∧ k < u := by
    unfold o u Bound
    unfold Bound at small
    omega
  have hidden : Hidden (n:=n) (marks o u) (n-t) := by
    have m := size_marks o u facts.2.2.2.1 (Nat.le_of_lt facts.2.1)
    rwa [facts.2.2.2.2.1] at m
  have ok := chain_ok K (n:=n) 0
  have ok' := chain_ok K (n:=n) 1
  have eq := (exact_criterion ok ok').mpr (low K (o:=o) (u:=u) (k:=k) facts.2.2.1 facts.2.2.2.2.2)
  have big := (exact_criterion ok ok').mp (univ _ _ _ _ _ ok ok' hidden eq u)
  let j : Fin n := ⟨1,by omega⟩
  let i : Fin n := ⟨0,by omega⟩
  have vis : Visible (chain K 0) (marks o u) u j :=
    climb K facts.2.1 j (Nat.zero_le _) (by simp [j]) facts.1
  have clash := big.2 j vis i
  simp [chain,j,i, Ne.symm (Lean.Grind.Field.zero_ne_one (α := K))] at clash

#print axioms sharp
end FieldWidth

namespace FieldWidth
open FieldEffect
variable (K : Type) [Lean.Grind.Field K] {n t k : Nat}

/-- All ranks may differ, all direct coefficients lie in K. The observation
    list enumerates exactly Fin n. Hidden T (n-t) counts the complement of T. -/
def DirectUniversal (n t k : Nat) : Prop :=
  ∀ (A D : Edges (Fin n) K) (r s : Fin n → Nat) (T : Fin n → Prop),
    Acyclic A r → Acyclic D s → Hidden T (n-t) →
    DirectAgreement (List.finRange n) A D T k →
    ∀ m, DirectAgreement (List.finRange n) A D T m

theorem direct_iff_tests : DirectUniversal K n t k ↔ Universal K n t k := by
  constructor
  · intro direct B C r s T hb hc hidden test m
    let all := List.finRange n
    have hx := cut_acyclic hb all
    have hy := cut_acyclic hc all
    have equal : ∀ q, DirectAgreement all (cut B all) (cut C all) T q ↔ Tests B C T q := by
      intro q
      rw [structural_criterion all hx hy, induced_cut hb all (List.nodup_finRange n)
             List.mem_finRange, induced_cut hc all (List.nodup_finRange n) List.mem_finRange,
          exact_criterion hb hc]
    exact (equal m).mp (direct _ _ _ _ _ hx hy hidden ((equal k).mpr test) m)
  · intro probes A D r s T h g hidden agree m
    let all := List.finRange n
    have x := induced_acyclic h all
    have y := induced_acyclic g all
    have eq : ∀ q, DirectAgreement all A D T q ↔
                Tests (induced A r h all) (induced D s g all) T q := by
      intro q
      rw [structural_criterion all h g, exact_criterion x y]
    exact (eq m).mpr (probes _ _ _ _ _ x y hidden ((eq k).mp agree) m)

/-- Exact threshold in terms of the original equations, without any
    total-effect or reachability assumptions in the statement. -/
theorem exact_direct_width (hn : 2 ≤ n) (ht : 1 ≤ t) (le : t ≤ n) :
    DirectUniversal K n t k ↔ min (n-1) (n-t+1) ≤ k :=
  (direct_iff_tests K).trans (sharp K hn ht le)

#print axioms direct_iff_tests
#print axioms exact_direct_width
end FieldWidth
