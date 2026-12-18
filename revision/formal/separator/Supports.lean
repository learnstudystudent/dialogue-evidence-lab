import RecoverAffine
open Lean.Grind FieldEffect
namespace AffineAudit
variable {K V : Type} [Field K]
variable {B C : Edges V K} {r s : V → Nat} {b c u v : V → K} {T X : V → Prop}

/-- List of the vertices of a common path, omitting its terminal. -/
inductive Tail (B C : Edges V K) (T : V → Prop) : V → List V → Prop
  | target {t} : T t → Tail B C T t []
  | step {i j l} : B i j ≠ 0 → B i j = C i j → Tail B C T j l →
      Tail B C T i (i::l)

/-- Either the initial value at the head differs, or an incoming coefficient
differs. The latter prepends one more edited vertex. -/
inductive Cert (B C : Edges V K) (b c : V → K) (T : V → Prop) : List V → Prop
  | initial {j l} : b j ≠ c j → Tail B C T j l → Cert B C b c T l
  | edge {i j l} : B i j ≠ C i j → Tail B C T j l → Cert B C b c T (i::l)

theorem Tail.joint {j l} (p : Tail B C T j l) (w : Within X l) :
    Joint B C T X j := by
  induction p with
  | target ht => exact .target ht
  | step nz eq _ ih => exact .step (w _ List.mem_cons_self) nz eq (ih w.tail)

theorem Joint.path {j} (p : Joint B C T X j) :
    ∃ l, Tail B C T j l ∧ Within X l := by
  induction p with
  | target ht => exact ⟨[],.target ht,by simp [Within]⟩
  | step xi nz eq _ ih =>
    obtain ⟨l,tail,w⟩ := ih
    exact ⟨_ ,.step nz eq tail,w.cons xi⟩

theorem Tail.later (h : Acyclic B r) (g : Acyclic C s) {j l} (p : Tail B C T j l) :
    ∀ i ∈ l, r j ≤ r i ∧ s j ≤ s i := by
  induction p with
  | target ht => simp
  | step nz eq _ ih =>
    intro i m
    rcases List.mem_cons.mp m with e | e
    · subst i
      exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · exact ⟨Nat.le_trans (Nat.le_of_lt (h nz)) (ih i e).1,
        Nat.le_trans (Nat.le_of_lt (g (eq ▸ nz))) (ih i e).2⟩

theorem Tail.unique (h : Acyclic B r) (g : Acyclic C s) {j l} (p : Tail B C T j l) :
    l.Nodup := by
  induction p with
  | target ht => simp
  | @step i j l nz _ q ih =>
    exact List.nodup_cons.mpr ⟨fun m => (Nat.not_lt_of_le (q.later h g i m).1) (h nz), ih⟩

theorem Cert.unique (h : Acyclic B r) (g : Acyclic C s) {l} (d : Cert B C b c T l) :
    l.Nodup := by
  cases d with
  | initial _ q => exact q.unique h g
  | @edge i j l ne q =>
    refine List.nodup_cons.mpr ⟨?_,q.unique h g⟩
    intro m
    have late := q.later h g i m
    exact ne ((back_zero h late.1).trans (back_zero g late.2).symm)

theorem no_cert :
    Matches B C b c T X ↔ ¬ ∃ l, Within X l ∧ Cert B C b c T l := by
  constructor
  · rintro ok ⟨l,w,d⟩
    cases d with
    | initial ne p => exact ne (ok _ (p.joint w)).1
    | edge ne p => exact ne ((ok _ (p.joint w.tail)).2 _ (w _ List.mem_cons_self))
  · intro none j jx
    obtain ⟨l,p,w⟩ := jx.path
    exact ⟨Classical.byContradiction fun ne => none ⟨l,w,.initial ne p⟩,
      fun _ xi => Classical.byContradiction fun ne => none ⟨_,w.cons xi,.edge ne p⟩⟩

/-- Any subset of the allowed fields. Even duplicates have no effect here. -/
def Inside (P : List V → Prop) (X : V → Prop) : Prop := ∃ l, Within X l ∧ P l

/-- Admission may encode a price threshold, field exclusions, or an arbitrary
combination of monotone restrictions. -/
def Down (F : List V → Prop) : Prop := ∀ {a b}, a ⊆ b → F b → F a

def Admits (F P : List V → Prop) := ∃ l, F l ∧ P l

def Minimal (P : List V → Prop) (l : List V) : Prop :=
  P l ∧ ∀ d, P d → d ⊆ l → l ⊆ d

theorem lift_inside {P Q : List V → Prop}
    (pq : ∀ X, Inside P X → Inside Q X)
    {F : List V → Prop} (hf : Down F) (hp : Admits F P) : Admits F Q := by
  obtain ⟨l,fl,pl⟩ := hp
  obtain ⟨a,w,qa⟩ := pq (fun i => i ∈ l) ⟨l,fun _ h => h,pl⟩
  exact ⟨a,hf (fun {_} h => w _ h) fl,qa⟩

theorem minimal_transfer {P Q : List V → Prop} {l : List V}
    (pq : ∀ X, Inside P X ↔ Inside Q X) (hp : Minimal P l) :
    ∃ d, Minimal Q d ∧ d ⊆ l ∧ l ⊆ d := by
  obtain ⟨d,w,qd⟩ := (pq (fun i => i ∈ l)).mp ⟨l,fun _ h => h,hp.1⟩
  have dl : d ⊆ l := fun {_} h => w _ h
  have aux : ∀ a, Q a → a ⊆ l → l ⊆ a := by
    intro a qa al
    obtain ⟨e,we,pe⟩ := (pq (fun i => i ∈ a)).mpr ⟨a,fun _ h => h,qa⟩
    have ea : e ⊆ a := fun {_} h => we _ h
    exact List.Subset.trans (hp.2 e pe (List.Subset.trans ea al)) ea
  exact ⟨d,⟨qd,fun a qa ad => List.Subset.trans dl
    (aux a qa (List.Subset.trans ad dl))⟩, dl, aux d qd dl⟩

variable [DecidableEq V]

private theorem dual_iff {P Q : Prop} (p : ¬P ↔ ¬Q) : P ↔ Q :=
  ⟨fun hp => Classical.byContradiction fun nq => (p.mpr nq) hp,
   fun hq => Classical.byContradiction fun np => (p.mp np) hq⟩

def Signal (B C : Edges V K) (b c : V → K) (T : V → Prop) (l : List V) : Prop :=
  l.Nodup ∧ ∃ w t, T t ∧ value B b l w t ≠ value C c l w t

def Binary (B C : Edges V K) (b c u v : V → K) (T : V → Prop) (l : List V) : Prop :=
  l.Nodup ∧ ∃ t, T t ∧ (value B b l u t ≠ value C c l u t ∨
      ∃ i ∈ l, value B b l (bump u v i) t ≠ value C c l (bump u v i) t)

theorem signal_iff (h : Acyclic B r) (g : Acyclic C s) :
    Inside (Signal B C b c T) X ↔ Inside (Cert B C b c T) X := by
  have neg : ¬ Inside (Signal B C b c T) X ↔ Agree B C b c T X := by
    constructor
    · exact fun none l nd w a t ht => Classical.byContradiction fun bad =>
        none ⟨l,w,nd,a,t,ht,bad⟩
    · rintro ok ⟨l,w,nd,a,t,ht,bad⟩
      exact bad (ok l nd w a t ht)
  exact dual_iff (neg.trans ((affine_criterion h g).trans no_cert))

theorem binary_iff (h : Acyclic B r) (g : Acyclic C s) (ne : ∀ i, u i ≠ v i) :
    Inside (Binary B C b c u v T) X ↔ Inside (Cert B C b c T) X := by
  have neg : ¬ Inside (Binary B C b c u v T) X ↔ Checks B C b c u v T X := by
    constructor
    · intro none l nd w t ht
      exact ⟨Classical.byContradiction fun bad => none ⟨l,w,nd,t,ht,.inl bad⟩,
        fun i m => Classical.byContradiction fun bad => none ⟨l,w,nd,t,ht,.inr ⟨i,m,bad⟩⟩⟩
    · rintro ok ⟨l,w,nd,t,ht,bad⟩
      have p := ok l nd w t ht
      rcases bad with a | ⟨i,m,e⟩
      · exact a p.1
      · exact e (p.2 i m)
  exact dual_iff (neg.trans ((binary_criterion h g (fun i _ => ne i)).trans no_cert))

theorem policy_criterion (h : Acyclic B r) (g : Acyclic C s) {F : List V → Prop}
    (hf : Down F) :
    Admits F (Signal B C b c T) ↔ Admits F (Cert B C b c T) :=
  ⟨lift_inside (fun _ => (signal_iff h g).mp) hf,
   lift_inside (fun _ => (signal_iff h g).mpr) hf⟩

theorem binary_policy (h : Acyclic B r) (g : Acyclic C s) (ne : ∀ i, u i ≠ v i)
    {F : List V → Prop} (hf : Down F) :
    Admits F (Binary B C b c u v T) ↔ Admits F (Cert B C b c T) :=
  ⟨lift_inside (fun _ => (binary_iff h g ne).mp) hf,
   lift_inside (fun _ => (binary_iff h g ne).mpr) hf⟩

theorem minimum_price (h : Acyclic B r) (g : Acyclic C s) (price : List V → Nat)
    (mono : ∀ a d, a ⊆ d → price a ≤ price d) (budget : Nat) :
    (∃ l, price l ≤ budget ∧ Signal B C b c T l) ↔
    (∃ l, price l ≤ budget ∧ Cert B C b c T l) :=
  policy_criterion (F := fun l => price l ≤ budget) h g
    (fun {a d} sub le => Nat.le_trans (mono a d sub) le)

/-- The two classes have the same inclusion-minimal supports, up to set equality.
A larger support need not itself separate. -/
theorem same_antichain (h : Acyclic B r) (g : Acyclic C s) (ne : ∀ i, u i ≠ v i) :
    (∀ l, Minimal (Signal B C b c T) l →
        ∃ d, Minimal (Cert B C b c T) d ∧ d ⊆ l ∧ l ⊆ d) ∧
    (∀ d, Minimal (Cert B C b c T) d →
        ∃ l, Minimal (Binary B C b c u v T) l ∧ l ⊆ d ∧ d ⊆ l) ∧
    (∀ l, Minimal (Binary B C b c u v T) l →
        ∃ d, Minimal (Signal B C b c T) d ∧ d ⊆ l ∧ l ⊆ d) :=
  ⟨fun _ => minimal_transfer (fun _ => signal_iff h g),
   fun _ => minimal_transfer (fun _ => (binary_iff h g ne).symm),
   fun _ => minimal_transfer (fun _ => (binary_iff h g ne).trans (signal_iff h g).symm)⟩

#print axioms Cert.unique
#print axioms policy_criterion
#print axioms binary_policy
#print axioms minimum_price
#print axioms same_antichain
end AffineAudit
