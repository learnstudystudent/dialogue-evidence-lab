import FieldCriterion

/- Two affine states can start from different baselines and can use different
topological orders. The absolute actions, editable fields and targets coincide.
All lemmas here use the same arbitrary-field interface as FieldCriterion. -/
open Lean.Grind FieldEffect
namespace AffineAudit

variable {K V : Type} [Field K]
variable {B C : Edges V K} {r s : V → Nat} {b c u v : V → K} {T X : V → Prop}

/-- A common path to a readout. Only nonterminal vertices must be editable. -/
inductive Joint (B C : Edges V K) (T X : V → Prop) : V → Prop
  | target {j} : T j → Joint B C T X j
  | step {i j} : X i → B i j ≠ 0 → B i j = C i j → Joint B C T X j → Joint B C T X i

def Matches (B C : Edges V K) (b c : V → K) (T X : V → Prop) : Prop :=
  ∀ j, Joint B C T X j → b j = c j ∧ ∀ i, X i → B i j = C i j

def Within (X : V → Prop) (l : List V) : Prop := ∀ i ∈ l, X i

theorem Within.cons {l : List V} (w : Within X l) {i} (hi : X i) : Within X (i::l) := by
  intro a mem
  rcases List.mem_cons.mp mem with e | e
  · exact e.symm ▸ hi
  · exact w a e

theorem Within.tail {l : List V} {a} (w : Within X (a::l)) : Within X l :=
  fun i h => w i (List.mem_cons_of_mem _ h)

/-- For a reached output, any nonzero remaining influence uses a reached
source. This proves sufficiency without imposing an order on the blockers. -/
theorem cut_matches (hm : Matches B C b c T X) (l : List V) (hl : Within X l)
    (i t : V) (xi : X i) (ht : Joint B C T X t) :
    cut B l i t = cut C l i t ∧ (cut B l i t ≠ 0 → Joint B C T X i) := by
  induction l generalizing i t with
  | nil =>
    have he := (hm t ht).2 i xi
    exact ⟨he, fun hn => .step xi hn he ht⟩
  | cons a l ih =>
    have xa := hl a List.mem_cons_self
    obtain ⟨e,hi⟩ := ih hl.tail i t xi ht
    obtain ⟨f,ha⟩ := ih hl.tail a t xa ht
    by_cases z : cut B l a t = 0
    · simp only [cut, ← f, z, Semiring.mul_zero, ← e]
      constructor
      · trivial
      · intro h
        apply hi
        grind
    · obtain ⟨p,hp⟩ := ih hl.tail i a xi (ha z)
      simp only [cut, ← f, ← p, ← e]
      constructor
      · trivial
      · intro h
        by_cases nz : cut B l i t = 0
        · apply hp
          intro bad
          rw [nz, bad, Semiring.zero_mul] at h
          grind
        · exact hi nz

variable [DecidableEq V]

/-- Output in absolute coordinates. Assignments use the same numbers in both
systems, hence their shifts can differ. -/
def value (B : Edges V K) (b : V → K) (l : List V) (u : V → K) (t : V) :=
  b t + answer B l (fun i => u i - b i) t

def Agree (B C : Edges V K) (b c : V → K) (T X : V → Prop) : Prop :=
  ∀ l : List V, l.Nodup → Within X l → ∀ u t, T t → value B b l u t = value C c l u t

theorem enough (hm : Matches B C b c T X) : Agree B C b c T X := by
  intro l _ wl w t ht
  have jt : Joint B C T X t := .target ht
  have base := (hm t jt).1
  unfold value answer
  split
  · grind
  · rw [base]
    apply congrArg (fun k : K => c t + k)
    apply total_eq
    intro i hi
    obtain ⟨e,f⟩ := cut_matches hm l wl i t (wl i hi) jt
    by_cases z : cut B l i t = 0
    · rw [← e, z, Semiring.mul_zero, Semiring.mul_zero]
    · simp only [(hm i (f z)).1, e]

def bump (u v : V → K) (i x : V) : K := if i = x then v x else u x

/-- Only a fixed assignment and at most one changed coordinate per test. -/
def Checks (B C : Edges V K) (b c u v : V → K) (T X : V → Prop) : Prop :=
  ∀ l : List V, l.Nodup → Within X l → ∀ t, T t →
    value B b l u t = value C c l u t ∧
      ∀ i ∈ l, value B b l (bump u v i) t = value C c l (bump u v i) t

theorem Agree.checks (all : Agree B C b c T X) : Checks B C b c u v T X :=
  fun l n w t h => ⟨all l n w u t h, fun i _ => all l n w (bump u v i) t h⟩

def Slopes (B C : Edges V K) (T X : V → Prop) : Prop :=
  ∀ (l : List V) (i t : V), T t → X i → Within X l → l.Nodup →
    i ∉ l → t ∉ l → i ≠ t → cut B l i t = cut C l i t

theorem difference (h : Acyclic B r) (b u v : V → K) (i t : V) (l : List V)
    (ni : i ∉ l) (nt : t ∉ l) (ne : i ≠ t) :
    value B b (i::l) (bump u v i) t - value B b (i::l) u t =
      (v i - u i) * cut B l i t := by
  have tail : total l (fun j => (bump u v i j - b j) * cut B (i::l) j t) =
      total l (fun j => (u j - b j) * cut B (i::l) j t) := by
    apply total_eq
    intro j hj
    have hn : i ≠ j := fun e => ni (e.symm ▸ hj)
    simp only [bump, ite_eq_right hn]
  have diag := back_zero (cut_acyclic h l) (Nat.le_refl (r i))
  have drop : cut B (i::l) i t = cut B l i t := by simp only [cut, diag]; grind
  have nm : t ∉ i::l := by simp [Ne.symm ne,nt]
  simp only [value,answer,ite_eq_right nm,total,tail,drop]
  simp only [bump, ite_true]
  grind

theorem Checks.slopes (hc : Checks B C b c u v T X)
    (h : Acyclic B r) (g : Acyclic C s) (ne : ∀ i, X i → u i ≠ v i) :
    Slopes B C T X := by
  intro l i t ht xi wl nd ni nt hi
  obtain ⟨a,p⟩ := hc (i::l) (List.nodup_cons.mpr ⟨ni,nd⟩) (wl.cons xi) t ht
  have eq := difference h b u v i t l ni nt hi
  rw [a,p i List.mem_cons_self,difference g c u v i t l ni nt hi] at eq
  have nz := ne i xi
  grind

#print axioms enough
#print axioms Checks.slopes

end AffineAudit
