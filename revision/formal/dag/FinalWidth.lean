import Realize
import Width

namespace SharpWidth
open Effect
variable {n t k : Nat}

/-- All ranks may differ, all direct coefficients are rational. The observation
    list enumerates exactly Fin n. Hidden T (n-t) counts the complement of T. -/
def DirectUniversal (n t k : Nat) : Prop :=
  ∀ (A D : Edges (Fin n)) (r s : Fin n → Nat) (T : Fin n → Prop),
    Acyclic A r → Acyclic D s → Hidden T (n-t) →
    DirectAgreement (List.finRange n) A D T k →
    ∀ m, DirectAgreement (List.finRange n) A D T m

theorem direct_iff_tests : DirectUniversal n t k ↔ Universal n t k := by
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
    DirectUniversal n t k ↔ min (n-1) (n-t+1) ≤ k :=
  direct_iff_tests.trans (sharp hn ht le)

#print axioms direct_iff_tests
#print axioms exact_direct_width
end SharpWidth
