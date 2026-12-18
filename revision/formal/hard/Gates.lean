import Triples

namespace Hard

/-- An action is either omitted or applied. Its constant is a bit, and
    q is the sum of already computed upstream outputs. -/
abbrev Gate := Bool → Bool → Int → Int
def bit (b : Bool) : Int := if b then 1 else 0
def soft : Gate := fun use r q => if use then bit r + q else 0

/-- Only the middle field x can be set. q is a sum-only auxiliary, x
    normally equals -q, and the downstream field d always equals x+q. -/
def hard : Gate := fun use r q =>
  let x := if use then bit r else -q
  x + q

theorem hard_eq_soft : hard = soft := by
  funext use r q
  cases use <;> simp [hard,soft] <;> omega

structure Menu where
  series : List Bool
  v : Bool

def flag (x : Bool) : Nat := if x then 1 else 0

def Legal (k : Nat) (P : Menu) :=
  P.series.length = k ∧ P.series.count true + flag P.v ≤ k

/-- Store the last site first. The earliest has r=1 and no predecessors.
    Every later action, when taken, copies the preceding value. -/
def runU (gate : Gate) : List Bool → Int
  | [] => 0
  | on::xs => gate on xs.isEmpty (runU gate xs)

theorem chain_nn (s : List Bool) : 0 ≤ runU soft s := by
  induction s with
  | nil => exact Int.le_refl _
  | cons a s ih =>
    simp only [runU,soft,bit]
    split
    · split <;> omega
    · omega

theorem chain_full {s : List Bool} (nz : runU soft s ≠ 0) :
    s.count true = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases a with
    | false => exact False.elim (nz rfl)
    | true =>
      cases s with
      | nil => rfl
      | cons f s =>
        have ne : runU soft (f::s) ≠ 0 := by
          intro z
          apply nz
          rw [runU,z]
          rfl
        rw [List.count_cons_self,ih ne]
        rfl

theorem budget_exclusion {k : Nat} {P : Menu} (legal : Legal k P)
    (on : P.v = true) : runU soft P.series = 0 := by
  apply Classical.byContradiction
  intro nz
  have eq := chain_full nz
  obtain ⟨len,le⟩ := legal
  rw [eq,len,on] at le
  simp [flag] at le
  omega

def onlyV (k : Nat) : Menu := ⟨List.replicate k false,true⟩
def onlyU (k : Nat) : Menu := ⟨List.replicate k true,false⟩
def blank (k : Nat) : Menu := ⟨List.replicate k false,false⟩

theorem onlyV_ok {k : Nat} (pos : 0 < k) : Legal k (onlyV k) := by
  simp [Legal,onlyV,flag,List.count_replicate]
  omega

theorem onlyU_ok (k : Nat) : Legal k (onlyU k) := by
  simp [Legal,onlyU,flag]

theorem blank_ok (k : Nat) : Legal k (blank k) := by
  simp [Legal,blank,flag,List.count_replicate]

theorem all_true {k : Nat} (pos : 0 < k) : runU soft (onlyU k).series = 1 := by
  induction k with
  | zero => omega
  | succ n ih =>
    change runU soft (List.replicate (n+1) true) = 1
    rw [List.replicate_succ,runU]
    cases n with
    | zero => rfl
    | succ n =>
      have prev := ih (Nat.succ_pos _)
      simp only [onlyU] at prev
      rw [prev,List.replicate_succ]
      rfl

variable {A B C : Type}

def xA (gate : Gate) (S : Choice A B C) (a : A) := gate (S.a a) true 0
def xB (gate : Gate) (G : Trip A B C) (S : Choice A B C) (P : Menu) (b : B) :=
  gate (S.b b) false
    (runU gate P.series + incoming G.left (fun a => G.ab a b) (xA gate S))
def xC (gate : Gate) (G : Trip A B C) (S : Choice A B C) (P : Menu) (c : C) :=
  gate (S.c c) false
    (incoming G.left (fun a => G.ac a c) (xA gate S) +
     incoming G.middle (fun b => G.bc b c) (xB gate G S P))
def output (gate : Gate) (G : Trip A B C) (S : Choice A B C) (P : Menu) :=
  gate P.v false (tally G.middle.xs (xB gate G S P)) + tally G.right.xs (xC gate G S P)

def Safe (gate : Gate) (G : Trip A B C) (k : Nat) (D : Choice A B C) :=
  ∀ P S, Legal k P → Available D S →
    output gate G S P = output gate G (noneChosen A B C) P

theorem all_outputs (G : Trip A B C) (S : Choice A B C) (P : Menu) :
    output hard G S P = output soft G S P := by rw [hard_eq_soft]

theorem unchanged (G : Trip A B C) (P : Menu) :
    output soft G (noneChosen A B C) P = 0 := by
  have b : tally G.middle.xs (xB soft G (noneChosen A B C) P) = 0 :=
    tally_zero (fun _ _ => rfl)
  have c : tally G.right.xs (xC soft G (noneChosen A B C) P) = 0 :=
    tally_zero (fun _ _ => rfl)
  rw [output,b,c]
  simp [soft,bit]

#print axioms all_outputs
#print axioms budget_exclusion
#print axioms all_true
end Hard
