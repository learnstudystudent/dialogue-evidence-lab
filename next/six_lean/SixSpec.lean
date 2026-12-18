/-! Data and a computable verifier. All coordinates are zero based. -/
namespace SixGame

structure Instance where
  width : Nat
  count : Nat
  starts : List Nat
  ends : List Nat

/-- The six low bits choose document positions; the two budgets are cardinalities. -/
def size (x : Nat) : Nat :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) +
  ((x >>> 3) &&& 1) + ((x >>> 4) &&& 1) + ((x >>> 5) &&& 1)

def allowed (g : Instance) (x : Nat) : Bool := decide (x < 64 ∧ size x ≤ g.count)

def permitted (g : Instance) (i j : Nat) : Bool :=
  decide (i ≤ j ∧ j + 1 ≤ i + g.width)

def mass (a : List Nat) (i : Nat) : Nat := a[i]?.getD 0

/-- Bits i through j, inclusive. Reversed intervals never carry positive mass. -/
def hit (x i j : Nat) : Int :=
  let m : Nat := (2 <<< j) - (1 <<< i)
  if (x &&& m) = m then 1 else 0

def diff (y x i j : Nat) : Int := hit y i j - hit x i j
def bundle (xs : List Nat) (y i j : Nat) : Int := (xs.map fun x => diff y x i j).sum

def each6 (f : Nat → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4 && f 5
def sum6 {R : Type} [Add R] (f : Nat → R) : R := f 0 + f 1 + f 2 + f 3 + f 4 + f 5

/-- 12 signed potentials with bias 32, row prices first. -/
def price (u i : Nat) : Int := Int.ofNat ((u >>> (6*i)) &&& 63) - 32

def dualOk (g : Instance) (w : Nat → Nat → Int) (u : Nat) : Bool :=
  each6 fun i => each6 fun j => !permitted g i j ||
    decide (w i j ≤ price u i + price u (6+j))

def charge (g : Instance) (u : Nat) : Int :=
  sum6 (fun i => Int.ofNat (mass g.starts i) * price u i) +
  sum6 (fun j => Int.ofNat (mass g.ends j) * price u (6+j))

/-- Each 6-by-6 witness has 3 bits per cell, by row. -/
def entry (w i j : Nat) : Nat := (w >>> (3*(6*i+j))) &&& 7

def legal (g : Instance) (w : Nat) : Bool :=
  each6 fun i =>
    decide (sum6 (entry w i) = mass g.starts i) &&
    decide (sum6 (fun j => entry w j i) = mass g.ends i) &&
    each6 (fun j => permitted g i j || decide (entry w i j = 0))

def pay (w y x : Nat) : Int :=
  sum6 fun i => sum6 fun j => Int.ofNat (entry w i j) * diff y x i j

structure Cert where
  q : Nat
  a : List Nat
  b : List Nat
  one : Nat → Nat
  sep : Nat → Nat → Nat
  base : List (Nat × Nat)
  wall : List (Nat × Nat)
  rival : Nat
  plan : Nat → Nat

def costOf (g : Instance) (c : Cert) (y : Nat) (xs : List Nat) : Int :=
  (xs.map fun x => charge g (c.sep y x)).sum

def upper (g : Instance) (c : Cert) (y : Nat) : Bool :=
  dualOk g (bundle c.a y) (c.one y) &&
  decide (charge g (c.one y) ≤ Int.ofNat c.q - 1) &&
  c.a.all (fun x => dualOk g (diff y x) (c.sep y x)) &&
  c.b.all (fun x => dualOk g (diff y x) (c.sep y x)) &&
  decide (costOf g c y c.a ≤ Int.ofNat c.q) &&
  decide (costOf g c y c.b ≤ Int.ofNat c.q)

def total (rows : List (Nat × Nat)) (x : Nat) : Int :=
  (rows.map fun r => pay r.2 r.1 x).sum

def lower (g : Instance) (c : Cert) (x : Nat) : Bool :=
  legal g (c.plan x) &&
  decide (Int.ofNat c.q - 1 ≤ total c.base x) &&
  decide (Int.ofNat c.q ≤ total c.wall x + pay (c.plan x) c.rival x)

def header (g : Instance) (c : Cert) : Bool :=
  decide (0 < c.q) && decide (c.a.length = c.q) && decide (c.b.length = c.q+1) &&
  decide (c.base.length = c.q) && decide (c.wall.length = c.q) &&
  c.a.all (allowed g) && c.b.all (allowed g) &&
  c.base.all (fun r => allowed g r.1 && legal g r.2) &&
  c.wall.all (fun r => allowed g r.1 && legal g r.2) && allowed g c.rival

def test (g : Instance) (c : Cert) (x : Nat) : Bool :=
  !allowed g x || (upper g c x && lower g c x)

/-- Packed potentials at a given 6-bit selection. -/
def unpack (a i bits : Nat) : Nat := (a >>> (i*bits)) &&& ((1 <<< bits)-1)

def checked (g : Instance) (c : Cert) : Bool :=
  header g c && (List.range 64).all (test g c)

end SixGame
