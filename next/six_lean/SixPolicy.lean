import SixTransport

/-! A lottery is a finite list of (action, probability) pairs.
Repeated actions are allowed. The opponent may condition on the action
only in the separate-table relaxation. -/
namespace SixGame

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {g : Instance} {c : Cert} {r s d : R}
abbrev Policy (R : Type) := List (ℕ × R)

def mean (p : Policy R) (f : ℕ → R) : R :=
  (p.map fun a => a.2 * f a.1).sum

def Support (g : Instance) (p : Policy R) : Prop :=
  ∀ a ∈ p, allowed g a.1 = true ∧ 0 ≤ a.2

def Dist (g : Instance) (p : Policy R) : Prop :=
  Support g p ∧ mean p (fun _ => 1) = 1

def Common (g : Instance) (p : Policy R) (r : R) : Prop :=
  ∀ y, allowed g y = true → ∀ W, Valid g W → mean p (loss W y) ≤ r

def Separate (g : Instance) (p : Policy R) (s : R) : Prop :=
  ∀ y, allowed g y = true → ∀ P : ℕ → Table R, (∀ x, allowed g x = true → Valid g (P x)) →
    mean p (fun x => loss (P x) y x) ≤ s

variable {p p' : Policy R}

omit [IsStrictOrderedRing R] in
theorem separate_common (hs : Separate g p s) : Common g p s := by
  intro y hy W hw
  exact hs y hy (fun _ => W) (fun _ _ => hw)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem mean_add (p : Policy R) (f f' : ℕ → R) :
    mean p (fun x => f x + f' x) = mean p f + mean p f' := by
  induction p with
  | nil => simp [mean]
  | cons a p ih =>
    simp only [mean,List.map_cons,List.sum_cons,mul_add] at ih ⊢
    rw [ih]
    ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem mean_mul (p : Policy R) (a : R) (f : ℕ → R) :
    mean p (fun x => a * f x) = a * mean p f := by
  induction p with
  | nil => simp [mean]
  | cons b p ih =>
    simp only [mean,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem mean_mono (hp : Support g p) {f f' : ℕ → R}
    (hle : ∀ x, allowed g x = true → f x ≤ f' x) : mean p f ≤ mean p f' := by
  induction p with
  | nil => simp [mean]
  | cons a p ih =>
    have ha := hp a (by simp)
    have ht := ih (fun b hb => hp b (by simp [hb]))
    simp only [mean,List.map_cons,List.sum_cons] at ht ⊢
    exact add_le_add (mul_le_mul_of_nonneg_left (hle a.1 ha.1) ha.2) ht

omit [IsStrictOrderedRing R] in
theorem mean_const (hp : Dist g p) (a : R) : mean p (fun _ => a) = a := by
  simpa only [hp.2,mul_one] using mean_mul p a (fun _ => 1)

theorem mean_lower (hp : Dist g p) {f : ℕ → R}
    (hle : ∀ x, allowed g x = true → r ≤ f x) : r ≤ mean p f :=
  (mean_const hp r).symm.trans_le (mean_mono hp.1 (f := fun _ => r) hle)

/-- A list of legal rows gives one upper bound per row. -/
theorem rows_upper (hr : Common g p r) {rows : List (ℕ × ℕ)}
    (hc : ∀ a ∈ rows, allowed g a.1 = true ∧ legal g a.2 = true) :
    mean p (rewards rows) ≤ ↑rows.length * r := by
  induction rows with
  | nil => simp [mean,rewards]
  | cons a rows ih =>
    have ha := hc a (by simp)
    have ht := ih (fun b hb => hc b (by simp [hb]))
    have he : rewards (R := R) (a::rows) =
        fun x => loss (liftTable a.2) a.1 x + rewards rows x := by
      funext x
      simp [rewards]
    rw [he,mean_add,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm (_ * r)]
    exact add_le_add (hr a.1 ha.1 _ (lift_valid ha.2)) ht

theorem common_lower (h : checked g c = true) (hp : Dist g p) (hr : Common g p r) :
    (↑c.q : R)-1 ≤ ↑c.q * r := by
  obtain ⟨_,_,_,hbase,_,_,_,hok,_⟩ := verified_header h
  have ht := rows_upper hr hok
  rw [hbase] at ht
  exact (mean_lower hp (fun _ hx => base_row h hx)).trans ht

/-- A stronger lower certificate mixes q shared rows and one separate row. -/
theorem tradeoff (h : checked g c = true) (hp : Dist g p)
    (hr : Common g p r) (hs : Separate g p s) : (↑c.q : R) ≤ ↑c.q * r + s := by
  obtain ⟨_,_,_,_,hwall,_,_,_,hok,hy⟩ := verified_header h
  have ht := rows_upper hr hok
  rw [hwall] at ht
  have hu := hs c.rival hy (fun x => liftTable (c.plan x))
    (fun x hx => lift_valid (verified_lower h hx).1)
  have hl := mean_lower hp (r := ↑c.q) (f := fun x => rewards c.wall x +
    loss (liftTable (c.plan x)) c.rival x) (fun _ hx => wall_row h hx)
  rw [mean_add] at hl
  exact hl.trans (add_le_add ht hu)

def tickets (xs : List ℕ) (d : R) : Policy R := xs.map fun x => (x, 1/d)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem ticket_mean (xs : List ℕ) (d : R) (f : ℕ → R) :
    mean (tickets xs d) f = (xs.map f).sum / d := by
  induction xs with
  | nil => simp [mean,tickets]
  | cons x xs ih =>
    simp only [mean,tickets,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem tickets_dist {xs : List ℕ} (hd : 0 < d) (hlen : (↑xs.length : R) = d)
    (hs : ∀ x ∈ xs, allowed g x = true) : Dist g (tickets xs d) := by
  constructor
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    exact ⟨hs x hx,div_nonneg zero_le_one hd.le⟩
  · rw [ticket_mean]
    have he (ys : List ℕ) : (ys.map fun _ => (1 : R)).sum = ↑ys.length := by simp
    rw [he,hlen,div_self hd.ne']

def first (c : Cert) : Policy R := tickets c.a (↑c.q : R)

def second (c : Cert) : Policy R := tickets c.b ((↑c.q : R)+1)

theorem positive_q (h : checked g c = true) : 0 < (↑c.q : R) :=
  Nat.cast_pos.mpr (verified_header h).1

theorem endpoint_common (h : checked g c = true) :
    Dist g (first (R := R) c) ∧ Common g (first c) (((↑c.q : R)-1) / ↑c.q) ∧
    Separate g (first c) (1 : R) := by
  obtain ⟨_,ha,_,_,_,hxa,_⟩ := verified_header h
  have hd := positive_q (R := R) h
  refine ⟨tickets_dist hd (by rw [ha]) hxa,?_,?_⟩
  · intro y hy W hw
    rw [first,ticket_mean]
    exact div_le_div_of_nonneg_right (common_price h hy hw) hd.le
  · intro y hy P hp
    rw [first,ticket_mean]
    exact (div_le_one hd).mpr (separate_prices h hy hp).1

theorem endpoint_separate (h : checked g c = true) :
    Dist g (second (R := R) c) ∧ Separate g (second c) ((↑c.q : R) / (↑c.q+1)) := by
  obtain ⟨_,_,hb,_,_,_,hxb,_⟩ := verified_header h
  have hd : 0 < (↑c.q : R)+1 := add_pos (positive_q h) one_pos
  refine ⟨tickets_dist hd (by rw [hb,Nat.cast_succ]) hxb,?_⟩
  intro y hy P hp
  rw [second,ticket_mean]
  exact div_le_div_of_nonneg_right (separate_prices h hy hp).2 hd.le

def scale (p : Policy R) (t : R) : Policy R := p.map fun a => (a.1,t*a.2)

def mix (p p' : Policy R) (t : R) : Policy R := scale p t ++ scale p' (1-t)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem scale_mean (p : Policy R) (t : R) (f : ℕ → R) :
    mean (scale p t) f = t * mean p f := by
  induction p with
  | nil => simp [mean,scale]
  | cons a p ih =>
    simp only [mean,scale,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem mixed_mean (p p' : Policy R) (t : R) (f : ℕ → R) :
    mean (mix p p' t) f = t * mean p f + (1-t) * mean p' f := by
  rw [mix,← scale_mean,← scale_mean]
  simp only [mean,List.map_append,List.sum_append]

theorem scale_supported (hp : Support g p) (ht : 0 ≤ d) : Support g (scale p d) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact ⟨(hp b hb).1,mul_nonneg ht (hp b hb).2⟩

theorem mixed_dist (hp : Dist g p) (hp' : Dist g p') (ht : 0 ≤ d) (hu : d ≤ 1) :
    Dist g (mix p p' d) := by
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact scale_supported hp.1 ht a h
    · exact scale_supported hp'.1 (sub_nonneg.mpr hu) a h
  · rw [mixed_mean,hp.2,hp'.2]
    ring

theorem mixed_common (hp : Common g p r) (hp' : Common g p' s) (ht : 0 ≤ d) (hu : d ≤ 1) :
    Common g (mix p p' d) (d*r + (1-d)*s) := by
  intro y hy W hw
  rw [mixed_mean]
  exact add_le_add (mul_le_mul_of_nonneg_left (hp y hy W hw) ht)
    (mul_le_mul_of_nonneg_left (hp' y hy W hw) (sub_nonneg.mpr hu))

theorem mixed_separate (hp : Separate g p r) (hp' : Separate g p' s)
    (ht : 0 ≤ d) (hu : d ≤ 1) :
    Separate g (mix p p' d) (d*r + (1-d)*s) := by
  intro y hy P hv
  rw [mixed_mean]
  exact add_le_add (mul_le_mul_of_nonneg_left (hp y hy P hv) ht)
    (mul_le_mul_of_nonneg_left (hp' y hy P hv) (sub_nonneg.mpr hu))

#print axioms separate_common
#print axioms mean_add
#print axioms mean_mul
#print axioms mean_mono
#print axioms mean_const
#print axioms mean_lower
#print axioms rows_upper
#print axioms common_lower
#print axioms tradeoff
#print axioms ticket_mean
#print axioms tickets_dist
#print axioms positive_q
#print axioms endpoint_common
#print axioms endpoint_separate
#print axioms scale_mean
#print axioms mixed_mean
#print axioms scale_supported
#print axioms mixed_dist
#print axioms mixed_common
#print axioms mixed_separate

end SixGame
