import Query
namespace Query

variable {V : Type} [DecidableEq V] {T : V → Prop}

structure Layout (T : V → Prop) where
  all : List V
  noDup : all.Nodup
  cover : ∀ a, a ∈ all
  hidden : List V
  hnd : hidden.Nodup
  hidden_iff : ∀ i, i ∈ hidden ↔ ¬ T i
  t : V
  s : V
  ht : T t
  hs : T s
  unique : t = s → ∀ x, T x → x = t

def oneCost (p : Layout T) :=
  p.all.length - if p.t = p.s then 1 else 0

def twoCost (p : Layout T) :=
  oneCost p + p.hidden.length * (p.all.length - 2)

def one (p : Layout T) : List (Q V) :=
  (if p.t = p.s then p.all.erase p.t else p.all).map (fun i => (i, none))

def block (p : Layout T) (f : V → V) (j : V) : List (Q V) :=
  ((p.all.erase j).erase (f j)).map (fun i => (i,some j))

def pairs (p : Layout T) (f : V → V) : List (Q V) :=
  p.hidden.flatMap (block p f)

theorem erase_mem {l : List V} (hn : l.Nodup) (a b : V) :
    a ∈ l.erase b ↔ a ∈ l ∧ a ≠ b := by
  by_cases e : a = b
  · subst a; simp [hn.not_mem_erase]
  · simp [List.mem_erase_of_ne e, e]

theorem one_mem (p : Layout T) (i : V) (o : Option V) :
    (i,o) ∈ one p ↔ o = none ∧ (i ≠ p.t ∨ p.t ≠ p.s) := by
  unfold one
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, eq⟩
    have e : a = i := congrArg Prod.fst eq
    refine ⟨(congrArg Prod.snd eq).symm, ?_⟩
    subst a
    split at ha
    · exact Or.inl ((erase_mem p.noDup _ _).mp ha).2
    · next ne => exact Or.inr ne
  · rintro ⟨rfl,dis⟩
    refine ⟨i, ?_, rfl⟩
    split
    · next e => exact (erase_mem p.noDup _ _).mpr ⟨p.cover i, dis.resolve_right (fun h => h e)⟩
    · exact p.cover i

theorem pairs_mem (p : Layout T) (f : V → V) (i : V) (o : Option V) :
    (i,o) ∈ pairs p f ↔ ∃ j, o = some j ∧ ¬T j ∧ i ≠ j ∧ i ≠ f j := by
  simp [pairs, block, List.mem_flatMap, List.mem_map, p.hidden_iff,
        erase_mem (p.noDup.erase _), erase_mem p.noDup, p.cover]
  constructor
  · rintro ⟨j,n,x,⟨ne,nef⟩,eq,ho⟩
    subst x
    exact ⟨j,ho.symm,n,ne,nef⟩
  · rintro ⟨j,rfl,n,ne,nef⟩
    exact ⟨j,n,i,⟨ne,nef⟩,rfl,rfl⟩

theorem one_len (p : Layout T) : (one p).length = oneCost p := by
  unfold one oneCost
  by_cases u : p.t = p.s <;> simp only [u, ite_true, ite_false, List.length_map,
    List.length_erase_of_mem (p.cover _), Nat.sub_zero]

theorem pairs_len (p : Layout T) (f : V → V) (hf : ∀ j, T (f j)) :
    (pairs p f).length = p.hidden.length * (p.all.length - 2) := by
  have step (l : List V) (sub : ∀ j ∈ l, ¬ T j) :
      (l.flatMap (block p f)).length = l.length * (p.all.length - 2) := by
    induction l with
    | nil => simp
    | cons j l ih =>
      have ne : f j ≠ j := fun e => sub j List.mem_cons_self (e ▸ hf j)
      have mem := (List.mem_erase_of_ne ne).mpr (p.cover (f j))
      have e : (block p f j).length = p.all.length - 2 := by
        rw [block, List.length_map, List.length_erase_of_mem mem,
          List.length_erase_of_mem (p.cover j), Nat.sub_sub]
      rw [List.flatMap_cons,List.length_append, e,
          ih (fun a ha => sub a (List.mem_cons_of_mem _ ha)), List.length_cons,
          Nat.succ_mul, Nat.add_comm]
  exact step p.hidden (fun j m => (p.hidden_iff j).mp m)

omit [DecidableEq V] in
private theorem ndmap (l : List V) (o : Option V) (hn : l.Nodup) :
    (l.map (fun x => (x,o))).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨na,nd⟩ := List.nodup_cons.mp hn
    simpa [na] using ih nd

theorem one_nd (p : Layout T) : (one p).Nodup := by
  apply ndmap
  split
  · exact p.noDup.erase _
  · exact p.noDup

theorem pair_nd (p : Layout T) (f : V → V) : (pairs p f).Nodup := by
  unfold pairs
  have nd := p.hnd
  generalize p.hidden = l at nd ⊢
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨notin, hl⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons]
    apply List.nodup_append.mpr
    refine ⟨ndmap _ _ ((p.noDup.erase _).erase _), ih hl, ?_⟩
    intro a ha b hb eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,m⟩ := List.mem_flatMap.mp hb
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
    have : j = y := Option.some.inj (congrArg Prod.snd eq)
    exact notin (this.symm ▸ hy)

theorem joint_nd (p : Layout T) (f : V → V) : (one p ++ pairs p f).Nodup := by
  refine List.nodup_append.mpr ⟨one_nd _, pair_nd _ _, ?_⟩
  intro a ha b hb eq
  subst b
  obtain ⟨i,o⟩ := a
  obtain ⟨rfl,_⟩ := (one_mem p i o).mp ha
  obtain ⟨j, e, _⟩ := (pairs_mem p f i none).mp hb
  contradiction

theorem one_legal (p : Layout T) {k : Nat} (hk : 1 ≤ k) :
    ∀ q ∈ one p, Legal k q := by
  rintro ⟨i,o⟩ m
  obtain ⟨rfl,_⟩ := (one_mem p i o).mp m
  exact ⟨hk, by simp⟩

theorem pairs_legal (p : Layout T) (f : V → V) :
    ∀ q ∈ pairs p f, Legal 2 q := by
  rintro ⟨i,o⟩ m
  obtain ⟨j,rfl,_,ne,_⟩ := (pairs_mem p f i o).mp m
  exact ⟨by simp, by simp [ne]⟩

end Query
