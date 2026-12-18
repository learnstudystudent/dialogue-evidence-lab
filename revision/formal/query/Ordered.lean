import Unknown
namespace Query.Ordered
open FieldEffect

variable {n k d : Nat} {K : Type} [Lean.Grind.Field K] {T : Fin n → Prop}

/-- Internal labels start at zero. before j has j.val source labels. -/
def before (j : Fin n) : List (Fin n) :=
  List.ofFn (fun i : Fin j.val => ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩)

theorem before_nd (j : Fin n) : (before j).Nodup := by
  unfold before List.Nodup
  rw [List.pairwise_iff_getElem]
  intro a b ha hb lt ab
  rw [List.getElem_ofFn,List.getElem_ofFn] at ab
  exact Nat.ne_of_lt lt (congrArg Fin.val ab)

theorem before_mem (i j : Fin n) : i ∈ before j ↔ i.val < j.val := by
  unfold before
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨x,rfl⟩
    exact x.isLt
  · intro h
    exact ⟨⟨i.val,h⟩,rfl⟩

def singles (m : Fin n) : List (Q (Fin n)) :=
  (before m).map (fun i => (i,none))

theorem mem_single {m i : Fin n} {o : Option (Fin n)} :
    (i,o) ∈ singles m ↔ o = none ∧ i.val < m.val := by
  rw [singles,List.mem_map]
  constructor
  · rintro ⟨a,h,eq⟩
    have e : a = i := congrArg Prod.fst eq
    subst a
    exact ⟨(congrArg Prod.snd eq).symm,(before_mem i m).mp h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨i,(before_mem i m).mpr h,rfl⟩

theorem singles_len (m : Fin n) : (singles m).length = m.val := by
  simp [singles,before]

theorem singles_legal (m : Fin n) (hk : 1 ≤ k) :
    ∀ q ∈ singles m, Legal k q := by
  rintro ⟨i,o⟩ h
  obtain ⟨rfl,_⟩ := mem_single.mp h
  exact ⟨hk, by simp⟩

private theorem nd_attach (j : Fin n) (o : Option (Fin n)) :
    ((before j).map (fun x => (x,o))).Nodup := by
  have nd := before_nd j
  generalize before j = l at nd ⊢
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨na,hn⟩ := List.nodup_cons.mp nd
    simpa [na] using ih hn

theorem singles_nd (m : Fin n) : (singles m).Nodup := nd_attach _ _

variable [DecidablePred T]

def middle (T : Fin n → Prop) [DecidablePred T] (m : Fin n) :=
  (before m).filter (fun j => decide (¬ T j))

def block (j : Fin n) : List (Q (Fin n)) := (before j).map (fun i => (i,some j))

def doubles (T : Fin n → Prop) [DecidablePred T] (m : Fin n) :=
  (middle T m).flatMap block

def cost (T : Fin n → Prop) [DecidablePred T] (m : Fin n) :=
  m.val + ((middle T m).map Fin.val).sum

theorem mem_double {m i : Fin n} {o : Option (Fin n)} :
    (i,o) ∈ doubles T m ↔
      ∃ j, o = some j ∧ ¬T j ∧ i.val < j.val ∧ j.val < m.val := by
  unfold doubles middle block
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j,h,e⟩
    obtain ⟨a,l,eq⟩ := List.mem_map.mp e
    have ai : a = i := congrArg Prod.fst eq
    subst a
    obtain ⟨jm, hj⟩ := List.mem_filter.mp h
    exact ⟨j,(congrArg Prod.snd eq).symm, of_decide_eq_true hj,
         (before_mem i j).mp l,(before_mem j m).mp jm⟩
  · rintro ⟨j,rfl,nj,ij,jm⟩
    exact ⟨j,List.mem_filter.mpr ⟨(before_mem j m).mpr jm,decide_eq_true nj⟩,
            List.mem_map.mpr ⟨i,(before_mem i j).mpr ij,rfl⟩⟩

theorem doubles_len (m : Fin n) :
    (doubles T m).length = ((middle T m).map Fin.val).sum := by
  unfold doubles
  generalize middle T m = l
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,ih]
    simp [block,before]

theorem doubles_legal (m : Fin n) : ∀ q ∈ doubles T m, Legal 2 q := by
  rintro ⟨i,o⟩ h
  obtain ⟨j,rfl,_,ij,_⟩ := mem_double.mp h
  have ne : i ≠ j := by omega
  exact ⟨by simp,by simp [ne]⟩

theorem doubles_nd (m : Fin n) : (doubles T m).Nodup := by
  unfold doubles
  have nd : (middle T m).Nodup := keep_nd _ (before_nd _) _
  generalize middle T m = l at nd ⊢
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨notin, hl⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons]
    apply List.nodup_append.mpr
    refine ⟨nd_attach _ _, ih hl, ?_⟩
    intro a ha b hb eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,m⟩ := List.mem_flatMap.mp hb
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
    have : j = y := Option.some.inj (congrArg Prod.snd eq)
    exact notin (this.symm ▸ hy)

theorem joint_nd (m : Fin n) : (singles m ++ doubles T m).Nodup := by
  refine List.nodup_append.mpr ⟨singles_nd _, doubles_nd _, ?_⟩
  intro a ha b hb eq
  subst b
  obtain ⟨i,o⟩ := a
  obtain ⟨rfl,_⟩ := mem_single.mp ha
  obtain ⟨j,e,_⟩ := mem_double.mp hb
  contradiction

end Query.Ordered
