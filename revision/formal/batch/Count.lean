import Pairs
namespace Batch
variable {m : Nat} {K : Type} [Lean.Grind.Field K]

abbrev Slot (m : Nat) := Fin m × Fin m

def row (i : Fin m) := (List.finRange m).map (fun j => (i,j))
def slots (m : Nat) : List (Slot m) := (List.finRange m).flatMap row

theorem slots_length (m : Nat) : (slots m).length = m^2 := by
  have len (l : List (Fin m)) : (l.flatMap row).length = l.length * m := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
      simp [row]
  rw [slots,len,List.length_finRange,Nat.pow_two]

theorem all_slots (i j : Fin m) : (i,j) ∈ slots m :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩

theorem slots_nd (m : Nat) : (slots m).Nodup := by
  have inner (i : Fin m) (l : List (Fin m)) (h : l.Nodup) :
      (l.map (fun j => (i,j))).Nodup := by
    induction l with
    | nil => simp
    | cons j l ih =>
      obtain ⟨p,q⟩ := List.nodup_cons.mp h
      simpa [p] using ih q
  unfold slots
  have nd := List.nodup_finRange m
  generalize List.finRange m = l at nd ⊢
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons]
    apply List.nodup_append.mpr
    refine ⟨inner _ _ (List.nodup_finRange _), ih q, ?_⟩
    intro a ha b hb eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp hb
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    have iy : i = y := congrArg Prod.fst eq
    exact p (iy.symm ▸ hy)

def kind (z : Slot m) : Point m :=
  if h : z.1.val < z.2.val then .pair ⟨z.1,z.2,h⟩
  else if g : z.2.val < z.1.val then .pair ⟨z.2,z.1,g⟩
  else .single z.1

def fiber : Point m → List (Slot m)
  | .single i => [(i,i)]
  | .pair e => [(e.i,e.j),(e.j,e.i)]

theorem kind_fiber (z : Slot m) : z ∈ fiber (kind z) := by
  rcases z with ⟨i,j⟩
  simp only [kind]
  split
  · exact List.mem_cons_self
  split
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · have : i=j := by omega
    subst j
    exact List.mem_cons_self

private theorem filter_nd {X : Type} {l : List X} (nd : l.Nodup) (f : X → Bool) :
    (l.filter f).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    rw [List.filter_cons]
    split
    · exact List.nodup_cons.mpr ⟨fun h => a (List.mem_filter.mp h).1,ih b⟩
    · exact ih b

theorem need (p : Point m) :
    ((slots m).map kind).count p ≤ (fiber p).length := by
  rw [List.count_eq_length_filter,List.filter_map,List.length_map]
  apply List.Nodup.length_le_of_subset (filter_nd (slots_nd m) _)
  intro z mem
  have h : kind z = p := eq_of_beq (List.mem_filter.mp mem).2
  rw [← h]
  exact kind_fiber z

theorem length_le {X : Type} [DecidableEq X] (a b : List X)
    (h : ∀ x, a.count x ≤ b.count x) : a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x l ih =>
    have xmem : x ∈ b := by
      apply List.count_pos_iff.mp
      have hx := h x
      rw [List.count_cons_self] at hx
      omega
    have all (y : X) : l.count y ≤ (b.erase x).count y := by
      have c := h y
      rw [List.count_cons] at c
      rw [List.count_erase]
      split <;> split at c <;> omega
    have len := ih _ all
    have pos := List.length_pos_of_mem xmem
    rw [List.length_erase_of_mem xmem] at len
    rw [List.length_cons]
    omega

theorem rank_cost {L : Batch m K} {e : Edge m} (r : RankTwo L e) :
    2 ≤ (L.map key).count (.pair e) := by
  rw [List.count_eq_length_filter,List.filter_map,List.length_map]
  let J := L.filter (fun q => key q == .pair e)
  change 2 ≤ J.length
  have listed (x y : K) (h : Probe.pair e x y ∈ L) : Probe.pair e x y ∈ J :=
    List.mem_filter.mpr ⟨h,by simp [key]⟩
  have hit (q : Probe m K) (h : q ∈ J) : key q = .pair e :=
    eq_of_beq (List.mem_filter.mp h).2
  apply Classical.byContradiction
  intro low
  by_cases zero : J.length = 0
  · have none := List.eq_nil_of_length_eq_zero zero
    have ker : Kernel L e 1 0 := by
      intro x y mem
      have := listed x y mem
      rw [none] at this
      contradiction
    exact neq_one (r _ _ ker).1
  obtain ⟨q,h⟩ := List.length_eq_one_iff.mp (show J.length = 1 by omega)
  have tag : key q = .pair e := hit q (h.symm ▸ List.mem_singleton_self _)
  cases q with
  | single => contradiction
  | pair f a b =>
    have fe : f = e := Point.pair.inj tag
    subst f
    have unique (x y : K) (mem : Probe.pair e x y ∈ L) : x = a ∧ y = b := by
      have c := listed x y mem
      simpa [h] using c
    have ker : Kernel L e b a := by
      intro x y mem
      obtain ⟨rfl,rfl⟩ := unique x y mem
      grind
    obtain ⟨zb,za⟩ := r _ _ ker
    have kill : Kernel L e 1 0 := by
      intro x y mem
      obtain ⟨rfl,rfl⟩ := unique x y mem
      grind
    exact neq_one (r _ _ kill).1

theorem joint_length {P : Policy m K} (ok : Correct P) : m^2 ≤ (joint P).length := by
  have le (p : Point m) :
      ((slots m).map kind).count p ≤ ((joint P).map key).count p := by
    apply Nat.le_trans (need p)
    cases p with
    | pair e => exact rank_cost (rank_required ok e)
    | single i =>
      obtain ⟨x,_,mem⟩ := singleton_required ok i
      exact List.count_pos_iff.mpr (List.mem_map.mpr ⟨.single i x,mem,rfl⟩)
  have len := length_le _ _ le
  simpa only [List.length_map,slots_length] using len

theorem lower {P : Policy m K} (ok : Correct P) {d : Nat} (size : Affordable P d) :
    m^2 ≤ d := by
  have tot : Total (m:=m) Fin.val := fun {_ _} e => Fin.ext e
  exact Nat.le_trans (joint_length ok) (size _ (extend_valid _ tot))

#print axioms lower
end Batch
