import Slack

namespace Compressed
variable {V : Type}

/-- A fixed unweighted graph. The baseline U never depends on the later
    deletion of ordinary vertices. X specifies the undeleted vertices. -/
def TightStart (G : Graph V) (U : V → Prop) (k : Nat) (i : V) :=
  ∃ a d, G.src i a ∧ (contract G U).dst i d ∧ a+d = k

def TightArc (G : Graph V) (U : V → Prop) (k : Nat) (i j : V) :=
  ∃ a w d, Path G U i a ∧ G.arc i j w ∧ (contract G U).dst j d ∧ a+w+d = k

def TightStop (G : Graph V) (U : V → Prop) (k : Nat) (i : V) :=
  ∃ a d, Path G U i a ∧ G.dst i d ∧ a+d = k

inductive TightReach (G : Graph V) (U X : V → Prop) (k : Nat) : V → Prop where
  | src {i} : X i → TightStart G U k i → TightReach G U X k i
  | next {i j} : TightReach G U X k i → X j → TightArc G U k i j → TightReach G U X k j

def OpenPath (G : Graph V) (U X : V → Prop) (k : Nat) :=
  ∃ j, TightReach G U X k j ∧ TightStop G U k j

variable {G : Graph V} {U X : V → Prop} {i j : V} {a d k : Nat}

theorem direct_tail (G : Graph V) (U : V → Prop) (stop : G.dst i d) :
    (contract G U).dst i d :=
  ⟨i,0,d,.base,stop,Nat.zero_add d⟩

theorem prefix_least (no : NoCheap G U k) (path : Path G U i a)
    (tail : (contract G U).dst i d) (eq : a+d = k) : Least (Path G U i) a := by
  refine ⟨path,?_⟩
  intro b q
  obtain ⟨l,c,e,via,stop,rfl⟩ := tail
  have le := no _ _ _ (via.push q (fun _ h => h)) stop
  omega

theorem tight_reach (sub : ∀ v, X v → U v) (path : Path G X i a)
    (tail : (contract G U).dst i d) (eq : a+d = k) : TightReach G U X k i := by
  induction path generalizing d with
  | src x start => exact .src x ⟨_,_,start,tail,eq⟩
  | next pre x arc ih =>
    exact .next (ih (dst_prepend (sub _ x) arc tail) (by omega)) x
      ⟨_,_,_,pre.mono sub,arc,tail,eq⟩

theorem least_unique {P : Nat → Prop} {a b : Nat} (p : Least P a) (q : Least P b) :
    a = b := Nat.le_antisymm (p.2 _ q.1) (q.2 _ p.1)

/-- Equal-length witnesses can be joined across arcs. A strictly shorter
    prefix would contradict the global lower bound after appending the
    unmodified tail. This works for zero-length arcs as well. -/
theorem tight_lift (no : NoCheap G U k) (sub : ∀ v, X v → U v)
    (h : TightReach G U X k j) :
    ∃ a, Path G X j a ∧ Least (Path G U j) a := by
  induction h with
  | src x start =>
    obtain ⟨a,d,start,tail,eq⟩ := start
    exact ⟨a,.src x start,prefix_least no (.src (sub _ x) start) tail eq⟩
  | next _ x tight ih =>
    obtain ⟨b,pre,small⟩ := ih
    obtain ⟨a,w,d,p,arc,tail,eq⟩ := tight
    have least := prefix_least no p (dst_prepend (sub _ x) arc tail) (by omega)
    have same := least_unique small least
    subst b
    exact ⟨a+w,.next pre x arc,prefix_least no (.next p (sub _ x) arc) tail eq⟩

theorem tight_iff (no : NoCheap G U k) (sub : ∀ v, X v → U v) :
    Feasible G X k ↔ OpenPath G U X k := by
  constructor
  · rintro ⟨i,a,d,p,t,le⟩
    have q := p.mono sub
    have eq := Nat.le_antisymm le (no i a d q t)
    exact ⟨i,tight_reach sub p (direct_tail _ _ t) eq,a,d,q,t,eq⟩
  · rintro ⟨i,reach,a,d,path,t,eq⟩
    obtain ⟨b,p,small⟩ := tight_lift no sub reach
    have same := least_unique small (prefix_least no path (direct_tail _ _ t) eq)
    exact ⟨i,b,d,p,t,by omega⟩

theorem shortest_forced : Forced (shortest G) k i ↔ Forced G k i := by
  constructor
  · rintro ⟨a,d,s,t,le⟩
    exact ⟨a,d,s.1,t.1,le⟩
  · rintro ⟨a,d,s,t,le⟩
    obtain ⟨b,start,l⟩ := least_le s
    obtain ⟨c,stop,r⟩ := least_le t
    exact ⟨b,c,start,stop,by omega⟩

theorem no_cheap_shortest (no : NoCheap G (Free G U k) k) :
    NoCheap (shortest G) (Free (shortest G) U k) k := by
  intro i a d path stop
  exact no i a d ((restore_path path).mono fun _ x =>
    ⟨x.1,fun forced => x.2 (shortest_forced.mpr forced)⟩) stop.1

#print axioms prefix_least
#print axioms tight_iff
#print axioms no_cheap_shortest
end Compressed
