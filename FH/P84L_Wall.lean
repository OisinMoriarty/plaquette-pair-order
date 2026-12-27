/-
One history of a slab of the spatial torus as a history of the open cube on the
fundamental domain with corner p. The moves across the lateral seam become two
half-actions of the wall record; all other moves and the nodes stay inside.
-/
import FH.P84L_Compare
import FH.P84R_Flat
noncomputable section
namespace FH.P84L
open FH FHG FH.HX.Cu FH.DT Classical
open FH.R4 hiding Srt
open FH.P84A
open P84T (Loose Soft)
open MeasureTheory
variable {d J u : ℕ} {a b : ℤ} {δ ε : ℝ} {G : FHG.Graph} {T N N' : List Timed} {p : Site}
  {x : Site} {w : Word} {Q : Box} {L Ls Lr : List Ev} {i k : PA.KT d}

/-- the two half-actions of a move across the seam, in the coordinates of the cube -/
def halfS (d : ℕ) (p : Site) (y : Ev) : List Action := match y.2 with
  | .move x h a b a' b' =>
    [⟨y.1,⟨lf d p x,a,a'⟩,if h then .x1hi else .x2hi,
        faceFoot (if h then .x1hi else .x2hi) (lf d p x) y.1,.half⟩,
      ⟨y.1,⟨lf d p (FH.nbr x h),b,b'⟩,if h then .x1lo else .x2lo,
        faceFoot (if h then .x1lo else .x2lo) (lf d p (FH.nbr x h)) y.1,.half⟩]
  | .pin .. => []

/-- the wall record of a slab with end words i, k and seam moves Ls -/
def wall (d : ℕ) (p : Site) (i k : PA.KT d) (Ls : List Ev) : Record :=
  ⟨perW i,perW k,Ls.flatMap (halfS d p)⟩

/-- the other moves in the coordinates of the cube -/
def fill (d : ℕ) (p : Site) (L : List Ev) : List Ev := L.map fun y => (y.1,lfE d p y.2)

def liftT (d : ℕ) (p : Site) (a : Timed) : Timed := ⟨a.t,a.us.map fun u => ⟨lf d p u.x,u.a,u.a'⟩,a.pin⟩

/-- nodes of G in Q, as the graph kernel reads them -/
def nodesIn (Q : Box) (G : FHG.Graph) : List Timed :=
  ((List.finRange G.N).filter fun v => decide ((G.node v).In Q)).filterMap fun v => (G.node v).timed?

/-- the actions of the cube -/
def shownActs (d : ℕ) (p : Site) (i k : PA.KT d) (Q : Box) (G : FHG.Graph) (Ls Lr : List Ev) :=
  chron (FHG.presG Q (wall d p i k Ls) G ++ (fill d p Lr).map tmE)

theorem half_units {y : Ev} (h : Mv d y.2) : ((halfS d p y).filter fun a => a.kind ≠ .cap).map
    (fun a => (⟨a.t,[a.u],false⟩:Timed)) = y.2.units.map fun u => ⟨y.1,[⟨lf d p u.x,u.a,u.a'⟩],false⟩ := by
  obtain ⟨x,o,a,b,a',b',e,_⟩ := h
  simp [halfS,e,FreeEvent.units]

theorem pres_eq (h : ∀ y ∈ Ls, Mv d y.2) : FHG.presG Q (wall d p i k Ls) G =
    (Ls.flatMap fun y => y.2.units.map fun u => (⟨y.1,[⟨lf d p u.x,u.a,u.a'⟩],false⟩:Timed)) ++
      nodesIn Q G := by
  unfold FHG.presG nodesIn wall
  dsimp only
  congr 1
  induction Ls with
  | nil => rfl
  | cons y l ih =>
    rw [List.flatMap_cons,List.filter_append,List.map_append,List.flatMap_cons,
      ih fun z hz => h z (List.mem_cons_of_mem _ hz),half_units (h y List.mem_cons_self)]

/-- What the cube has to know of the nodes. -/
structure NodesMatch (d : ℕ) (p : Site) (Q : Box) (G : FHG.Graph) (N : List Timed) : Prop where
  base : Separate N
  sites : ∀ a ∈ N, ∀ u ∈ a.us, u.x ∈ sites d
  same : ∀ a, a ∈ nodesIn Q G ↔ ∃ c ∈ N, a = liftT d p c
  apart : Separate (nodesIn Q G)

/-- the splitting of one sorted list of legal moves at the seam -/
structure Sorted (d : ℕ) (p : Site) (N : List Timed) (L Ls Lr : List Ev) : Prop where
  order : Srt L
  perm : L.Perm (Ls ++ Lr)
  moves : ∀ y ∈ L, Mv d y.2
  seam : ∀ y ∈ Ls, Crs d p y.2
  rest : ∀ y ∈ Lr, ¬ Crs d p y.2
  free : ∀ y ∈ L, ∀ c ∈ N, y.1 ≠ c.t

namespace Sorted
variable (s : Sorted d p N L Ls Lr)
include s

theorem left {y : Ev} (h : y ∈ Ls) : y ∈ L := s.perm.mem_iff.mpr (List.mem_append_left _ h)
theorem right {y : Ev} (h : y ∈ Lr) : y ∈ L := s.perm.mem_iff.mpr (List.mem_append_right _ h)

theorem before (hd : 2 ≤ d) (m : NodesMatch d p Q G N) : Separate (N ++ acts d L) := by
  constructor
  · intro x a ha
    rcases List.mem_append.mp ha with h|h
    · exact m.base.one x a h
    exact acts_one hd L x a h
  · intro x
    refine List.pairwise_append.mpr ⟨m.base.dst x,?_,?_⟩
    · exact List.pairwise_map.mpr (s.order.imp fun h _ _ => h.ne)
    · intro a ha b hb _ _
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
      exact (s.free y hy a ha).symm

theorem order' : (Ls ++ Lr).Pairwise fun y z => y.1 ≠ z.1 :=
  s.perm.pairwise (s.order.imp fun h => h.ne) fun h => h.symm

theorem after (hd : 2 ≤ d) (m : NodesMatch d p Q G N) :
    Separate (FHG.presG Q (wall d p i k Ls) G ++ (fill d p Lr).map tmE) := by
  have h0 : 0 < d := by omega
  have o := List.pairwise_append.mp s.order'
  have nf {y : Ev} (hy : y ∈ L) {a : Timed} (ha : a ∈ nodesIn Q G) : y.1 ≠ a.t := by
    obtain ⟨c,hc,rfl⟩ := (m.same a).mp ha
    exact s.free y hy c hc
  rw [pres_eq fun y hy => s.moves y (s.left hy)]
  constructor
  · intro x a ha
    rcases List.mem_append.mp ha with h|h
    · rcases List.mem_append.mp h with h|h
      · obtain ⟨y,_,h⟩ := List.mem_flatMap.mp h
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
        exact (List.length_filter_le _ _).trans (by simp)
      · exact m.apart.one x a h
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      change (((lfE d p y.2).units).filter _).length ≤ 1
      rw [lfE_units h0 (s.moves y (s.right hy)) (s.rest y hy)]
      refine unit_one hd y.2 _ (fun u v e => ?_) x
      have := congrArg (redT d) e
      simpa only [red_lf h0] using this
  · intro x
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨?_,m.apart.dst x,?_⟩,?_,?_⟩
    · rw [List.pairwise_flatMap]
      refine ⟨fun y hy => ?_,o.1.imp fun {y z} ne a ha b hb _ _ => ?_⟩
      · obtain ⟨v,o,_,_,_,_,e,_⟩ := s.moves y (s.left hy)
        rw [e]
        simp only [FreeEvent.units,List.map_cons,List.map_nil]
        refine List.pairwise_cons.mpr ⟨?_,List.pairwise_singleton _ _⟩
        intro b hb
        rw [List.mem_singleton.mp hb]
        rintro ⟨u,hu,hx⟩ ⟨u',hu',hx'⟩
        rw [List.mem_singleton] at hu hu'
        subst hu hu'
        exact absurd (hx.trans hx'.symm) (lf_ne h0 hd v o)
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
        exact ne
    · intro a ha b hb _ _
      obtain ⟨y,hy,ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      exact nf (s.left hy) hb
    · refine List.pairwise_map.mpr (List.pairwise_map.mpr (o.2.1.imp fun h _ _ => h))
    · intro a ha b hb _ _
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
      obtain ⟨y',hy',rfl⟩ := List.mem_map.mp hz
      rcases List.mem_append.mp ha with h|h
      · obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp h
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
        exact o.2.2 y hy y' hy'
      · exact (nf (s.right hy') h).symm

/-- site by site the cube shows the slab -/
theorem entries (hd : 2 ≤ d) (m : NodesMatch d p Q G N) (hx : x ∈ bxS d p) :
    TV (shownActs d p i k Q G Ls Lr) x = TV (slabT d N L) (redT d x) := by
  have h0 : 0 < d := by omega
  refine R4.Srt.eq ((s.after hd m).srt x) ((s.before hd m).srt _) fun q => ?_
  unfold shownActs slabT
  rw [mem_TV_chron,mem_TV_chron,pres_eq fun y hy => s.moves y (s.left hy),mem_TV,mem_TV]
  have at' {v : Site} : lf d p v = x ↔ redT d v = redT d x := lf_eq h0 hx
  have pin {y : Ev} (hy : y ∈ L) : y.2.isPin = false := (s.moves y hy).pin
  constructor
  · rintro ⟨a,ha,u,hu,e,rfl⟩
    rcases List.mem_append.mp ha with h|h
    · rcases List.mem_append.mp h with h|h
      · obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp h
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
        rw [List.mem_singleton] at hu
        subst hu
        refine ⟨_,List.mem_append_right _ (List.mem_map_of_mem (s.left hy)),_,
          List.mem_map_of_mem hv,at'.mp e,?_⟩
        rw [pin (s.left hy)]
      · obtain ⟨c,hc,rfl⟩ := (m.same a).mp h
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
        refine ⟨c,List.mem_append_left _ hc,v,hv,?_,rfl⟩
        rw [← at'.mp e,bx_red (m.sites c hc v hv)]
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      change u ∈ (lfE d p y.2).units at hu
      rw [lfE_units h0 (s.moves y (s.right hy)) (s.rest y hy)] at hu
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      refine ⟨_,List.mem_append_right _ (List.mem_map_of_mem (s.right hy)),_,
        List.mem_map_of_mem hv,at'.mp e,?_⟩
      have : (lfE d p y.2).isPin = y.2.isPin := by cases y.2 <;> rfl
      simp only [tmE,this]
  · rintro ⟨a,ha,u,hu,e,rfl⟩
    rcases List.mem_append.mp ha with h|h
    · refine ⟨liftT d p a,List.mem_append_left _ (List.mem_append_right _ ((m.same _).mpr ⟨a,h,rfl⟩)),
        _,List.mem_map_of_mem hu,?_,rfl⟩
      exact at'.mpr ((bx_red (m.sites a h u hu)).trans e)
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      rcases List.mem_append.mp (s.perm.mem_iff.mp hy) with t|t
      · refine ⟨_,List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨y,t,List.mem_map_of_mem hv⟩)),_,List.mem_singleton_self _,at'.mpr e,?_⟩
        change (y.1,v.a,v.a',y.2.isPin) = _
        rw [pin hy]
      · refine ⟨tmE (y.1,lfE d p y.2),List.mem_append_right _ (List.mem_map_of_mem
          (List.mem_map_of_mem t)),⟨lf d p v.x,v.a,v.a'⟩,?_,at'.mpr e,?_⟩
        · change _ ∈ (lfE d p y.2).units
          rw [lfE_units h0 (s.moves y hy) (s.rest y t)]
          exact List.mem_map_of_mem hv
        · have : (lfE d p y.2).isPin = y.2.isPin := by cases y.2 <;> rfl
          simp only [tmE,this]

/-- off the cube nothing acts -/
theorem outside (hd : 2 ≤ d) (hq : Q.sites = bxS d p) (hx : x ∉ bxS d p) :
    TV (shownActs d p i k Q G Ls Lr) x = [] := by
  have h0 : 0 < d := by omega
  refine List.eq_nil_iff_forall_not_mem.mpr fun q hq' => ?_
  unfold shownActs at hq'
  rw [mem_TV_chron,pres_eq fun y hy => s.moves y (s.left hy),mem_TV] at hq'
  obtain ⟨a,ha,u,hu,e,_⟩ := hq'
  apply hx
  rcases List.mem_append.mp ha with h|h
  · rcases List.mem_append.mp h with h|h
    · obtain ⟨y,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
      rw [List.mem_singleton] at hu
      rw [← e,hu]
      exact lf_mem h0 _
    · obtain ⟨v,hv,g⟩ := List.mem_filterMap.mp h
      have i := of_decide_eq_true (List.mem_filter.mp hv).2
      rw [← e,(physical_info g).2.2.1 u hu,← hq]
      exact i.1
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    change u ∈ (lfE d p y.2).units at hu
    rw [lfE_units h0 (s.moves y (s.right hy)) (s.rest y hy)] at hu
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hu
    rw [← e]
    exact lf_mem h0 _

theorem closes (hd : 2 ≤ d) (hq : Q.sites = bxS d p) (m : NodesMatch d p Q G N)
    (r : run (slabT d N L) (canonicalWord i) = some (canonicalWord k)) :
    ∃ v, run (shownActs d p i k Q G Ls Lr) (perW i) = some v ∧ ∀ x ∈ Q.sites, v x = perW k x := by
  have h0 : 0 < d := by omega
  have can (l : PA.KT d) (x : Site) : canonicalWord l (redT d x) = perW l x := by
    rw [canonical_on l (red_bx h0 x),perW_red]
  refine ⟨fun x => if x ∈ Q.sites then perW k x else perW i x,(run_iff _ _ _).mpr fun x => ?_,
    fun x hx => if_pos hx⟩
  by_cases hx : x ∈ Q.sites
  · rw [if_pos hx,s.entries hd m (hq ▸ hx)]
    have := (run_iff _ _ _).mp r (redT d x)
    rwa [can,can] at this
  · rw [if_neg hx,s.outside hd hq (hq ▸ hx)]
    rfl

theorem shown (hd : 2 ≤ d) (hq : Q.sites = bxS d p) (m : NodesMatch d p Q G N)
    (r : run (slabT d N L) (canonicalWord i) = some (canonicalWord k)) :
    Shown d Q (canonicalWord i) (slabT d N L)
      ⟨perW i,shownActs d p i k Q G Ls Lr⟩ := by
  have h0 : 0 < d := by omega
  obtain ⟨v,e,_⟩ := s.closes hd hq m r
  refine ⟨(s.before hd m).nice r,(s.after hd m).nice e,fun x _ => ?_,
    fun x hx => s.entries hd m (hq ▸ hx)⟩
  rw [canonical_on i (red_bx h0 x),perW_red]
end Sorted

/-- the wall made of the seam moves is unrestricted -/
theorem wall_free (hd : 2 ≤ d) (hq : Q.x1 = p.1 ∧ Q.x2 = p.2 ∧ Q.L1 = d ∧ Q.L2 = d)
    (h : ∀ y ∈ Ls, Mv d y.2 ∧ Crs d p y.2 ∧ Q.t0 < y.1 ∧ y.1 < Q.t1) :
    Unrestr Q (wall d p i k Ls) := by
  have h0 : 0 < d := by omega
  obtain ⟨q1,q2,q3,q4⟩ := hq
  have hs : Q.sites = bxS d p := by simp only [Box.sites,bxS,q1,q2,q3,q4]
  intro c hc
  obtain ⟨y,hy,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨⟨x,o,a,b,a',b',e,_⟩,cr,t0,t1⟩ := h y hy
  rw [e] at cr
  have out : FH.nbr (lf d p x) o ∉ bxS d p := fun m => cr (nb_lf h0 m)
  have mx := mem_bxS.mp (lf_mem (p:=p) h0 x)
  have mn := mem_bxS.mp (lf_mem (p:=p) h0 (FH.nbr x o))
  have rn : redT d (lf d p (FH.nbr x o)) = redT d (FH.nbr (lf d p x) o) :=
    (red_lf h0 _).trans (red_nb h0 (red_lf h0 x).symm o)
  rw [mem_bxS] at out
  simp only [halfS,e,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · refine ⟨rfl,by rw [hs]; exact lf_mem h0 _,t0,t1,if o then .x1hi else .x2hi,?_⟩
    cases o
    · have : p.2 + d ≤ (lf d p x).2+1 := by
        simp only [FH.nbr,Bool.false_eq_true,if_false] at out; omega
      have : (p.2:ℝ) + d ≤ (lf d p x).2+1 := by exact_mod_cast this
      simp only [Bool.false_eq_true,if_false,faceDepth,q2,q4]; linarith
    · have : p.1 + d ≤ (lf d p x).1+1 := by simp only [FH.nbr,if_true] at out; omega
      have : (p.1:ℝ) + d ≤ (lf d p x).1+1 := by exact_mod_cast this
      simp only [if_true,faceDepth,q1,q3]; linarith
  · refine ⟨rfl,by rw [hs]; exact lf_mem h0 _,t0,t1,if o then .x1lo else .x2lo,?_⟩
    have wrap {n m q : ℤ} (lo : q ≤ n ∧ n < q+d) (e : n % (d:ℤ) = m % d) (hm : m = q+d) : n = q :=
      uniqZ h0 lo ⟨le_rfl,by omega⟩ (by rw [e,hm,Int.add_emod_right])
    cases o
    · have t : (lf d p x).2+1 = p.2 + d := by
        simp only [FH.nbr,Bool.false_eq_true,if_false] at out; omega
      have := wrap mn.2 (congrArg Prod.snd rn) (by simpa [FH.nbr] using t)
      simp only [Bool.false_eq_true,if_false,faceDepth,q2,this]; norm_num
    · have t : (lf d p x).1+1 = p.1 + d := by simp only [FH.nbr,if_true] at out; omega
      have := wrap mn.1 (congrArg Prod.fst rn) (by simpa [FH.nbr] using t)
      simp only [if_true,faceDepth,q1,this]; norm_num

#print axioms Sorted.entries
#print axioms Sorted.shown
#print axioms wall_free
end FH.P84L
