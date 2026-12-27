/-
The tests of a slab are read in the open cube: for one history of the slab, cut at the seam
into the wall `wall d c i k Ls` and the free list `fill d c Lr` (P84L_Wall), the record
`slabRec` and the record of the cube agree on every box well inside the slab.
Result: `FH.P84L.Matching`, for all packets of all marked slabs.
-/
import FH.P84R_Load
import FH.P84L_Final
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH FHG Classical
open FH.HX.Cu (Ev hv hv1)
open FH.R4 hiding Srt
open FH.DT (lf bxS lfE lf_eq mem_bxS lf_mem red_lf Mv Crs)
open FH.P84A (canonicalWord seamAt slabT acts between)
open FH.P84L (wall fill Sorted NodesMatch shownActs nodesIn liftT Seen)
open FH.RiskH.Translate (Related)
open P84T (pack Reads)
attribute [local irreducible] FHG.cps
variable {d : ℕ} {c : Site} {S S' : ℝ} {Q R : Box} {G : FHG.Graph} {i k : PA.KT d}
  {N : List Timed} {L Ls Lr : List Ev}

theorem toEv_act (hd : 2 ≤ d) (c : Site) {y : Ev} (h : Mv d y.2) :
    toEv d c ⟨y.1,FHG.tunits d y.2,y.2.isPin⟩ = some (y.1,lfE d c y.2) := by
  have hd0 : 0 < d := by omega
  obtain ⟨t,e⟩ := y
  obtain ⟨x,b,k,m,k',m',e,_⟩ := h
  dsimp only at e
  subst e
  have dir : decide (redT d (redT d (nbr x b)) = redT d (nbr (redT d x) true)) = b := by
    rw [red_red,red_nbr (red_red x) true]
    cases b with
    | true => simp
    | false =>
      rw [decide_eq_false_iff_not]
      intro h
      have := congrArg Prod.fst h
      simp only [redT,nbr,if_true,if_false,Bool.false_eq_true] at this
      exact nbr_red hd x true (by simp only [redT,nbr,if_true]; rw [← this])
  have site : lf d c (redT d x) = lf d c x :=
    (lf_eq hd0 (lf_mem hd0 x)).mpr (by rw [red_lf hd0,red_red])
  change some ((t,FreeEvent.move (lf d c (redT d x))
    (decide (redT d (redT d (nbr x b)) = redT d (nbr (redT d x) true))) k m k' m') : Ev) = _
  rw [dir,site]
  rfl

/-- a move across the seam does not touch a box well inside -/
theorem seam_silent (hd : 0 < d) (w : Within d c S S' R) {y : Ev} (h : Crs d c y.2) :
    hv1 R (y.1,lfE d c y.2) = [] := by
  by_contra n
  obtain ⟨x,b,k,m,k',m',e,_,r⟩ := hv1_info n
  obtain ⟨t,f⟩ := y
  cases f with
  | pin => exact h
  | move z b1 k1 m1 k1' m1' =>
    simp only [lfE,FreeEvent.move.injEq] at e
    obtain ⟨rfl,rfl,-⟩ := e
    refine h (FH.DT.nb_lf hd ?_)
    rw [mem_bxS]
    rcases r with r|r
    · have := w.site _ r
      cases b1 <;> simp only [nbr,if_true,if_false,Bool.false_eq_true] <;> omega
    · have := w.site _ r
      omega

theorem slab_free_halves (hd : 2 ≤ d) (m : NodesMatch d c Q G N) (s : Sorted d c N L Ls Lr)
    (w : Within d c S S' R) :
    (hv R (slabEv d c (slabT d N L))).Perm (hv R (fill d c Lr)) := by
  have hd0 : 0 < d := by omega
  have nodes : N.filterMap (toEv d c) = [] := by
    refine List.filterMap_eq_nil_iff.mpr fun a ha => ?_
    obtain ⟨v,_,g⟩ := P84L.mem_nodesIn.mp ((m.same (liftT d c a)).mpr ⟨a,ha,rfl⟩)
    obtain ⟨_,_,_,r,hr⟩ := P84A.physical_info g
    have l := congrArg List.length hr
    simp only [liftT,List.length_map,List.length_singleton] at l
    obtain ⟨u,hu⟩ := List.length_eq_one_iff.mp l
    unfold toEv
    rw [hu]
  have mv (l : List Ev) (h : ∀ y ∈ l, Mv d y.2) :
      (acts d l).filterMap (toEv d c) = fill d c l := by
    induction l with
    | nil => rfl
    | cons y l ih =>
      change List.filterMap (toEv d c) (⟨y.1,FHG.tunits d y.2,y.2.isPin⟩ :: acts d l) = _
      rw [List.filterMap_cons_some (toEv_act hd c (h y List.mem_cons_self)),
        ih fun z hz => h z (List.mem_cons_of_mem _ hz)]
      rfl
  have p : (slabEv d c (slabT d N L)).Perm (fill d c Ls ++ fill d c Lr) := by
    refine ((chron_perm _).filterMap _).trans ?_
    rw [List.filterMap_append,nodes,List.nil_append,mv L s.moves]
    unfold fill
    rw [← List.map_append]
    exact s.perm.map _
  refine (p.flatMap_right (hv1 R)).trans (List.Perm.of_eq ?_)
  rw [List.flatMap_append]
  have z : (fill d c Ls).flatMap (hv1 R) = [] := by
    refine List.flatMap_eq_nil_iff.mpr fun a ha => ?_
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    exact seam_silent hd0 w (s.seam y hy)
  rw [z,List.nil_append]
  rfl

/-- the word of the cube -/
theorem cube_word (t : ℝ) :
    (⟨Q,wall d c i k Ls,G,pack (fill d c Lr),false⟩ : FHG.MHist).word t =
      wordAt (perW i) (shownActs d c i k Q G Ls Lr) t := by
  have e : (List.ofFn fun r : Fin (fill d c Lr).length =>
      (⟨((fill d c Lr).get r).1,((fill d c Lr).get r).2.units,((fill d c Lr).get r).2.isPin⟩ : Timed)) =
      (fill d c Lr).map FH.HX.Cu.tmE := by
    conv_rhs => rw [← List.ofFn_get (fill d c Lr),List.map_ofFn]
    rfl
  exact congrArg (fun l => wordAt (perW i) (chron (FHG.presG Q (wall d c i k Ls) G ++ l)) t) e

/-- **Matching of the records.** -/
theorem slab_match (hd : 2 ≤ d) (hq : Q.sites = bxS d c) (m : NodesMatch d c Q G N)
    (s : Sorted d c N L Ls Lr)
    (r : run (slabT d N L) (canonicalWord i) = some (canonicalWord k))
    (w : Within d c S S' R) :
    Related R 0 0 (FHG.candRec P84T.actual ⟨Q,wall d c i k Ls,G,pack (fill d c Lr),false⟩ R)
      (slabRec c G i (slabT d N L) R) := by
  have sh := s.shown hd hq m r
  have word (t : ℝ) : FH.RiskH.Translate.same R 0
      ((⟨Q,wall d c i k Ls,G,pack (fill d c Lr),false⟩ : FHG.MHist).word t)
      (slabWord i (slabT d N L) t) := by
    intro x hx
    have hx' : x ∈ Q.sites := by
      have := w.site x hx
      rw [hq,mem_bxS]
      omega
    rw [cube_word,add_zero]
    exact (sh.at hx' t).symm
  refine ⟨word _,word _,?_⟩
  rw [show FH.RiskH.Translate.move 0 0 = id from funext P84T.move_zero,List.map_id]
  change (hv R _ ++ _).Perm (FHG.halves R (pack (fill d c Lr)) ++ _)
  refine List.Perm.append_right _ ((slab_free_halves hd m s w).trans (List.Perm.of_eq ?_))
  have h := FH.HX.Cu.halves_hv R (pack (fill d c Lr)).2.1 (pack (fill d c Lr)).2.2
  exact ((h.trans (congrArg (hv R) (P84T.unroll_pack (fill d c Lr))))).symm

theorem between_self {l : List Timed} (h : ∀ y ∈ l, S < y.t ∧ y.t < S') :
    between S S' l = l := by
  unfold between FH.DT.Temporal.before FH.DT.Temporal.after
  rw [List.filter_filter]
  exact List.filter_eq_self.mpr fun y hy => by simp [h y hy]

theorem start_word (i : PA.KT d) {l : List Timed} (h : ∀ y ∈ l, S < y.t) :
    PA.res d (wordAt (canonicalWord i) l S) = i := by
  have e : l.filter (fun a => decide (a.t ≤ S)) = [] :=
    List.filter_eq_nil_iff.mpr fun y hy => by simpa using h y hy
  unfold wordAt
  rw [e,show chron ([] : List Timed) = [] by simp [chron]]
  exact P84A.res_canonical i

namespace Stage
variable {ℓ j : ℕ} {q : World} {δ : ℝ} (a : Stage q) (p : Pick q.P q.L q.J ℓ q.ρ a.R)

/-- the boxes read by a flag with its reserved ball in the slab are well inside -/
theorem read_within {e : FHG.Flag} (r0 : 1024 ≤ e.r) (dp : a.Deep p δ j e.x (16*e.r))
    (u : Reads e R) : Within q.L (p.A.1,p.A.2.1) (seamAt p.A.2.2 q.L δ j)
      (seamAt p.A.2.2 q.L δ (j+1)) R := by
  have cl := u.close r0
  have ends := (RiskF.ends R).le
  have ti (t : ℝ) (ht : R.t0 ≤ t ∧ t ≤ R.t1) : |t-e.x.2.2| ≤ 2*e.r := by
    have m : ((R.x1:ℝ)-1/2,(R.x2:ℝ)-1/2,t) ∈ R.set :=
      ⟨le_rfl,by dsimp only; linarith [Nat.cast_nonneg (α:=ℝ) R.L1],le_rfl,
        by dsimp only; linarith [Nat.cast_nonneg (α:=ℝ) R.L2],ht.1,ht.2⟩
    exact (cl m).2.2
  refine ⟨fun z hz => ?_,?_,?_⟩
  · obtain ⟨h1,h2,_⟩ := cl (set_point hz ⟨le_rfl,ends⟩)
    rw [abs_le] at h1 h2
    dsimp only at h1 h2 ⊢
    have x0 := dp.x0; have x1 := dp.x1; have y0 := dp.y0; have y1 := dp.y1
    have b1 : (p.A.1:ℝ)+1 ≤ z.1 := by linarith
    have b2 : (z.1:ℝ)+1 < p.A.1+q.L := by linarith
    have b3 : (p.A.2.1:ℝ)+1 ≤ z.2 := by linarith
    have b4 : (z.2:ℝ)+1 < p.A.2.1+q.L := by linarith
    exact ⟨⟨by exact_mod_cast b1,by exact_mod_cast b2⟩,by exact_mod_cast b3,by exact_mod_cast b4⟩
  · have h := abs_le.mp (ti _ ⟨le_rfl,ends⟩)
    linarith [dp.t0]
  · have h := abs_le.mp (ti _ ⟨ends,le_rfl⟩)
    linarith [dp.t1]

/-- every flag of a packet is deep in its slab -/
theorem packet_deep (r0 : 1024 ≤ q.r₀) (big : 1024*(q.P.K:ℝ) ≤ q.ρ) (d0 : 0 < δ) (d1 : δ < 1)
    {e : FHG.Flag} (he : e ∈ a.packet p δ j) :
    1024 ≤ e.r ∧ a.Deep p δ j e.x (16*e.r) := by
  have k256 := p.grid.big
  have piece (m : Index) (hm : m ∈ solid) {x : V3} {u : ℝ}
      (hu : 0 ≤ u) (h : ((p.board δ j).piece m).gdeep x u) : a.Deep p δ j x u :=
    a.deep_of p hu (h.trans (solid_sub _ hm))
  rcases p.mem_bundle.mp he with he|he
  · obtain ⟨n,hg,_,en⟩ := p.event_some he
    have m : e ∈ a.R := en ▸ List.get_mem _ n
    have ch := (p.extra (by linarith) d0 d1 j e he).2.2
    have rad := p.tests.radius e m
    have k0 : (0:ℝ) < q.P.K := by linarith
    have r1 : 1024 ≤ e.r := by
      have := lt_of_le_of_lt big rad.2
      rw [mul_comm] at this
      exact (lt_of_mul_lt_mul_left this k0.le).le
    refine ⟨r1,piece corners corner_mem (by linarith) (fun z hz => ch.depth ?_)⟩
    refine RiskF.spot_mono ?_ hz
    have := ch.lo
    nlinarith
  · have lane : e ∈ p.lanes δ (a.state.batch p δ) j (p.idx δ e) := bin_mem.mpr ⟨he,rfl⟩
    obtain ⟨hb,fit,sl,_⟩ := p.mem_lane.mp lane
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hb
    have r1 : 1024 ≤ (routed q.L q.J p.A δ f).r := r0.trans (a.ok.scale f hf).1
    unfold Pick.fits at fit
    rw [sl] at fit
    exact ⟨r1,piece _ (address_mem ..) (by linarith) fit⟩

section
variable (hd : 2 ≤ q.L) (r0 : 1024 ≤ q.r₀) (big : 1024*(q.P.K:ℝ) ≤ q.ρ) (d0 : 0 < δ) (d1 : δ < 1)
  {N : List Timed} {i k : PA.KT q.L}
  (m : NodesMatch q.L (p.A.1,p.A.2.1) (p.board δ j).slab (a.slabGraph p δ) N)
  (s : Sorted q.L (p.A.1,p.A.2.1) N L Ls Lr)
  (r : run (slabT q.L N L) (canonicalWord i) = some (canonicalWord k))
include hd r0 big d0 d1 m s r

/-- **Matching of one test of the packet.** -/
theorem test_match {e : FHG.Flag} (he : e ∈ a.packet p δ j) :
    e.probR q.P ⊤ (slabRec (p.A.1,p.A.2.1) (a.slabGraph p δ) i (slabT q.L N L)) =
      e.prob P84T.actual q.P ⊤ ⟨(p.board δ j).slab,wall q.L (p.A.1,p.A.2.1) i k Ls,
        a.slabGraph p δ,pack (fill q.L (p.A.1,p.A.2.1) Lr),false⟩ := by
  obtain ⟨r1,dp⟩ := a.packet_deep p r0 big d0 d1 he
  exact P84T.same_test (by linarith) fun R u =>
    slab_match hd rfl m s r (a.read_within p r1 dp u)

/-- **Matching of all tests of the slab.** -/
theorem packet_match (hj : j ∈ p.marks δ) :
    a.slabTest p δ j i (slabT q.L N L) =
      expW (-(q.Λ*FHG.nFull (p.board δ j).slab (a.slabGraph p δ))) *
      ((a.packet p δ j).map fun e => e.prob P84T.actual q.P ⊤ ⟨(p.board δ j).slab,
        wall q.L (p.A.1,p.A.2.1) i k Ls,a.slabGraph p δ,
        pack (fill q.L (p.A.1,p.A.2.1) Lr),false⟩).prod := by
  rw [a.slab_marked p hj]
  congr 2
  exact List.map_congr_left fun e he => a.test_match p hd r0 big d0 d1 m s r he
end

/-- the nodes of the slab graph, without any condition on the potential -/
theorem slab_nodes_match (hj : j < q.J/q.L) (d0 : 0 < δ) (d1 : δ < 1) (sf : Safe a.G δ) :
    NodesMatch q.L (p.A.1,p.A.2.1) (p.board δ j).slab (a.slabGraph p δ)
      (P84L.slabNodes a p δ j) := by
  have L128 := p.grid.Lpos
  obtain ⟨t0,t1⟩ := a.board_time p δ j
  obtain ⟨s0,s1⟩ := a.slab_span p (δ:=δ) hj
  have L0 : 0 < q.L := by omega
  have safe : ∀ v (k : ℤ), (a.G.node v).time+k ≠ seamAt p.A.2.2 q.L δ j := by
    intro v k e
    refine sf v (P84A.level p.A.2.2 q.L j-k) ?_
    unfold seamAt P84A.offset at e
    push_cast; linarith
  have sl : P84L.Slab q.L q.J a.G (p.A.1,p.A.2.1) p.A.2.2 δ (seamAt p.A.2.2 q.L δ j)
      (seamAt p.A.2.2 q.L δ (j+1)) (p.board δ j).slab :=
    ⟨L0,p.grid.Jpos,rfl,t0,t1,s0,s1,safe⟩
  have cov := (a.slab_window p.A δ).1.cover (p.inner hj d0 d1)
  exact P84L.nodes_match sl cov q.Λ

/-- **`Matched`**, the form used by P84L_. -/
theorem matched (rk : FH.T.pull q.rk = P84T.actual) (r0 : 1024 ≤ q.r₀)
    (big : 1024*(q.P.K:ℝ) ≤ q.ρ) (d0 : 0 < δ) (d1 : δ < 1) (sf : Safe a.G δ)
    (hj : j ∈ p.marks δ) : P84L.Matched a p δ j := by
  have L128 := p.grid.Lpos
  have m := a.slab_nodes_match p (p.grid.marked_lt hj) d0 d1 sf
  intro i k
  refine ⟨ENNReal.ofReal_ne_top,fun {L Ls Lr} s rg r => ?_⟩
  have up : P84A.offset (P84A.level p.A.2.2 q.L j+q.L) δ = seamAt p.A.2.2 q.L δ (j+1) := by
    unfold seamAt P84A.level
    congr 1
    push_cast; ring
  rw [up] at rg
  have tm : ∀ y ∈ slabT q.L (P84L.slabNodes a p δ j) L,
      seamAt p.A.2.2 q.L δ j < y.t ∧ y.t < seamAt p.A.2.2 q.L δ (j+1) := by
    intro y hy
    rcases List.mem_append.mp ((chron_perm _).mem_iff.mp hy) with h|h
    · unfold P84L.slabNodes between FH.DT.Temporal.before FH.DT.Temporal.after at h
      simp only [List.mem_filter,decide_eq_true_eq] at h
      exact ⟨h.2,h.1.2⟩
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      exact rg z hz
  unfold P84A.spanLoad P84L.tests
  rw [Nat.Ico_succ_singleton,Finset.prod_singleton,between_self tm,
    start_word i fun y hy => (tm y hy).1,rk]
  exact (a.packet_match p (by omega) r0 big d0 d1 m s r hj).le
end Stage

/-- **All packets of all marked slabs.** -/
theorem matching : P84L.Matching := fun _ _ a p _ _ rk _ d0 d1 sf r0 big hj =>
  a.matched p rk r0 big d0 d1 sf hj

#print axioms slab_match
#print axioms Stage.test_match
#print axioms Stage.packet_match
#print axioms matching
end FH.P84R
