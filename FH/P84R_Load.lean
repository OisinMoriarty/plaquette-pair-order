/-
The tests of the slabs dominate the old tests on every opened path: the field `load` of
`Stage.Local` for the graph and the tests of P84R_SlabDef.
-/
import FH.P84R_SlabRead
import FH.P84R_SlabMeas
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FHG.Anchor (Inner)
open P84T (Sparse Window relabel Tracks Wide Labels Reads Sized)
open FH.P84A (canonicalWord seamAt seamBox between opening shiftT spaceT clockT Offset)
attribute [local irreducible] FHG.cps
variable {ℓ j r : ℕ} {q : World} {δ : ℝ} {x : V3}

theorem set_point {Q : Box} {z : Site} {t : ℝ} (hz : z ∈ Q.sites) (ht : Q.t0 ≤ t ∧ t ≤ Q.t1) :
    ((z.1:ℝ),(z.2:ℝ),t) ∈ Q.set := by
  obtain ⟨u,v⟩ := HX.Cu.mem_s.mp hz
  have a : (z.1:ℝ)+1 ≤ Q.x1+Q.L1 := by exact_mod_cast (show z.1+1 ≤ Q.x1+Q.L1 by omega)
  have b : (z.2:ℝ)+1 ≤ Q.x2+Q.L2 := by exact_mod_cast (show z.2+1 ≤ Q.x2+Q.L2 by omega)
  have a' : (Q.x1:ℝ) ≤ z.1 := by exact_mod_cast u.1
  have b' : (Q.x2:ℝ) ≤ z.2 := by exact_mod_cast v.1
  exact ⟨by dsimp only; linarith,by dsimp only; linarith,by dsimp only; linarith,
    by dsimp only; linarith,ht.1,ht.2⟩

theorem relabel_rec {d : ℕ} (c : Site) (G : FHG.Graph) (t : ℝ) (m : PA.KT d) (l : List Timed)
    (Q : Box) : slabRec c (relabel t G) m l Q = slabRec c G m l Q := by
  unfold slabRec
  rw [P84T.relabel_caps]

theorem path_lift {d J : ℕ} (G : FHG.Graph) (i : PA.KT d) (l : List HX.Cu.Ev) :
    (P84T.path d J G i l).lift = FHG.liftH d J (FHG.perW i) (P84A.base G l) := by
  have h := P84A.rec_lift d J G i (P84T.pack l).2.1 (P84T.pack l).2.2
  rwa [← P84T.path_lst,show HX.Cu.lst (P84T.pack l).2.1 (P84T.pack l).2.2 = l from
    P84T.unroll_pack l] at h

theorem path_halves {d J : ℕ} (G : FHG.Graph) (i : PA.KT d) (l : List HX.Cu.Ev) (R : Box) :
    FHG.halves R (P84T.path d J G i l).liftFl = P84A.halvesT d J R l := by
  have h := P84A.rec_halves d J G i (P84T.pack l).2.1 (P84T.pack l).2.2 R
  rwa [← P84T.path_lst,show HX.Cu.lst (P84T.pack l).2.1 (P84T.pack l).2.2 = l from
    P84T.unroll_pack l] at h

theorem solid_sub {L ℓ : ℕ} (v : Board L ℓ) {m : Index} (hm : m ∈ solid) :
    (v.piece m).gset ⊆ v.slab.gset := by
  rw [v.solid_box hm]
  obtain ⟨m1,m2,m3⟩ := m
  simp only [solid,largeAxes,Finset.mem_product,Finset.mem_insert,Finset.mem_singleton] at hm
  have h := v.room
  have h' : 2*(ℓ:ℝ) ≤ L := by exact_mod_cast h
  have l0 : (0:ℝ) ≤ ℓ := Nat.cast_nonneg _
  intro x hx
  simp only [Box.gset,cube,Box.t1,Set.mem_setOf_eq,Board.site,Board.atTime,axisZ,axisR,Board.slab]
    at hx ⊢
  obtain ⟨h1|h1,h2|h2,h3|h3⟩ := hm <;> subst h1 <;> subst h2 <;> subst h3 <;>
    norm_num at hx <;> refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith [hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2.1,hx.2.2.2.2.2]

namespace Stage
variable (a : Stage q) (p : Pick q.P q.L q.J ℓ q.ρ a.R)

theorem board_time (δ : ℝ) (r : ℕ) : (p.board δ r).slab.t0 = seamAt p.A.2.2 q.L δ r ∧
    (p.board δ r).slab.t1 = seamAt p.A.2.2 q.L δ (r+1) := by
  constructor
  · change (p.A.2.2:ℝ)+δ+r*(q.L:ℝ) = _
    unfold seamAt P84A.offset P84A.level
    push_cast; ring
  · change (p.A.2.2:ℝ)+δ+r*(q.L:ℝ)+q.L = _
    unfold seamAt P84A.offset P84A.level
    push_cast; ring

/-- the ball reserved by a flag, in coordinates -/
structure Deep (p : Pick q.P q.L q.J ℓ q.ρ a.R) (δ : ℝ) (r : ℕ) (x : V3) (u : ℝ) : Prop where
  x0 : (p.A.1:ℝ)-1/2+u ≤ x.1
  x1 : x.1+u ≤ p.A.1+q.L-1/2
  y0 : (p.A.2.1:ℝ)-1/2+u ≤ x.2.1
  y1 : x.2.1+u ≤ p.A.2.1+q.L-1/2
  t0 : seamAt p.A.2.2 q.L δ r+u ≤ x.2.2
  t1 : x.2.2+u ≤ seamAt p.A.2.2 q.L δ (r+1)

theorem deep_of {u : ℝ} (hu : 0 ≤ u) (h : (p.board δ r).slab.gdeep x u) : a.Deep p δ r x u := by
  have lo := h (show (x.1-u,x.2.1-u,x.2.2-u) ∈ Q3 x u by
    simp only [Q3,Set.mem_setOf_eq,sub_sub_cancel_left,abs_neg,abs_of_nonneg hu,le_refl,and_self])
  have hi := h (show (x.1+u,x.2.1+u,x.2.2+u) ∈ Q3 x u by
    simp only [Q3,Set.mem_setOf_eq,add_sub_cancel_left,abs_of_nonneg hu,le_refl,and_self])
  obtain ⟨e0,e1⟩ := a.board_time p δ r
  obtain ⟨l1,_,l3,_,l5,_⟩ := lo
  obtain ⟨_,k2,_,k4,_,k6⟩ := hi
  rw [e0] at l5
  rw [e1] at k6
  change (p.A.1:ℝ)-1/2 ≤ x.1-u at l1
  change x.1+u ≤ (p.A.1:ℝ)+(q.L:ℕ)-1/2 at k2
  change (p.A.2.1:ℝ)-1/2 ≤ x.2.1-u at l3
  change x.2.1+u ≤ (p.A.2.1:ℝ)+(q.L:ℕ)-1/2 at k4
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem slab_span (hr : r < q.J/q.L) : originTime p.A δ ≤ seamAt p.A.2.2 q.L δ r ∧
    seamAt p.A.2.2 q.L δ (r+1) ≤ originTime p.A δ+q.J := by
  have e (r : ℕ) : seamAt p.A.2.2 q.L δ r = originTime p.A δ+r*q.L := by
    unfold seamAt P84A.offset P84A.level originTime
    push_cast
    ring
  have c : ((r+1:ℕ):ℝ)*q.L ≤ q.J := by
    exact_mod_cast (Nat.mul_le_mul_right q.L hr).trans_eq p.grid.cyc
  rw [e,e]
  exact ⟨by have : 0 ≤ (r:ℝ)*q.L := by positivity
            linarith,by linarith⟩

/-- the flag of a relocated original flag is read in its slab -/
theorem flag_read (r : ℕ) (hr : r < q.J/q.L) (d0 : 0 < δ) (d1 : δ < 1) {e : FHG.Flag}
    (s : Sized q.L q.J e) (o : Offset)
    (dp : a.Deep p δ r (P84T.moved q.L q.J o e).x (16*e.r))
    {l : List HX.Cu.Ev} {i j : PA.KT q.L}
    (g : P84A.Regular q.L q.J (P84A.base a.G l))
    (x : P84A.Indexed q.L q.J (seamBox p.A.2.2 δ) (P84A.base a.G l) i j) :
    P84T.probe a.A a.N q.P ⊤ e (P84T.path q.L q.J a.G i l) =
      (P84T.moved q.L q.J o e).probR q.P ⊤ (slabRec (p.A.1,p.A.2.1) (a.slabGraph p δ)
        (PA.res q.L (wordAt (canonicalWord j)
          (opening q.L q.J (seamBox p.A.2.2 δ) (P84A.base a.G l)) (seamAt p.A.2.2 q.L δ r)))
        (between (seamAt p.A.2.2 q.L δ r) (seamAt p.A.2.2 q.L δ (r+1))
          (opening q.L q.J (seamBox p.A.2.2 δ) (P84A.base a.G l)))) := by
  have r0 := s.lo
  have L128 := p.grid.Lpos
  have pl := P84A.seam_place (δ:=δ) (by omega : 8 ≤ q.L) p.grid.jge p.inside.2.2.1 p.inside.2.2.2 d0 d1
  obtain ⟨sp0,sp1⟩ := a.slab_span p (δ:=δ) hr
  obtain ⟨win,tr⟩ := a.slab_window p.A δ
  symm
  refine P84T.flag (a:=spaceT q.L o) (j:=clockT q.J o) (by linarith) fun R u => ?_
  have inn := u.inner s.lo s.dom s.hi s.per
  have cl : (shiftT q.L q.J o R).set ⊆ Q3 (P84T.moved q.L q.J o e).x (2*e.r) := by
    have := (u.moved (d:=q.L) (J:=q.J) o).close (by exact s.lo)
    exact this
  have pt {z : Site} {t : ℝ} (hz : z ∈ (shiftT q.L q.J o R).sites)
      (ht : (shiftT q.L q.J o R).t0 ≤ t ∧ t ≤ (shiftT q.L q.J o R).t1) := cl (set_point hz ht)
  have ends := (RiskF.ends (shiftT q.L q.J o R)).le
  have wit : P84A.shiftT q.L q.J o R = shiftT q.L q.J o R := rfl
  have w : Within q.L (p.A.1,p.A.2.1) (seamAt p.A.2.2 q.L δ r) (seamAt p.A.2.2 q.L δ (r+1))
      (shiftT q.L q.J o R) := by
    have ti (t : ℝ) (ht : (shiftT q.L q.J o R).t0 ≤ t ∧ t ≤ (shiftT q.L q.J o R).t1) :
        |t-(P84T.moved q.L q.J o e).x.2.2| ≤ 2*e.r := by
      have m : (((shiftT q.L q.J o R).x1:ℝ)-1/2,((shiftT q.L q.J o R).x2:ℝ)-1/2,t) ∈
          (shiftT q.L q.J o R).set :=
        ⟨le_rfl,by dsimp only; linarith [Nat.cast_nonneg (α:=ℝ) (shiftT q.L q.J o R).L1],le_rfl,
          by dsimp only; linarith [Nat.cast_nonneg (α:=ℝ) (shiftT q.L q.J o R).L2],ht.1,ht.2⟩
      exact (cl m).2.2
    refine ⟨fun z hz => ?_,?_,?_⟩
    · obtain ⟨h1,h2,_⟩ := pt hz ⟨le_rfl,ends⟩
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
  have inn' : Inner q.L q.J (shiftT q.L q.J o R) := by
    intro v hv
    refine p.inner hr d0 d1 v ⟨?_,?_,?_⟩
    · have h := w.site _ hv.1
      dsimp only at h
      refine HX.Cu.mem_s.mpr ?_
      change (p.A.1 ≤ v.site.1 ∧ v.site.1 < p.A.1+(q.L:ℕ)) ∧
        p.A.2.1 ≤ v.site.2 ∧ v.site.2 < p.A.2.1+(q.L:ℕ)
      omega
    · rw [(a.board_time p δ r).1]; exact w.lo.trans hv.2.1
    · rw [(a.board_time p δ r).2]; exact hv.2.2.trans w.hi
  obtain ⟨c1,l1⟩ := s.fits a.A a.N u
  have lab : Labels a.A (a.slabWindow p.A δ) a.N (P84T.shifted q.L q.J o R) := by
    refine tr.labels fun z hz y hy => ?_
    have k := RiskF.spot_add hy (cl hz) (le_refl (8+2*e.r))
    obtain ⟨h1,h2,h3⟩ := k
    rw [abs_le] at h1 h2 h3
    have x0 := dp.x0; have x1 := dp.x1; have y0 := dp.y0; have y1 := dp.y1
    have t0 := dp.t0; have t1 := dp.t1
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> (try unfold xbase) <;> (try unfold ybase) <;> linarith
  have same {t : ℝ} (ht : R.t0 ≤ t ∧ t ≤ R.t1) :=
    slab_same (o:=o) pl g x inn w sp0 sp1 ht
  have hv := slab_half_perm (o:=o) (by omega : 2 ≤ q.L) p.grid.Jpos inn w (seamBox p.A.2.2 δ)
    sp0 sp1 (P84T.based a.A) g
  have e0 := (RiskF.ends R).le
  have hi : (shiftT q.L q.J o R).t1 = R.t1+clockT q.J o := P84A.shift_hi _ _ _
  unfold slabGraph
  rw [relabel_rec]
  refine (l1.pairs (k:=o) lab c1 (win.cover inn')).record ?_ ?_ ?_
  · rw [path_lift]
    exact same ⟨le_rfl,e0⟩
  · rw [path_lift]
    have h := same (t:=R.t1) ⟨e0,le_rfl⟩
    rw [← hi] at h
    exact h
  · rw [path_halves]
    exact hv

/-- an edge of the graph of the state is full in at most one slab -/
theorem full_sum (δ : ℝ) :
    ∑ r ∈ Finset.range (q.J/q.L), FHG.nFull (p.board δ r).slab (a.slabGraph p δ) ≤ a.G.E := by
  let W := a.slabWindow p.A δ
  let F (r : ℕ) : Finset (Fin W.size) := Finset.univ.filter fun i =>
    FHG.Full (p.board δ r).slab (P84T.Cut.localG a.A W) i
  have scope {r : ℕ} (hr : r < q.J/q.L) {i : Fin W.size} (h : i ∈ F r) :
      P84T.Scope a.A (chartSet q.L q.J p.A δ) (W.src i) ∧
        (originTime p.A δ+r*q.L < (a.A.endAt (W.src i).2 (W.src i).1 false).time ∧
          (a.A.endAt (W.src i).2 (W.src i).1 false).time < originTime p.A δ+r*q.L+q.L) := by
    have f := (Finset.mem_filter.mp h).2.1
    have e : (P84T.Cut.localG a.A W).node ((P84T.Cut.localG a.A W).edge i).tl =
        a.A.endAt (W.src i).2 (W.src i).1 false := a.A.tip_eq W i false
    rw [e] at f
    obtain ⟨u,v⟩ := HX.Cu.mem_s.mp f.1
    change p.A.1 ≤ _ ∧ _ < p.A.1+(q.L:ℕ) at u
    change p.A.2.1 ≤ _ ∧ _ < p.A.2.1+(q.L:ℕ) at v
    have t := f.2
    have e0 (r : ℕ) : seamAt p.A.2.2 q.L δ r = originTime p.A δ+r*q.L := by
      unfold seamAt P84A.offset P84A.level originTime
      push_cast
      ring
    rw [(a.board_time p δ r).1,(a.board_time p δ r).2] at t
    obtain ⟨s0,s1⟩ := a.slab_span p (δ:=δ) hr
    have c1 : (p.A.1:ℝ) ≤ (a.A.endAt (W.src i).2 (W.src i).1 false).site.1 := by exact_mod_cast u.1
    have c2 : ((a.A.endAt (W.src i).2 (W.src i).1 false).site.1:ℝ)+1 ≤ p.A.1+(q.L:ℕ) := by
      exact_mod_cast (Int.add_one_le_iff.mpr u.2)
    have c3 : (p.A.2.1:ℝ) ≤ (a.A.endAt (W.src i).2 (W.src i).1 false).site.2 := by exact_mod_cast v.1
    have c4 : ((a.A.endAt (W.src i).2 (W.src i).1 false).site.2:ℝ)+1 ≤ p.A.2.1+(q.L:ℕ) := by
      exact_mod_cast (Int.add_one_le_iff.mpr v.2)
    refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩,?_⟩
    · change xbase p.A ≤ ((_:ℤ):ℝ); unfold xbase; linarith
    · change ((_:ℤ):ℝ) < _; unfold xbase; linarith
    · change ybase p.A ≤ ((_:ℤ):ℝ); unfold ybase; linarith
    · change ((_:ℤ):ℝ) < _; unfold ybase; linarith
    · exact s0.trans t.1.le
    · exact t.2.trans_le s1
    · rw [e0,e0] at t
      have := t.2
      push_cast at this
      exact ⟨t.1,by linarith⟩
  have card : ∑ r ∈ Finset.range (q.J/q.L), FHG.nFull (p.board δ r).slab (a.slabGraph p δ) =
      ((Finset.range (q.J/q.L)).sigma F).card := (Finset.card_sigma _ _).symm
  rw [card]
  have h := Finset.card_le_card_of_injOn (s:=(Finset.range (q.J/q.L)).sigma F)
    (t:=(Finset.univ : Finset (Fin a.G.E))) (fun x => (W.src x.2).2) (fun _ _ => Finset.mem_univ _) (by
      rintro ⟨r,i⟩ hx ⟨r',i'⟩ hy e
      obtain ⟨h1,h2⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hx)
      obtain ⟨k1,k2⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hy)
      obtain ⟨u,v⟩ := scope (Finset.mem_range.mp h1) h2
      obtain ⟨u',v'⟩ := scope (Finset.mem_range.mp k1) k2
      have s := (chart_sparse q.L q.J p.A δ).single u u' e
      have ii : i = i' := W.src.injective s
      subst ii
      have l : (0:ℝ) < q.L := by have := p.grid.Lpos; exact_mod_cast (show 0 < q.L by omega)
      have rr : r = r' := by
        obtain ⟨a0,a1⟩ := v
        obtain ⟨b0,b1⟩ := v'
        dsimp only at a0 a1 b0 b1
        have w1 : (r:ℝ)*q.L < (r'+1:ℕ)*q.L := by push_cast; linarith
        have w2 : (r':ℝ)*q.L < (r+1:ℕ)*q.L := by push_cast; linarith
        have w1 := lt_of_mul_lt_mul_right w1 l.le
        have w2 := lt_of_mul_lt_mul_right w2 l.le
        have : r < r'+1 := by exact_mod_cast w1
        have : r' < r+1 := by exact_mod_cast w2
        omega
      subst rr
      rfl)
  simpa using h

theorem marks_range (δ : ℝ) : p.marks δ ⊆ Finset.range (q.J/q.L) := by
  intro j h
  exact Finset.mem_range.mpr (p.grid.marked_lt h)

/-- the field `load` -/
theorem slab_load (t : a.state.Terminal) (hΛ : 0 ≤ q.Λ) (r0 : 1024 ≤ q.r₀) (top : 8*q.rm ≤ q.L)
    (big : 1024*(q.P.K:ℝ) ≤ q.ρ) (d0 : 0 < δ) (d1 : δ < 1)
    {l : List HX.Cu.Ev} {i j : PA.KT q.L}
    (g : P84A.Regular q.L q.J (P84A.base a.G l))
    (x : P84A.Indexed q.L q.J (seamBox p.A.2.2 δ) (P84A.base a.G l) i j) :
    expW (-(q.Λ*a.G.E)) *
        P84T.probes a.A a.N q.P ⊤ (a.Fl++a.R) (P84T.path q.L q.J a.G i l) ≤
      P84A.spanLoad (a.slabTest p δ) (seamAt p.A.2.2 q.L δ) 0 (q.J/q.L) (canonicalWord j)
        (opening q.L q.J (seamBox p.A.2.2 δ) (P84A.base a.G l)) := by
  have k256 := p.grid.big
  have J0 := p.grid.Jpos
  have L0 : 0 < q.L := by have := p.grid.Lpos; omega
  have piece (r : ℕ) (hr : r < q.J/q.L) (m : Index) (hm : m ∈ solid) {x : V3} {u : ℝ}
      (hu : 0 ≤ u) (h : ((p.board δ r).piece m).gdeep x u) : a.Deep p δ r x u := by
    exact a.deep_of p hu (h.trans (solid_sub _ hm))
  let f (r : ℕ) (e : FHG.Flag) := e.probR q.P ⊤ (slabRec (p.A.1,p.A.2.1) (a.slabGraph p δ)
        (PA.res q.L (wordAt (canonicalWord j)
          (opening q.L q.J (seamBox p.A.2.2 δ) (P84A.base a.G l)) (seamAt p.A.2.2 q.L δ r)))
        (between (seamAt p.A.2.2 q.L δ r) (seamAt p.A.2.2 q.L δ (r+1))
          (opening q.L q.J (seamBox p.A.2.2 δ) (P84A.base a.G l))))
  have pk := a.packet_le p t d0 d1 (P84T.path q.L q.J a.G i l) f (by
      intro r hr e he
      have rr := Finset.mem_range.mp (a.marks_range p δ hr)
      obtain ⟨n,hg,_,en⟩ := p.event_some he
      have m : e ∈ a.R := en ▸ List.get_mem _ n
      have ch := (p.extra (by linarith) d0 d1 r e he).2.2
      have rad := p.tests.radius e m
      have k0 : (0:ℝ) < q.P.K := by linarith
      have r1 : 1024 ≤ e.r := by
        have := lt_of_le_of_lt big rad.2
        rw [mul_comm] at this
        exact (lt_of_mul_lt_mul_left this k0.le).le
      have s : Sized q.L q.J e := by
        refine ⟨p.tests.dom e m,r1,?_,p.grid.jge⟩
        have := ch.lo
        have := p.grid.high
        nlinarith
      have o : P84T.moved q.L q.J 0 e = e := by
        have : P84T.moved q.L q.J 0 e = P84T.relocate 0 0 e := by simp [P84T.moved,P84T.space,P84T.clock]; rfl
        rw [this,P84T.relocate_zero]
      have dp : a.Deep p δ r (P84T.moved q.L q.J 0 e).x (16*e.r) := by
        rw [o]
        refine piece r rr corners corner_mem (by linarith) (fun z hz => ch.depth ?_)
        refine RiskF.spot_mono ?_ hz
        have := ch.lo
        nlinarith
      have h := a.flag_read p r rr d0 d1 s 0 dp g x
      rw [o] at h
      exact h.le) (by
      intro r hr e he hb
      have rr := Finset.mem_range.mp (a.marks_range p δ hr)
      have sc := a.ok.scale e he
      have s : Sized q.L q.J e := ⟨a.ok.dom e he,r0.trans sc.1,by linarith [sc.2],p.grid.jge⟩
      have lane : routed q.L q.J p.A δ e ∈ p.lanes δ (a.state.batch p δ) r
          (p.idx δ (routed q.L q.J p.A δ e)) := bin_mem.mpr ⟨hb,rfl⟩
      obtain ⟨_,fit,sl,_⟩ := p.mem_lane.mp lane
      unfold Pick.fits at fit
      rw [sl] at fit
      have dp : a.Deep p δ r (P84T.moved q.L q.J (route q.L q.J p.A δ e.x) e).x (16*e.r) :=
        piece r rr _ (address_mem ..) (by linarith [s.lo]) fit
      have h := a.flag_read p r rr d0 d1 s (route q.L q.J p.A δ e.x) dp g x
      exact h.le)
  unfold P84A.spanLoad slabTest
  rw [← Finset.range_eq_Ico,Finset.prod_mul_distrib]
  refine mul_le_mul' ?_ (pk.trans (le_of_eq ?_))
  · have sum := a.full_sum p δ
    have e : ∀ s : Finset ℕ, ∏ r ∈ s, expW (-(q.Λ*FHG.nFull (p.board δ r).slab (a.slabGraph p δ))) =
        expW (-(q.Λ*((∑ r ∈ s, FHG.nFull (p.board δ r).slab (a.slabGraph p δ) : ℕ):ℝ))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [expW_zero]
      | @insert b s hb ih =>
        rw [Finset.prod_insert hb,Finset.sum_insert hb,ih,expW_add]
        congr 1
        push_cast; ring
    rw [e]
    refine expW_le (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hΛ))
    exact_mod_cast sum
  · rw [Finset.prod_ite,Finset.prod_const_one,mul_one]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext r
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨a.marks_range p δ h,h⟩,fun h => h.2⟩

#print axioms flag_read
#print axioms full_sum
#print axioms slab_load
end Stage
end FH.P84R
