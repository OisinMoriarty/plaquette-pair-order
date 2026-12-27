/-
The nodes and markers of a cover graph inside a slab of the chart are those which
the opened torus has in this slab.
-/
import FH.P84L_Wall
import FH.P84T_Points
import FH.P84R_SlabDef
noncomputable section
namespace FH.P84L
open FH FHG FH.HX.Cu FH.DT Classical
open FH.R4 hiding Srt
open FH.P84A
open P84T (Fold Window image image_site image_time space clock relabel marks_nodes cover_nodes
  local_live based)
open P84T.Cut (localG)
open FHG.Anchor (Copy)
attribute [local irreducible] FHG.cps
variable {d J : ℕ} {G : FHG.Graph} {A : Fold d J G} {W : Window G} {Q : Box} {p : Site}
  {aT : ℤ} {δ S S' : ℝ}

/-- the slab in the period of the opened torus -/
structure Slab (d J : ℕ) (G : FHG.Graph) (p : Site) (aT : ℤ) (δ S S' : ℝ) (Q : Box) : Prop where
  hd : 0 < d
  hJ : 0 < J
  sites : Q.sites = bxS d p
  low : Q.t0 = S
  high : Q.t1 = S'
  lo : offset aT δ ≤ S
  hi : S' ≤ offset aT δ+J
  safe : ∀ v (k : ℤ), (G.node v).time+k ≠ S

theorem seen_node (c : A.Covers W Q) {n : Fin G.N} {k : Copy}
    (h : (image d J k (G.node n)).In Q) :
    ∃ v, (localG A W).node v = image d J k (G.node n) := by
  obtain ⟨e,he⟩ := A.live n
  have w : ∃ b, P84T.addr G e b = n := by
    rcases he with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨b,hb⟩ := w
  obtain ⟨i,hi⟩ := c (k,n) h e b hb
  refine ⟨(A.plan W).idx i b,?_⟩
  change (A.plan W).node ((A.plan W).point ((A.plan W).idx i b)) = _
  rw [(A.plan W).at_idx]
  have z : (A.plan W).addr i b = (k,n) := by
    change ((W.src i).1 + A.wind (W.src i).2 b,P84T.addr G (W.src i).2 b) = _
    rw [hi,hb,sub_add_cancel]
  rw [z]
  rfl

theorem node_eq (v : Fin (localG A W).N) : ∃ k n, (localG A W).node v = image d J k (G.node n) :=
  ⟨_,_,P84T.local_node A W v⟩

theorem mem_nodesIn {a : Timed} : a ∈ nodesIn Q G ↔
    ∃ v, (G.node v).In Q ∧ (G.node v).timed? = some a := by
  unfold nodesIn
  simp only [List.mem_filterMap,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]

theorem nodes_separate {G : FHG.Graph} (h : ∀ v v', v ≠ v' → (G.node v).isPhys = true →
    (G.node v').isPhys = true → (G.node v).site = (G.node v').site →
      (G.node v).time ≠ (G.node v').time) {l : List (Fin G.N)} (n : l.Nodup)
    {f : Timed → Timed} {s : Site → Site} {r : ℝ → ℝ}
    (hf : ∀ v ∈ l, ∀ a, (G.node v).timed? = some a →
      (f a).t = r a.t ∧ (f a).us.length ≤ 1 ∧ ∀ u ∈ (f a).us, u.x = s (G.node v).site)
    (inj : ∀ v ∈ l, ∀ w ∈ l, s (G.node v).site = s (G.node w).site →
      r (G.node v).time = r (G.node w).time →
        (G.node v).site = (G.node w).site ∧ (G.node v).time = (G.node w).time) :
    Separate ((l.filterMap fun v => (G.node v).timed?).map f) := by
  constructor
  · intro x a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,e⟩ := List.mem_filterMap.mp hb
    exact (List.length_filter_le _ _).trans (hf v hv b e).2.1
  · intro x
    refine List.pairwise_map.mpr (List.pairwise_filterMap.mpr ?_)
    refine List.Pairwise.imp_of_mem ?_ n
    intro v w hv hw ne a ha b hb
    rintro ⟨u,hu,ux⟩ ⟨u',hu',ux'⟩ t
    have i := physical_info ha
    have j := physical_info hb
    have ea := hf v hv a ha
    have eb := hf w hw b hb
    rw [ea.1,eb.1,← i.2.1,← j.2.1] at t
    have k := inj v hv w hw (by rw [← ea.2.2 u hu,← eb.2.2 u' hu',ux,ux']) t
    exact h v w ne i.1 j.1 k.1 k.2

theorem nodes_match (L : Slab d J G p aT δ S S' Q) (c : A.Covers W Q) (t : ℝ) :
    NodesMatch d p Q (relabel t (localG A W)) (between S S' (openNodes d J aT δ G)) := by
  have hd := L.hd
  have hJ := L.hJ
  have ok := A.graph_ok W c
  have mem {b : Timed} : b ∈ between S S' (openNodes d J aT δ G) ↔
      ∃ n a, (G.node n).timed? = some a ∧ b = alignTimed d J (seamBox aT δ) a ∧ S < b.t ∧ b.t < S' := by
    unfold between FH.DT.Temporal.before FH.DT.Temporal.after openNodes physical
    simp only [List.mem_filter,List.mem_map,List.mem_filterMap,List.mem_finRange,true_and,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨a,⟨n,h⟩,rfl⟩,x⟩,y⟩; exact ⟨n,a,h,rfl,y,x⟩
    · rintro ⟨n,a,h,rfl,y,x⟩; exact ⟨⟨⟨a,⟨n,h⟩,rfl⟩,x⟩,y⟩
  have al {n : Fin G.N} {a : Timed} (h : (G.node n).timed? = some a) :
      (alignTimed d J (seamBox aT δ) a).t = cycleTime J (offset aT δ) a.t ∧
      (alignTimed d J (seamBox aT δ) a).us.length ≤ 1 ∧
      ∀ u ∈ (alignTimed d J (seamBox aT δ) a).us, u.x = (G.node n).site := by
    have i := physical_info h
    obtain ⟨r,hr⟩ := i.2.2.2
    refine ⟨rfl,by simp [alignTimed,hr],fun u hu => ?_⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
    change readSite d (seamBox aT δ) w.x = _
    rw [seam_site hd,i.2.2.1 w hw]
    exact bx_red (A.dom n).1
  refine ⟨?_,?_,?_,?_⟩
  · have full : Separate (openNodes d J aT δ G) := by
      unfold openNodes physical
      refine nodes_separate (s:=id) (r:=cycleTime J (offset aT δ)) A.dist (List.nodup_finRange _)
        (fun v _ a h => al h) fun v _ w _ e f => ⟨e,?_⟩
      exact cycleTime_inj hJ _ (A.dom v).2 (A.dom w).2 f
    have sub : (between S S' (openNodes d J aT δ G)).Sublist (openNodes d J aT δ G) :=
      (List.filter_sublist).trans List.filter_sublist
    exact ⟨fun x a ha => full.one x a (sub.subset ha),fun x => (full.dst x).sublist sub⟩
  · intro b hb u hu
    obtain ⟨n,a,h,rfl,_⟩ := mem.mp hb
    rw [(al h).2.2 u hu]
    exact (A.dom n).1
  · intro b
    rw [mem_nodesIn]
    constructor
    · rintro ⟨v,hv,e⟩
      change ((localG A W).node v).In Q at hv
      change ((localG A W).node v).timed? = some b at e
      obtain ⟨k,n,w⟩ := node_eq (A:=A) (W:=W) v
      rw [w] at hv e
      obtain ⟨hs,h0,h1⟩ := hv
      rw [image_site,L.sites] at hs
      rw [image_time] at h0 h1
      rw [L.low] at h0
      rw [L.high] at h1
      cases g : G.node n with
      | station => rw [g] at e; simp [image,P84T.slide,FHG.Node.timed?] at e
      | phys x s r r' q j =>
        rw [g] at e hs h0 h1
        simp only [image,P84T.slide,FHG.Node.timed?,Option.some.injEq] at e
        simp only [FHG.Node.site,FHG.Node.time] at hs h0 h1
        have hn : (G.node n).timed? = some ⟨s,[⟨x,r,r'⟩],q != 0⟩ := by rw [g]; rfl
        have dm := A.dom n
        rw [g] at dm
        have tm : cycleTime J (offset aT δ) s = s+clock J k := by
          refine reduceTime_inj hJ (cycleTime_fits hJ _ dm.2)
            ⟨L.lo.trans_lt h0,h1.le.trans L.hi⟩ ?_
          rw [cycleTime_reduce hJ]
          refine ((reduceTime_iff hJ).mpr ⟨k.2.2,?_⟩).symm
          simp [clock]
        have st : lf d p (readSite d (seamBox aT δ) x) = x+space d k := by
          refine (lf_eq hd hs).mpr ?_
          rw [seam_site hd,red_red]
          exact (red_space d k x).symm
        refine ⟨_,mem.mpr ⟨n,_,hn,rfl,?_,?_⟩,?_⟩
        · change S < cycleTime J (offset aT δ) s; rw [tm]; exact h0
        · change cycleTime J (offset aT δ) s < S'; rw [tm]; exact h1
        · rw [← e]
          change _ = (⟨cycleTime J (offset aT δ) s,
            [⟨lf d p (readSite d (seamBox aT δ) x),r,r'⟩],q != 0⟩ : Timed)
          rw [tm,st]
    · rintro ⟨b',hb',rfl⟩
      obtain ⟨n,a,h,rfl,h0,h1⟩ := mem.mp hb'
      change S < cycleTime J (offset aT δ) a.t at h0
      change cycleTime J (offset aT δ) a.t < S' at h1
      obtain ⟨k,hk⟩ := cycleTime_translate hJ (offset aT δ) a.t
      cases g : G.node n with
      | station => rw [g] at h; simp [FHG.Node.timed?] at h
      | phys x s r r' q j =>
        rw [g,FHG.Node.timed?,Option.some.injEq] at h
        subst h
        dsimp only at hk h0 h1
        let y := lf d p (readSite d (seamBox aT δ) x)
        have hy : y ∈ bxS d p := lf_mem hd _
        have ry : redT d y = redT d x := by
          change redT d (lf d p _) = _
          rw [red_lf hd,seam_site hd,red_red]
        obtain ⟨c1,h1'⟩ : (d:ℤ) ∣ y.1-x.1 := Int.ModEq.dvd (congrArg Prod.fst ry).symm
        obtain ⟨c2,h2'⟩ : (d:ℤ) ∣ y.2-x.2 := Int.ModEq.dvd (congrArg Prod.snd ry).symm
        have sp : x+space d (c1,c2,k) = y := by
          refine Prod.ext ?_ ?_
          · change x.1+c1*d = y.1; linarith [mul_comm c1 (d:ℤ)]
          · change x.2+c2*d = y.2; linarith [mul_comm c2 (d:ℤ)]
        have tm : s+(clock J (c1,c2,k):ℝ) = cycleTime J (offset aT δ) s := by
          rw [hk]; simp [clock]
        have i : (image d J (c1,c2,k) (G.node n)).In Q := by
          refine ⟨?_,?_,?_⟩
          · rw [image_site,g,L.sites]; change x+_ ∈ _; rw [sp]; exact hy
          · rw [image_time,g,L.low]; change _ < s+_; rw [tm]; exact h0
          · rw [image_time,g,L.high]; change s+_ < _; rw [tm]; exact h1
        obtain ⟨v,hv⟩ := seen_node c i
        refine ⟨v,?_,?_⟩
        · change ((localG A W).node v).In Q; rw [hv]; exact i
        · change ((localG A W).node v).timed? = _
          rw [hv,g]
          simp only [image,P84T.slide,FHG.Node.timed?]
          rw [sp,tm]
          rfl
  · have h := nodes_separate (G:=relabel t (localG A W)) (f:=id) (s:=id) (r:=id) ok.toGraphOk.dist
      (l:=(List.finRange (relabel t (localG A W)).N).filter fun v =>
        decide (((relabel t (localG A W)).node v).In Q)) ((List.nodup_finRange _).filter _)
      (fun v _ a h => ⟨rfl,by
        obtain ⟨_,_,i,r,hr⟩ := physical_info h
        exact ⟨by simp [hr],i⟩⟩) fun _ _ _ _ e f => ⟨e,f⟩
    rwa [List.map_id] at h

theorem marks_match (L : Slab d J G p aT δ S S' Q) (c : A.Covers W Q) (t : ℝ)
    (win : ∀ x ∈ Q.sites, winS d x) (cov : ∀ s, S ≤ s → s < S' → covered J s)
    {X : Finset Cell} (i : Q.inside X) :
    MarksSame X (liftM d J G.marks) (relabel t (localG A W)).marks := by
  intro x s hx
  have h := i _ hx
  dsimp only at h
  have t0 := (cell_in.mp (L.low ▸ L.high ▸ h.2)).1
  have t1 := (cell_in.mp (L.low ▸ L.high ▸ h.2)).2
  have f0 := Int.floor_le s
  have f1 := Int.lt_floor_add_one s
  have s0 : S ≤ s := t0.trans f0
  have s1 : s < S' := f1.trans_le t1
  change _ ↔ (x,s) ∈ (localG A W).marks
  rw [cover_nodes (based A) A.live L.hd L.hJ (win x h.1) (cov s s0 s1),marks_nodes (local_live A W)]
  constructor
  · rintro ⟨v,k,e,f⟩
    have g : (image d J k (G.node v)).In Q := by
      refine ⟨by rw [e]; exact h.1,?_,by rw [f,L.high]; exact s1⟩
      rw [f,L.low]
      refine lt_of_le_of_ne s0 fun q => ?_
      rw [image_time,← q] at f
      exact L.safe v _ f
    obtain ⟨w,hw⟩ := seen_node c g
    exact ⟨w,by rw [hw]; exact e,by rw [hw]; exact f⟩
  · rintro ⟨w,e,f⟩
    obtain ⟨k,n,r⟩ := node_eq (A:=A) (W:=W) w
    exact ⟨n,k,by rw [← r]; exact e,by rw [← r]; exact f⟩

theorem no_source (h : ∀ v, (G.node v).src = 0) (t : ℝ) (Q : Box) :
    FHG.nSrc Q (relabel t (localG A W)) = 0 := by
  unfold FHG.nSrc
  rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  rintro v _ ⟨_,n⟩
  apply n
  change ((localG A W).node v).src = 0
  obtain ⟨k,n,r⟩ := node_eq (A:=A) (W:=W) v
  rw [r,← h n]
  cases G.node n <;> rfl

#print axioms nodes_match
#print axioms marks_match
#print axioms no_source
end FH.P84L
