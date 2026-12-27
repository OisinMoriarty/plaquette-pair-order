/-
Reading a cube of the chart in one slab of the opened path: the two words and the free
half-actions of the periodic path are those of `slabRec`, up to the period.
-/
import FH.P84R_SlabDef
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH FHG Classical
open FH.HX.Cu (Ev hv hv1 So')
open FH.R4 hiding Srt
open FH.DT (lf bxS lfE lf_eq mem_bxS lf_mem red_lf)
open FH.DT.Temporal (before after InRegion)
open FH.P84A
open FH.RiskH.Translate (move shift same)
attribute [local irreducible] FHG.cps
variable {d J : ℕ} {c : Site} {S S' δ : ℝ} {a : ℤ} {Q : Box} {G : FHG.Graph} {ℓ : List Ev}
  {i j : PA.KT d} {T l l' : List Timed} {y : Ev} {o : Offset}

/-- a box well inside a slab of the chart with corner c and times S to S' -/
structure Within (d : ℕ) (c : Site) (S S' : ℝ) (Q : Box) : Prop where
  site : ∀ x ∈ Q.sites, (c.1+1 ≤ x.1 ∧ x.1+1 < c.1+d) ∧ c.2+1 ≤ x.2 ∧ x.2+1 < c.2+d
  lo : S < Q.t0
  hi : Q.t1 < S'

theorem hv1_info (h : hv1 Q y ≠ []) : ∃ x b k m k' m', y.2 = .move x b k m k' m' ∧
    (Q.t0 < y.1 ∧ y.1 < Q.t1) ∧ (x ∈ Q.sites ∨ nbr x b ∈ Q.sites) := by
  obtain ⟨t,e⟩ := y
  cases e with
  | pin => exact absurd rfl h
  | move x b k m k' m' =>
    refine ⟨x,b,k,m,k',m',rfl,?_⟩
    by_cases u : Q.t0 < t ∧ t < Q.t1
    · refine ⟨u,?_⟩
      by_contra n
      push_neg at n
      exact h (by simp [hv1,n.1,n.2])
    · exact absurd (by simp only [hv1,if_neg u]) h

theorem Within.start (w : Within d c S S' Q) {x : Site} {b : Bool}
    (h : x ∈ Q.sites ∨ nbr x b ∈ Q.sites) : x ∈ bxS d c := by
  rw [mem_bxS]
  rcases h with h|h
  · have := w.site x h
    omega
  · have := w.site _ h
    cases b <;> simp only [nbr,if_true,if_false,Bool.false_eq_true] at this <;> omega

def chartEv (d J : ℕ) (s : ℝ) (c : Site) (y : Ev) : Ev := (cycleTime J s y.1,lfE d c y.2)

theorem moved_chart (hd : 0 < d) (hJ : 0 < J) (w : Within d c S S' Q) {s : ℝ}
    (lo : s ≤ S) (hi : S' ≤ s+J) (hy : 0 ≤ y.1 ∧ y.1 < J)
    (h : hv1 Q (moveEv d J o y) ≠ []) : moveEv d J o y = chartEv d J s c y := by
  obtain ⟨x,b,k,m,k',m',e,t,r⟩ := hv1_info h
  have time : cycleTime J s y.1 = y.1+o.2.2*J := by
    have u := cycleTime_unique (a:=s) (t:=y.1+o.2.2*J) hJ
      ⟨by have := t.1; change _ < y.1+o.2.2*J at this; linarith [w.lo],
        by have := t.2; change y.1+o.2.2*J < _ at this; linarith [w.hi]⟩
    rwa [reduceTime_add hJ,reduceTime_id hy] at u
  have st := w.start r
  obtain ⟨u,f⟩ := y
  refine Prod.ext time.symm ?_
  cases f with
  | pin => simp [moveEv,moveFree] at e
  | move z b1 k1 m1 k1' m1' =>
    simp only [moveEv,moveFree,FreeEvent.move.injEq] at e
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := e
    change FreeEvent.move _ _ _ _ _ _ = .move (lf d c z) _ _ _ _ _
    rw [(lf_eq hd st).mpr (red_displaced d z o).symm]

theorem one_hit {α β : Type} {L : List α} (n : L.Nodup) {f : α → List β} {i : α} (hi : i ∈ L)
    (h : ∀ o ∈ L, f o ≠ [] → o = i) : L.flatMap f = f i := by
  induction L with
  | nil => contradiction
  | cons b L ih =>
    obtain ⟨nb,nL⟩ := List.nodup_cons.mp n
    rw [List.flatMap_cons]
    by_cases e : b = i
    · subst e
      have z : L.flatMap f = [] := List.flatMap_eq_nil_iff.mpr fun o ho => by
        by_contra k
        exact nb ((h o (List.mem_cons_of_mem _ ho) k) ▸ ho)
      rw [z,List.append_nil]
    · have z : f b = [] := by
        by_contra k
        exact e (h b List.mem_cons_self k)
      rw [z,List.nil_append]
      exact ih nL ((List.mem_cons.mp hi).resolve_left (Ne.symm e))
        fun o ho => h o (List.mem_cons_of_mem _ ho)

theorem small_step {n r x : ℤ} (hn : 2 ≤ n) (hx : 0 ≤ x ∧ x ≤ n) (h : -n-1 ≤ x+r*n ∧ x+r*n < 2*n) :
    -2 ≤ r ∧ r ≤ 2 := by
  constructor
  · by_contra! k
    nlinarith [mul_le_mul_of_nonneg_right (show r ≤ -3 by omega) (show 0 ≤ n by omega)]
  · by_contra! k
    nlinarith [mul_le_mul_of_nonneg_right (show 3 ≤ r by omega) (show 0 ≤ n by omega)]

/-- one periodic orbit of a move, seen from a box R and from its copy in the chart -/
theorem tile_moved (hd : 2 ≤ d) (hJ : 0 < J) {R : Box} (inn : FHG.Anchor.Inner d J R)
    (w : Within d c S S' (shiftT d J o R)) {s : ℝ}
    (lo : s ≤ S) (hi : S' ≤ s+J) (hy : 0 ≤ y.1 ∧ y.1 < J)
    (ran : ∀ r ∈ y.2.units, (0 ≤ r.x.1 ∧ r.x.1 ≤ d) ∧ 0 ≤ r.x.2 ∧ r.x.2 ≤ d) :
    ((tile d J y).flatMap (hv1 R)).map (FH.RiskH.Translate.move (spaceT d o) (clockT J o)) =
      hv1 (shiftT d J o R) (chartEv d J s c y) := by
  have hd0 : 0 < d := by omega
  unfold tile
  rw [List.flatMap_map,List.map_flatMap]
  simp only [← move_hv1]
  have each (r) (h : hv1 (shiftT d J o R) (moveEv d J (r+o) y) ≠ []) :=
    moved_chart hd0 hJ w lo hi hy h
  by_cases n : hv1 (shiftT d J o R) (chartEv d J s c y) = []
  · rw [n]
    refine List.flatMap_eq_nil_iff.mpr fun r _ => ?_
    by_contra k
    exact k (by rw [each r k,n])
  obtain ⟨i,hi',ei⟩ : ∃ i ∈ cps 2, moveEv d J (i+o) y = chartEv d J s c y := by
    obtain ⟨k,hk⟩ : ∃ k : Offset, moveEv d J k y = chartEv d J s c y := by
      obtain ⟨q,hq⟩ := cycleTime_translate hJ s y.1
      obtain ⟨u,f⟩ := y
      have sp (z : Site) : ∃ k1 k2 : ℤ, displaced d (k1,k2,q) z = lf d c z := by
        have e := red_lf (p:=c) hd0 z
        have e1 := congrArg Prod.fst e
        have e2 := congrArg Prod.snd e
        obtain ⟨k1,h1⟩ := Int.ModEq.dvd (show z.1 ≡ (lf d c z).1 [ZMOD d] from e1.symm)
        obtain ⟨k2,h2⟩ := Int.ModEq.dvd (show z.2 ≡ (lf d c z).2 [ZMOD d] from e2.symm)
        exact ⟨k1,k2,Prod.ext (by simp only [displaced]; linarith) (by simp only [displaced]; linarith)⟩
      cases f with
      | pin z =>
        obtain ⟨k1,k2,e⟩ := sp z
        exact ⟨(k1,k2,q),Prod.ext hq.symm (by simp only [moveEv,moveFree,chartEv,lfE,e])⟩
      | move z =>
        obtain ⟨k1,k2,e⟩ := sp z
        exact ⟨(k1,k2,q),Prod.ext hq.symm (by simp only [moveEv,moveFree,chartEv,lfE,e])⟩
    refine ⟨k-o,?_,by rw [sub_add_cancel,hk]⟩
    have ne : hv1 R (moveEv d J (k-o) y) ≠ [] := by
      intro z
      have := move_hv1 d J o (k-o) R y
      rw [sub_add_cancel,hk,z] at this
      exact n this
    obtain ⟨x,b,_,_,_,_,e,t,r⟩ := hv1_info ne
    obtain ⟨u,f⟩ := y
    cases f with
    | pin => simp [moveEv,moveFree] at e
    | move z b1 k1 m1 k1' m1' =>
      simp only [moveEv,moveFree,FreeEvent.move.injEq] at e
      obtain ⟨ex,rfl,-⟩ := e
      have rz := ran ⟨z,k1,k1'⟩ List.mem_cons_self
      have dat : ((-(d:ℤ)-1 ≤ x.1 ∧ x.1 < 2*d) ∧ -(d:ℤ)-1 ≤ x.2 ∧ x.2 < 2*d) ∧
          -(J:ℝ) ≤ u+((k-o).2.2:ℝ)*J ∧ u+((k-o).2.2:ℝ)*J < 2*J := by
        rcases r with r|r
        · obtain ⟨p1,p2,p3⟩ := inner_data inn r t
          exact ⟨by omega,p3⟩
        · obtain ⟨p1,p2,p3⟩ := inner_data inn r t
          refine ⟨?_,p3⟩
          cases b1 <;> simp only [nbr,if_true,if_false,Bool.false_eq_true] at p1 p2 <;> omega
      subst ex
      have hd' : (2:ℤ) ≤ d := by exact_mod_cast hd
      have a1 := small_step hd' rz.1 dat.1.1
      have a2 := small_step hd' rz.2 dat.1.2
      have j0 : (0:ℝ) < J := by exact_mod_cast hJ
      have a3 : -2 ≤ (k-o).2.2 ∧ (k-o).2.2 ≤ 2 := by
        change 0 ≤ u ∧ u < J at hy
        constructor
        · by_contra! h
          have : ((k-o).2.2:ℝ) ≤ -3 := by exact_mod_cast (show (k-o).2.2 ≤ -3 by omega)
          nlinarith [mul_le_mul_of_nonneg_right this j0.le]
        · by_contra! h
          have : (3:ℝ) ≤ (k-o).2.2 := by exact_mod_cast (show 3 ≤ (k-o).2.2 by omega)
          nlinarith [mul_le_mul_of_nonneg_right this j0.le]
      exact (mem_cps (by norm_num)).mpr ⟨a1,a2,a3⟩
  rw [one_hit (i:=i) cps2_distinct hi' fun r _ h => add_right_cancel
    (move_offset_inj hd0 hJ y ((each r h).trans ei.symm)),ei]

theorem halves_chart (hd : 2 ≤ d) (hJ : 0 < J) {R : Box} (inn : FHG.Anchor.Inner d J R)
    (w : Within d c S S' (shiftT d J o R)) {s : ℝ}
    (lo : s ≤ S) (hi : S' ≤ s+J) (hy : ∀ y ∈ ℓ, 0 ≤ y.1 ∧ y.1 < J)
    (ran : ∀ y ∈ ℓ, ∀ r ∈ y.2.units, (0 ≤ r.x.1 ∧ r.x.1 ≤ d) ∧ 0 ≤ r.x.2 ∧ r.x.2 ≤ d) :
    ((halvesT d J R ℓ).map (FH.RiskH.Translate.move (spaceT d o) (clockT J o))).Perm
      (ℓ.flatMap fun y => hv1 (shiftT d J o R) (chartEv d J s c y)) := by
  refine (((expanded_tiles d J ℓ).flatMap_right (hv1 R)).map _).trans (List.Perm.of_eq ?_)
  rw [List.flatMap_assoc,List.map_flatMap]
  exact List.flatMap_congr fun y m => tile_moved hd hJ inn w lo hi (hy y m) (ran y m)

/-! ## The slab side -/

def slabHalf (d : ℕ) (c : Site) (S S' : ℝ) (Q : Box) (p : Timed) : List Action :=
  if S < p.t ∧ p.t < S' then (toEv d c p).toList.flatMap (hv1 Q) else []

theorem slab_halves (d : ℕ) (c : Site) (S S' : ℝ) (Q : Box) (l : List Timed) :
    hv Q (slabEv d c (between S S' l)) = l.flatMap (slabHalf d c S S' Q) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatMap_cons,← ih]
    unfold between before after slabEv hv slabHalf
    by_cases u : p.t < S' <;> by_cases v : S < p.t <;>
      simp only [List.filter_cons,u,v,decide_true,decide_false,if_true,if_false,and_true,
        and_false,and_self,List.filterMap_cons,List.nil_append,Bool.false_eq_true]
    cases toEv d c p <;> simp

theorem toEv_chart (hd : 2 ≤ d) (s : ℝ) (V : Box) (e : FreeEvent) (t : ℝ) (vt : V.t0 = s) :
    (toEv d c (alignTimed d J V (FH.HX.Cu.tmE (t,e)))).toList.flatMap (hv1 Q) =
      hv1 Q (chartEv d J s c (t,e)) := by
  have hd0 : 0 < d := by omega
  cases e with
  | pin => rfl
  | move x b k m k' m' =>
    have dir : decide (redT d (lf d (corner V) (nbr x b)) =
        redT d (nbr (lf d (corner V) x) true)) = b := by
      rw [red_lf hd0,red_nbr (red_lf hd0 x) true]
      cases b with
      | true => simp
      | false =>
        rw [decide_eq_false_iff_not]
        intro h
        have := congrArg Prod.fst h
        simp only [redT,nbr,if_true,if_false,Bool.false_eq_true] at this
        exact nbr_red hd x true (by simp only [redT,nbr,if_true]; rw [← this])
    have site : lf d c (lf d (corner V) x) = lf d c x :=
      (lf_eq hd0 (lf_mem hd0 x)).mpr (by rw [red_lf hd0,red_lf hd0])
    have ev : toEv d c (alignTimed d J V (FH.HX.Cu.tmE (t,.move x b k m k' m'))) =
        some (chartEv d J s c (t,.move x b k m k' m')) := by
      change some ((cycleTime J V.t0 t,FreeEvent.move (lf d c (lf d (corner V) x))
        (decide (redT d (lf d (corner V) (nbr x b)) = redT d (nbr (lf d (corner V) x) true)))
          k m k' m') : Ev) = _
      rw [dir,site,vt]
      rfl
    rw [ev]
    simp

/-- the free half-actions of a cube in one slab -/
theorem slab_half_perm (hd : 2 ≤ d) (hJ : 0 < J) {R : Box} (inn : FHG.Anchor.Inner d J R)
    (w : Within d c S S' (shiftT d J o R)) (V : Box) (lo : V.t0 ≤ S) (hi : S' ≤ V.t0+J) (gb : Based d J G) (g : P84A.Regular d J (base G ℓ)) :
    (hv (shiftT d J o R) (slabEv d c (between S S' (opening d J V (base G ℓ))))).Perm
      ((halvesT d J R ℓ).map (FH.RiskH.Translate.move (spaceT d o) (clockT J o))) := by
  have mem (y) (hy : y ∈ ℓ) : FH.HX.Cu.tmE y ∈ base G ℓ :=
    List.mem_append_right _ (List.mem_map_of_mem hy)
  refine List.Perm.trans ?_ (halves_chart hd hJ inn w lo hi (fun y m => g.time _ (mem y m))
    (fun y m => g.range _ (mem y m))).symm
  rw [slab_halves]
  refine ((chron_perm _).flatMap_right _).trans (List.Perm.of_eq ?_)
  rw [base,List.map_append,List.flatMap_append]
  have nodes : ((physical G).map (alignTimed d J V)).flatMap (slabHalf d c S S' (shiftT d J o R)) = [] := by
    refine List.flatMap_eq_nil_iff.mpr fun p hp => ?_
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    obtain ⟨r,e⟩ := (gb.info hz).2.2
    have n : toEv d c (alignTimed d J V z) = none := by
      unfold toEv alignTimed
      rw [e]
      rfl
    unfold slabHalf
    rw [n]
    split <;> rfl
  rw [nodes,List.nil_append,List.map_map,List.flatMap_map]
  refine List.flatMap_congr fun y _ => ?_
  obtain ⟨t,e⟩ := y
  have k := toEv_chart (c:=c) (J:=J) (Q:=shiftT d J o R) hd V.t0 V e t rfl
  change slabHalf d c S S' (shiftT d J o R) (alignTimed d J V (FH.HX.Cu.tmE (t,e))) = _
  unfold slabHalf
  split
  next => exact k
  next n =>
    symm
    by_contra h
    obtain ⟨_,_,_,_,_,_,_,u,_⟩ := hv1_info h
    exact n ⟨w.lo.trans u.1,u.2.trans w.hi⟩

/-! ## Words -/

theorem UV_time {x : Site} {p : Timed} {u : En} (h : u ∈ UV x p) : u.1 = p.t := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem split_lt {l : List En} (h : l.Pairwise fun u v => u.1 ≤ v.1) (s : ℝ) :
    l = l.filter (fun q => decide (q.1 < s)) ++ l.filter fun q => decide (s ≤ q.1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.1 h
    by_cases ha : a.1 < s
    · rw [List.filter_cons_of_pos (by simpa using ha),List.filter_cons_of_neg (by simpa using ha),
        List.cons_append,← ih h2]
    · have ge := not_lt.mp ha
      have e : l.filter (fun q => decide (q.1 < s)) = [] := List.filter_eq_nil_iff.mpr
        fun q hq => by simpa using ge.trans (h1 q hq)
      have f : l.filter (fun q => decide (s ≤ q.1)) = l := List.filter_eq_self.mpr
        fun q hq => by simpa using ge.trans (h1 q hq)
      rw [List.filter_cons_of_neg (by simpa using ha),List.filter_cons_of_pos (by simpa using ge),
        e,f,List.nil_append]

theorem slab_word {A : List Timed} (hd : 0 < d) (reg : InRegion (sites d) A)
    (s : So' Timed.t A) (r : run A (canonicalWord j) = some (canonicalWord j))
    {t : ℝ} (lo : S ≤ t) (hi : t < S') (x : Site) :
    slabWord (PA.res d (wordAt (canonicalWord j) A S)) (between S S' A) t x =
      wordAt (canonicalWord j) A t (redT d x) := by
  unfold slabWord
  set m := PA.res d (wordAt (canonicalWord j) A S)
  set z := redT d x
  have hz : z ∈ sites d := red_bx hd x
  have mz : canonicalWord m z = wordAt (canonicalWord j) A S z := by
    rw [canonical_on m hz]; exact per_res _ hz
  have tv (x : Site) : TV (between S S' A) x =
      ((TV A x).filter fun q => decide (q.1 < S')).filter fun q => decide (S < q.1) := by
    unfold between before after
    rw [TV_filter _ (fun u => decide (S < u)),TV_filter _ (fun u => decide (u < S'))]
  have srt (x : Site) : (TV A x).Pairwise fun u v => u.1 ≤ v.1 := by
    refine List.pairwise_flatMap.mpr ⟨fun a _ => List.pairwise_of_forall_mem_list
      fun u hu v hv => ?_,s.imp fun {a b} ab u hu v hv => ?_⟩
    · rw [UV_time hu,UV_time hv]
    · rw [UV_time hu,UV_time hv]; exact ab
  have cut (t : ℝ) (lo : S ≤ t) (hi : t < S') (x : Site) :
      beforeEn t (TV A x) = beforeEn S (TV A x) ++ beforeEn t (TV (between S S' A) x) := by
    have h := FH.HX.Cu.split_at Prod.fst ((srt x).filter fun q => decide (q.1 ≤ t)) S
    refine h.trans (congrArg₂ List.append ?_ ?_)
    · unfold beforeEn
      rw [List.filter_filter]
      refine List.filter_congr fun q _ => ?_
      by_cases u : q.1 ≤ S
      · simp [u,u.trans lo]
      · simp [u]
    · rw [tv]
      unfold beforeEn
      rw [List.filter_filter,List.filter_filter,List.filter_filter]
      refine List.filter_congr fun q _ => ?_
      by_cases u : q.1 ≤ t
      · simp [u,u.trans_lt hi]
      · simp [u]
  have start (x : Site) (hx : x ∈ sites d) :
      chain (beforeEn S (TV A x)) (canonicalWord j x) = some (canonicalWord m x) := by
    rw [before_word s r S x,canonical_on m hx]
    exact congrArg some (per_res _ hx).symm
  have step (x : Site) : ∃ v, chain (TV (between S S' A) x) (canonicalWord m x) = some v := by
    by_cases hx : x ∈ sites d
    · have h := (run_iff _ _ _).mp r x
      rw [FH.HX.Cu.split_at Prod.fst (srt x) S,chain_append] at h
      change (chain (beforeEn S (TV A x)) _).bind _ = _ at h
      rw [start x hx,Option.bind_some,split_lt ((srt x).filter _) S',chain_append] at h
      have e : ((TV A x).filter fun q => decide (S < q.1)).filter (fun q => decide (q.1 < S')) =
          TV (between S S' A) x := by
        rw [tv,List.filter_filter,List.filter_filter]
        exact List.filter_congr fun q _ => Bool.and_comm _ _
      rw [e] at h
      cases k : chain (TV (between S S' A) x) (canonicalWord m x) with
      | none => rw [k] at h; contradiction
      | some v => exact ⟨v,rfl⟩
    · have e : TV (between S S' A) x = [] := List.eq_nil_iff_forall_not_mem.mpr fun q hq => by
        obtain ⟨p,hp,u,hu,f,_⟩ := mem_TV.mp hq
        exact hx (f ▸ reg p (List.mem_filter.mp (List.mem_filter.mp hp).1).1 u hu)
      exact ⟨_,by rw [e]; rfl⟩
  choose v hv using step
  have so : So' Timed.t (between S S' A) := List.Pairwise.filter _ (List.Pairwise.filter _ s)
  have h1 := before_word so ((run_iff _ _ v).mpr hv) t z
  have h2 := before_word s r t z
  rw [cut t lo hi z,chain_append,start z hz,Option.bind_some,h1] at h2
  exact Option.some.inj h2

/-- The words of the periodic path on a box and of its slab on a copy. -/
theorem slab_same (p : Place d J (seamBox a δ)) (g : P84A.Regular d J T)
    (x : Indexed d J (seamBox a δ) T i j) {R : Box} (inn : FHG.Anchor.Inner d J R)
    (w : Within d c S S' (shiftT d J o R)) (lo : P84A.offset a δ ≤ S) (hi : S' ≤ P84A.offset a δ+J)
    {t : ℝ} (ht : R.t0 ≤ t ∧ t ≤ R.t1) :
    same R (spaceT d o) (wordAt (perW i) (liftH d J (perW i) T).acts t)
      (slabWord (PA.res d (wordAt (canonicalWord j) (opening d J (seamBox a δ) T) S))
        (between S S' (opening d J (seamBox a δ) T)) (t+clockT J o)) := by
  intro z hz
  have reg := opening_region p T
  have n0 : Nice ⟨perW j,opening d J (seamBox a δ) T⟩ := (g.opened p).nice (x.forward p g)
  have r1 := chain_canonical p.pos reg (x.forward p g)
  have n1 : Nice ⟨canonicalWord j,opening d J (seamBox a δ) T⟩ := (g.opened p).nice r1
  have t0 : S < t+clockT J o := w.lo.trans_le (add_le_add_right ht.1 _)
  have t1 : t+clockT J o < S' := by
    have h := w.hi
    rw [shiftT,shift_hi] at h
    exact (add_le_add_right ht.2 _).trans_lt h
  rw [slab_word p.pos reg (FH.HX.Cu.chron_so _) r1 t0.le t1,red_space,
    word_canonical n0 n1 _ (red_bx p.pos z),
    x.read_word p g (inner_win inn hz) (inner_covered p.hJ inn hz ht),seam_site p.pos]
  congr 1
  refine (seam_time p.hJ (δ:=δ) (a:=a) ⟨lo.trans_lt t0,t1.le.trans hi⟩).symm.trans ?_
  unfold readTime
  rw [reduce_clock p.hJ]

#print axioms slab_half_perm
#print axioms slab_word
#print axioms slab_same
end FH.P84R
