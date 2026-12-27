import FH.RF_Graph

/-
A probe with its boundary away from the cut sees the identical crossing edges at their original indices, regardless of the direction of nesting.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

def Protected (V R : Box) := ∀ v w : Node, v.In V → Close w v → (w.In R ↔ v.In R)

namespace Surgery
open Classical
variable (S : Surgery) {Q V : Box} {G : Graph} {rk : RankRule}
variable {R : Box}
theorem remote (p : Protected V R) (g : FH.GraphOk Q G)
    {e} (a : Crossing R G e) : ¬ (G.node (G.edge e).tl).In V ∧ ¬ (G.node (G.edge e).hd).In V :=
  ⟨fun x => a (p _ _ x (incident g e)).symm,fun y => a (p _ _ y (incident g e).symm)⟩

theorem remote_old (h : Valid S) (p : Protected S.V R) {e} (a : Crossing R S.G e) :
    ¬ Full S.V S.G e ∧ ¬ Crossing S.V S.G e := by
  obtain ⟨x,y⟩ := remote p h.host.toGraphOk a
  exact ⟨fun k => x k.1,fun k => k (iff_of_false x y)⟩

theorem remote_new (h : Valid S) (p : Protected S.V R) {e} (a : Crossing R S.graph (S.idx e)) :
    ¬ Full S.V S.G e ∧ ¬ Crossing S.V S.G e := by
  have m : ¬ Full S.V S.G e := by
    intro m
    apply a
    rw [at_idx,adj,if_pos m]
    rfl
  refine ⟨m,?_⟩
  intro c
  have n := remote p (S.graph_ok h).toGraphOk a
  rw [at_idx,adj,if_neg m] at n
  have o : (S.graph.node (S.fresh e)).In S.V := by
    rw [at_fresh,if_pos c];exact h.inside e c
  by_cases t : (S.G.node (S.G.edge e).tl).In S.V
  · exact n.1 (by simp only [endpoint,if_pos t,o])
  have b : (S.G.node (S.G.edge e).hd).In S.V := by unfold Crossing at c;tauto
  exact n.2 (by simp only [endpoint,if_pos b,o])

theorem cross (h : Valid S) (p : Protected S.V R) (e) :
    Crossing R S.graph (S.idx e) ↔ Crossing R S.G e := by
  constructor
  · intro a
    obtain ⟨k,c⟩ := S.remote_new h p a
    obtain ⟨x,y,-⟩ := S.fixed_point k c
    unfold Crossing at a
    rwa [x,y] at a
  intro a
  obtain ⟨k,c⟩ := S.remote_old h p a
  obtain ⟨x,y,-⟩ := S.fixed_point k c
  unfold Crossing
  rwa [x,y]

theorem ext_nx (R : Box) (v) : ¬ Crossing R S.graph (S.ext v) := by
  intro k
  apply k
  rw [at_ext]
  rfl

-- Elementary index identity, as in Ins_Join.
theorem finL (m n : ℕ) : List.finRange (m+n) =
    (List.finRange m).map (Fin.castAdd n) ++ (List.finRange n).map (Fin.natAdd m) := by
  rw [← List.ofFn_eq_map,← List.ofFn_eq_map]
  change List.ofFn (id : Fin (m+n) → Fin (m+n)) = _
  rw [List.ofFn_add]
  rfl

theorem e_list : List.finRange S.graph.E =
    (List.finRange S.G.E).map S.idx ++ (List.finRange S.N).map S.ext :=
  finL _ _

theorem v_list : List.finRange S.graph.N =
    (0:Fin S.N) :: ((List.finRange S.G.N).map S.old ++ (List.finRange S.G.E).map S.fresh) := by
  change List.finRange ((S.G.N+S.G.E)+1) = _
  rw [List.finRange_succ,finL,List.map_append,List.map_map,List.map_map]
  rfl

theorem cross_set (h : Valid S) (p : Protected S.V R) :
    (FH.W.toB S.G).crossing R = (FH.W.toB S.graph).crossing R := by
  ext i
  constructor
  · intro a
    have t : i < S.G.E := Finset.mem_range.mp (Finset.mem_filter.mp a).1
    exact (FH.W.cross_iff R S.graph (S.idx ⟨i,t⟩)).2
      ((S.cross h p _).2 ((FH.W.cross_iff R S.G ⟨i,t⟩).1 a))
  intro a
  have t : i < S.graph.E := Finset.mem_range.mp (Finset.mem_filter.mp a).1
  have q (j : Fin S.graph.E) (b : Crossing R S.graph j) : j.val ∈ (FH.W.toB S.G).crossing R := by
    rcases S.edges j with ⟨e,rfl⟩|⟨v,rfl⟩
    · exact (FH.W.cross_iff R S.G e).2 ((S.cross h p _).1 b)
    exact False.elim (S.ext_nx R v b)
  exact q ⟨i,t⟩ ((FH.W.cross_iff R S.graph ⟨i,t⟩).1 a)

#print axioms cross_set
#print axioms v_list
end Surgery
end FH.RiskF
end

/-
Canonical B.D3 ranking reads preserved crossing data. The entire list of proposed caps at a protected probe is unchanged, including its order.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.W
def LocalRK (rk : RankRule) :=
  ∀ R G H, FH.BR.SameCross R (toB G) (toB H) → ∀ e : Fin G.E, ∀ f : Fin H.E,
    e.val = f.val → rk R G e = rk R H f
theorem local_of {r : FH.B.RankRule} (h : FH.BR.RankLoc r) : LocalRK (rkF r) := by
  intro R G H a e f b
  rw [rkF,rkF,h R _ _ a,b]

namespace Surgery
open Classical
variable (S : Surgery) {Q V : Box} {G : Graph} {rk : RankRule}
variable {R : Box}

theorem unchangedB (h : Valid S) (p : Protected S.V R) {i}
    (hi : i ∈ (toB S.G).crossing R) :
    (∀ b, (toB S.graph).node ((toB S.graph).end_ i b) =
      (toB S.G).node ((toB S.G).end_ i b)) ∧
    (toB S.graph).ne i = (toB S.G).ne i ∧
    (toB S.graph).pe i = (toB S.G).pe i := by
  have t : i < S.G.E := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  let e : Fin S.G.E := ⟨i,t⟩
  obtain ⟨k,c⟩ := S.remote_old h p ((cross_iff R S.G e).1 hi)
  obtain ⟨x,y,n,z⟩ := S.fixed_point k c
  have g : i < S.graph.E := (S.idx e).2
  refine ⟨?_,?_,?_⟩
  · intro b
    cases b
    · exact (node_tl S.graph (S.idx e)).trans ((congrArg nB x).trans (node_tl S.G e).symm)
    exact (node_hd S.graph (S.idx e)).trans ((congrArg nB y).trans (node_hd S.G e).symm)
  · simp only [toB,dif_pos g,dif_pos t]
    exact n
  simp only [toB,dif_pos g,dif_pos t]
  exact z

theorem same_cross (h : Valid S) (p : Protected S.V R) :
    FH.BR.SameCross R (toB S.G) (toB S.graph) := by
  refine ⟨S.cross_set h p,?_,?_,?_,?_,?_⟩
  all_goals
    intro e he
    obtain ⟨x,y,z⟩ := S.unchangedB h p he
    simp only [FH.B.Graph.inner,FH.B.Graph.sne,FH.B.Graph.innerB,FH.B.Graph.Inner,
      FH.B.Graph.face,FH.B.Graph.outer,x,y,z] <;> split_ifs <;> rfl

theorem caps (h : Valid S) (p : Protected S.V R) (l : LocalRK S.rk) :
    capsOf S.rk R S.graph = capsOf S.rk R S.G := by
  have ex : ((List.finRange S.N).map S.ext).filter
      (fun e => decide (Crossing R S.graph e)) = [] := by
    refine List.filter_eq_nil_iff.2 fun i hi => ?_
    obtain ⟨v,-,rfl⟩ := List.mem_map.1 hi
    simp [S.ext_nx R v]
  have eq : ((List.finRange S.G.E).map S.idx).filter
      (fun e => decide (Crossing R S.graph e)) =
      ((List.finRange S.G.E).filter (fun e => decide (Crossing R S.G e))).map S.idx := by
    rw [List.filter_map]
    simp only [Function.comp_def,S.cross h p]
  rw [capsOf,capsOf,e_list,List.filter_append,ex,List.append_nil,eq,List.map_map]
  refine List.map_congr_left fun e he => ?_
  have r : Crossing R S.G e := of_decide_eq_true (List.mem_filter.1 he).2
  obtain ⟨k,c⟩ := S.remote_old h p r
  obtain ⟨x,y,n,z⟩ := S.fixed_point k c
  have f := l R _ _ (S.same_cross h p) e (S.idx e) rfl
  simp only [Function.comp_apply,capOf,x,y,n,z,f]

#print axioms caps
#print axioms local_of
end Surgery
end FH.RiskF
end

/-
Markers seen outside the replacement agree as ordered lists. Old markers are compared by index, with no use of permutation invariance of the potential.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

namespace Surgery
open Classical
variable (S : Surgery) {Q V : Box} {G : Graph} {rk : RankRule}

abbrev Pos := Site × ℝ
def pos (v : Node) : Pos := (v.site,v.time)
def stat (f : Pos → Bool) (v : Node) :=
  if v.isPhys then [] else [pos v].filter f
def st (G : Graph) (f : Pos → Bool) (i : Fin G.N) := stat f (G.node i)
def en (G : Graph) (f : Pos → Bool) (i : Fin G.E) :=
  [pos (G.node (G.edge i).tl),pos (G.node (G.edge i).hd)].filter f

theorem marks_eq (G : Graph) (f : Pos → Bool) :
    G.marks.filter f =
    (List.finRange G.N).flatMap (st G f) ++ (List.finRange G.E).flatMap (en G f) := by
  rw [Graph.marks,List.filter_append]
  congr 1
  · induction List.finRange G.N with
    | nil => rfl
    | cons v vs ih =>
      cases a : (G.node v).isPhys <;>
        simp only [st,stat,a,List.flatMap_cons, Bool.not_false,Bool.not_true,
          List.filter_cons_of_pos,List.filter_cons_of_neg,Bool.false_eq_true,
          not_false_eq_true,if_false,if_true,List.map_cons,List.nil_append] <;>
        first | exact ih | rw [← ih,← List.filter_append];rfl
  induction List.finRange G.E with
  | nil => rfl
  | cons e es ih => rw [List.flatMap_cons,List.flatMap_cons,List.filter_append,ih];rfl

theorem avoid (h : Valid S) {f : Pos → Bool} (z : f (pos S.sink) = false)
    (t : ∀ v : Node, v.In S.V → f (pos v) = false) :
    S.graph.marks.filter f = S.G.marks.filter f := by
  have n : stat f S.sink = [] := by simp [stat,z]
  have m (v) : st S.graph f (S.old v) = st S.G f v := by
    unfold st
    rw [at_old]
    split
    next a =>
      rw [n]
      simp [stat,t _ a]
    rfl
  have k (e) : st S.graph f (S.fresh e) = [] := by
    unfold st
    rw [at_fresh]
    split
    · rfl
    exact n
  have a (e v) : [pos (S.graph.node (S.endpoint e v))].filter f =
      [pos (S.G.node v)].filter f := by
    rw [endpoint]
    split
    next b =>
      rw [at_fresh]
      split
      next c => simp [t _ (h.inside e c),t _ b]
      simp [z,t _ b]
    next b => rw [at_old,if_neg b]
  have b (e) : en S.graph f (S.idx e) = en S.G f e := by
    unfold en
    rw [at_idx,adj]
    split
    next c =>
      simp only [pad,at0,List.filter_cons,z,t _ c.1,t _ c.2,if_false,
        Bool.false_eq_true,List.filter_nil]
    change ([_] ++ [_]).filter f = ([_] ++ [_]).filter f
    rw [List.filter_append,List.filter_append,a,a]
  have c (v) : en S.graph f (S.ext v) = [] := by
    simp [en,pad,z]
  have sn : st S.graph f (0:Fin S.N) = [] := n
  rw [marks_eq,marks_eq,v_list,e_list,List.flatMap_cons,sn,List.nil_append,
    List.flatMap_append,List.flatMap_append]
  have nn {A : Type} (L : List A) : L.flatMap (fun _ => ([] : List Pos)) = [] := by
    induction L with
    | nil => rfl
    | cons _ _ ih => exact ih
  simp only [List.flatMap_map,m,k,b,c,nn,List.append_nil]

#print axioms avoid
end Surgery
end FH.RiskF
end

/-
The cost of replacing markers is supported on the boundary cells and the cells of new caps. Every mark off this set is matched exactly.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

namespace Surgery
open Classical
variable (S : Surgery) {Q V : Box} {G : Graph} {rk : RankRule}
open FH.BR FH.HX.Cu

def capCells := ((capsOf S.rk S.V S.G).map fun a => (a.u.x,⌊a.t⌋)).toFinset
def shell := bdC S.V ∪ S.capCells
def charges := (bdC S.V).card + (capsOf S.rk S.V S.G).length
def visible (X : Finset Cell) (M : Marks) :=
  M.filter fun p => decide ((p.1,⌊p.2⌋) ∈ X)
def outer (Q V : Box) (X : Finset Cell) :=
  Q.inside X ∧ ∀ z ∈ X, ¬ cm V z
theorem shell_count : S.shell.card ≤ S.charges := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  unfold capCells
  exact (List.toFinset_card_le _).trans (le_of_eq (List.length_map _))

variable {X : Finset Cell}
theorem free_inner (h : Valid S) (r : Str S.V X)
    (a : ∀ z ∈ X, z ∉ S.capCells) : visible X S.graph.marks = [] := by
  apply List.filter_eq_nil_iff.2
  intro p hp q
  obtain ⟨v,rfl⟩ := marker_origin hp
  have m := of_decide_eq_true q
  have iv : (S.graph.node v).In S.V :=
    ⟨(r _ m).1,(r _ m).2 _ ⟨Int.floor_le _,Int.lt_floor_add_one _⟩⟩
  have n : S.graph.node v ≠ S.sink := by
    intro e
    exact S.sink_off (e ▸ node_mono h.sub iv)
  rcases S.real n with ⟨i,rfl,t,u⟩|⟨i,rfl,t,u⟩
  · exact t (u ▸ iv)
  apply a _ m
  rw [u]
  refine List.mem_toFinset.2 (List.mem_map.2 ⟨capOf S.rk S.V S.G i,?_,rfl⟩)
  exact List.mem_map.2 ⟨i,by simp [t],rfl⟩

theorem free_outer (h : Valid S) (r : outer S.Q S.V X) :
    visible X S.graph.marks = visible X S.G.marks := by
  refine S.avoid h ?_ ?_
  · apply decide_eq_false_iff_not.2
    exact fun m => S.sink_out (r.1 _ m).1
  intro v k
  apply decide_eq_false_iff_not.2
  intro m
  exact r.2 _ m ⟨k.1,k.2.1.trans (Int.lt_floor_add_one _),(Int.floor_le _).trans_lt k.2.2⟩

#print axioms free_inner
#print axioms free_outer
end Surgery
end FH.RiskF
end

/-
Conditional on the exterior list, the reference cost for all supports away from the cut is common to old and new fills. The rest is bounded by boundary and cap cells.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

namespace Surgery
open Classical
variable (S : Surgery) {Q V : Box} {G : Graph} {rk : RankRule}
open FH.BR FH.HX.Cu
variable {Φ : MPot} {ε : ℝ} {U W Y : History} {M N : Marks}

def slice (Φ : MPot) (r : Finset Cell → Prop) (Y : History) (M : Marks) (X : Finset Cell) :=
  if r X then Φ X Y M else 0
def reference (Φ : MPot) (U : History) := ∑' X, slice Φ (outer S.Q S.V) U S.G.marks X

theorem slices (g : FH.U.PotOkM ε Φ) {r : Finset Cell → Prop}
    (k : ∀ X, r X → Q.inside X) (Y : History) (M : Marks) :
    Summable (slice Φ r Y M) := by
  obtain ⟨β,hm,hs⟩ := g.norm
  haveI : FHGR.U.Item3 := ⟨fun _ => False, fun _ h => h.elim⟩
  exact (FHGR.U.inc_sum (v:=fun X => Φ X Y M) (fun X => hm X _ _) hs (cellsOf Q) r
    fun X h t => inside_cell (k X h) fun z => t (by rw [z];exact g.empty _ _)).1

structure Familiar (U W Y : History) (M N : Marks) : Prop where
  iw : ∀ X, Str S.V X → AgreeOn X W Y
  ow : ∀ X, outer S.Q S.V X → AgreeOn X W U
  im : ∀ X, Str S.V X → (∀ z ∈ X,z ∉ S.capCells) → visible X M = visible X N
  om : ∀ X, outer S.Q S.V X → visible X M = visible X S.G.marks

theorem untouched (h : Valid S) (g : FH.U.PotOkM ε Φ) (f : S.Familiar U W Y M N)
    (X : Finset Cell) (a : ¬∃ z ∈ S.shell,z ∈ X) :
    slice Φ S.Q.inside W M X - slice Φ S.V.inside Y N X -
      slice Φ (outer S.Q S.V) U S.G.marks X = 0 := by
  unfold slice
  rcases X.eq_empty_or_nonempty with rfl|hx
  · simp [g.empty]
  by_cases co : FH.B.Conn X
  swap
  · simp [g.conn X co]
  by_cases m : ∃ z ∈ X, cm S.V z
  · obtain ⟨z,hz,k⟩ := m
    have b : ∀ z ∈ X,z ∉ bdC S.V := fun z hz u => a ⟨z,Finset.mem_union_left _ u,hz⟩
    have d : ∀ z ∈ X,z ∉ S.capCells := fun z hz u => a ⟨z,Finset.mem_union_right _ u,hz⟩
    have r := cm_str (cm_all co b hz k) b
    have rq : Str S.Q X := by
      intro y hy
      obtain ⟨l,t⟩ := r y hy
      exact ⟨h.sub.1 l,fun u hu => ⟨h.sub.2.1.trans_lt (t u hu).1,
        (t u hu).2.trans_le h.sub.2.2⟩⟩
    rw [if_pos rq.inside,if_pos r.inside,if_neg (show ¬outer S.Q S.V X from fun m => m.2 _ hz k),
      g.reads X W Y M N (f.iw _ r) (f.im _ r d),sub_self,sub_self]
  push_neg at m
  have ni : ¬ S.V.inside X := by
    obtain ⟨z,hz⟩ := hx
    exact fun i => m _ hz (ins_cm i hz)
  rw [if_neg ni,sub_zero]
  by_cases q : S.Q.inside X
  · have o : outer S.Q S.V X := ⟨q,m⟩
    rw [if_pos q,if_pos o,g.reads X W U M S.G.marks (f.ow X o) (f.om X o),sub_self]
  rw [if_neg q,if_neg (show ¬outer S.Q S.V X from fun o => q o.1),sub_self]

theorem local_fee (h : Valid S) (g : FH.U.PotOkM ε Φ) (f : S.Familiar U W Y M N) :
    |PhiOnM Φ S.Q .open_ M W - PhiOnM Φ S.V .open_ N Y - S.reference Φ U| ≤ 3 * S.charges := by
  obtain ⟨β,b₁,b₂⟩ := g.norm
  have b₀ (X) := (abs_nonneg _).trans (b₁ X U M)
  obtain ⟨s,t⟩  := FH.HX.Sh.supp_sum b₀ b₂ S.shell
  let D := fun X => slice Φ S.Q.inside W M X - slice Φ S.V.inside Y N X -
    slice Φ (outer S.Q S.V) U S.G.marks X
  have u : ∀ X, |D X| ≤ 3 * (if ∃ z ∈ S.shell, z ∈ X then β X else 0) := by
    intro X
    by_cases a : ∃ z ∈ S.shell, z ∈ X
    · rw [if_pos a]
      have k (p : Finset Cell → Prop) (Y : History) (N : Marks) : |slice Φ p Y N X| ≤ β X := by
        unfold slice;split
        · exact b₁ X _ _
        rw [abs_zero];exact b₀ _
      unfold D
      exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
        (add_le_add (k _ _ _) (k _ _ _))) (k _ _ _)).trans (by linarith))
    unfold D
    rw [if_neg a,S.untouched h g f _ a,abs_zero,mul_zero]
  have i := slices g (Q:=S.Q) (r:=S.Q.inside) (fun _ h => h) W M
  have j := slices g (Q:=S.V) (r:=S.V.inside) (fun _ h => h) Y N
  have l := slices g (Q:=S.Q) (r:=outer S.Q S.V) (fun _ h => h.1) U S.G.marks
  have v := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) u (s.mul_left 3)
  change |(∑' X, slice Φ S.Q.inside W M X) - (∑' X, slice Φ S.V.inside Y N X) - (∑' X, slice Φ (outer S.Q S.V) U S.G.marks X)| ≤ _
  rw [← i.tsum_sub j,← (i.sub j).tsum_sub l]
  change |∑' X,D X| ≤ _
  have r : |∑' X,D X| ≤ ∑' X, |D X| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f:=D) (by
      simpa only [Real.norm_eq_abs] using v)
  refine r.trans ((v.tsum_le_tsum u (s.mul_left 3)).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (t.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _)
    g.small).trans (by exact_mod_cast S.shell_count))) (by norm_num)

#print axioms local_fee
end Surgery
end FH.RiskF
end

/-
Sitewise data preserved outside an open box, including both endpoint fibers.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open Classical
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {Q V : Box} {l m n : List Timed} {x : Site} {t : ℝ}
variable {u w y v a : Word}
def inside (V : Box) (x : Site) (t : ℝ) : Prop := x ∈ V.sites ∧ V.t0 < t ∧ t < V.t1
def sky (l : List Timed) (x : Site) (t : ℝ) :=
  (alx x l).filter fun q => decide (q.1=t)
def Mirror (V : Box) (l m : List Timed) := ∀ x t, ¬ inside V x t → sky l x t = sky m x t
def Still (V : Box) (l : List Timed) := ∀ x ∈ V.sites, sky l x V.t1 = []

theorem Mirror.refl (V l) : Mirror V l l := fun _ _ _ => rfl
theorem Mirror.symm (h : Mirror V l m) : Mirror V m l := fun x t a => (h x t a).symm
theorem Mirror.trans (h : Mirror V l m) (p : Mirror V m n) : Mirror V l n :=
  fun x t a => (h x t a).trans (p x t a)

theorem Mirror.still (h : Mirror V l m) (k : Still V l) : Still V m := by
  intro x hx
  rw [← h x V.t1 (fun u => lt_irrefl _ u.2.2),k x hx]

theorem Mirror.restrict (h : Mirror V l m) (hl : So' Timed.t l) (hm : So' Timed.t m)
    {p : ℝ → Bool} (hx : ∀ t, p t = true → ¬ inside V x t) :
    (alx x l).filter (fun q => p q.1) = (alx x m).filter fun q => p q.1 := by
  apply fibg_ext Prod.fst ((alx_sorted hl x).filter _) ((alx_sorted hm x).filter _)
  intro t
  rw [List.filter_comm,List.filter_comm (l:=alx x m)]
  by_cases u : p t=true
  · exact congrArg (List.filter _) (h x t (hx t u))
  rw [List.filter_eq_nil_iff.2 fun q hq => ?_,List.filter_eq_nil_iff.2 fun q hq => ?_]
  all_goals
    have r : q.1=t := of_decide_eq_true (List.mem_filter.1 hq).2
    exact fun e => u (r ▸ e)

theorem Mirror.site (h : Mirror V l m) (hl : So' Timed.t l) (hm : So' Timed.t m)
    (hx : x ∉ V.sites) : alx x l = alx x m :=
  fibg_ext Prod.fst (alx_sorted hl x) (alx_sorted hm x) fun t => h x t fun a => hx a.1

def early (V : Box) (x : Site) (l : List Timed) :=
  (alx x l).filter fun q => decide (q.1 ≤ V.t0)
def mid (V : Box) (x : Site) (l : List Timed) :=
  (alx x l).filter fun q => decide (V.t0 < q.1 ∧ q.1 < V.t1)
def late (V : Box) (x : Site) (l : List Timed) :=
  (alx x l).filter fun q => decide (V.t1 < q.1)
theorem Mirror.early (h : Mirror V l m) (hl : So' Timed.t l) (hm : So' Timed.t m)
    (x) : FH.RiskF.early V x l = FH.RiskF.early V x m :=
  h.restrict hl hm (p:=fun t => decide (t ≤ V.t0))
    fun _ p k => (not_le_of_gt k.2.1) (of_decide_eq_true p)
theorem Mirror.late (h : Mirror V l m) (hl : So' Timed.t l) (hm : So' Timed.t m)
    (x) : FH.RiskF.late V x l = FH.RiskF.late V x m :=
  h.restrict hl hm (p:=fun t => decide (V.t1 < t))
    fun _ p k => (not_lt_of_ge k.2.2.le) (of_decide_eq_true p)

theorem ends (V : Box) : V.t0 < V.t1 := by unfold Box.t1;linarith [V.hlen]

theorem Still.split (h : Still V l) (hl : So' Timed.t l) (hx : x ∈ V.sites) :
    (alx x l).filter (fun q => decide (q.1 ≤ V.t1)) = early V x l ++ mid V x l := by
  conv_lhs => rw [split_at Prod.fst ((alx_sorted hl x).filter _ : So' Prod.fst
    ((alx x l).filter fun q => decide (q.1 ≤ V.t1))) V.t0]
  rw [List.filter_filter,List.filter_filter]
  apply congrArg₂ List.append
  · exact List.filter_congr fun q _ => by
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact and_iff_left_of_imp fun t => t.trans (ends V).le
  exact List.filter_congr fun q hq => by
    have n : q.1 ≠ V.t1 := fun e => by
      have m : q ∈ sky l x V.t1 := List.mem_filter.2 ⟨hq,decide_eq_true e⟩
      rw [h x hx] at m;cases m
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true,decide_eq_true_eq,le_iff_lt_or_eq,n,or_false]

#print axioms Still.split
#print axioms Mirror.restrict
end FH.RiskF
end

/-
A fixed outside path determines both face words. The upper time word is determined backwards, by injectivity of every nonzero matrix-unit chain.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open Classical
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {Q V : Box} {l m n : List Timed} {x : Site} {t : ℝ}
variable {u w y v a : Word}
def Driven (Q : Box) (l : List Timed) (u v : Word) :=
  ∃ y, run l u = some y ∧ ∀ x ∈ Q.sites, y x = v x

theorem ch_injective {L : List Al} {a a₂ a₃ : Letter}
    (h : ch L a = some a₃) (k : ch L a₂ = some a₃) : a=a₂ := by
  unfold ch at h k
  generalize L.flatMap unf = Z at h k
  cases Z with
  | nil => exact Option.some.inj (h.trans k.symm)
  | cons q t =>
    rw [chain] at h k
    split at h <;> split at k <;> grind

theorem Driven.before (h : Driven Q l u v) (hl : So' Timed.t l) (x) (t) :
    ch ((alx x l).filter fun q => decide (q.1 ≤ t)) (u x) = some (wordAt u l t x) := by
  obtain ⟨_,p,_⟩ := h
  exact word_ch hl p t x

theorem Driven.finish (h : Driven Q l u v) (hl : So' Timed.t l) (hx : x ∈ Q.sites) (t) :
    ch ((alx x l).filter fun q => decide (t < q.1)) (wordAt u l t x) = some (v x) := by
  obtain ⟨w,r,y⟩ := h
  have e := (run_ch _ _ _).1 r x
  rw [split_at Prod.fst (alx_sorted hl x) t,ch_append,word_ch hl r t x,Option.bind_some,y x hx] at e
  exact e

theorem Driven.mid (h : Driven Q l u v) (hl : So' Timed.t l) (s : Still V l) (hx : x ∈ V.sites) :
    ch (FH.RiskF.mid V x l) (wordAt u l V.t0 x) = some (wordAt u l V.t1 x) := by
  have e := h.before hl x V.t1
  rw [s.split hl hx,ch_append,early,h.before hl x V.t0,Option.bind_some] at e
  exact e

theorem Mirror.word (r : Mirror V l m) (hl : So' Timed.t l) (hm : So' Timed.t m)
    (dl : Driven Q l u v) (dm : Driven Q m u v) (sub : V.sites ⊆ Q.sites)
    (x t) (a : ¬ inside V x t) : wordAt u l t x = wordAt u m t x := by
  by_cases g : x ∈ V.sites ∧ V.t0 < t
  · have b : V.t1 ≤ t := not_lt.1 fun k => a ⟨g.1,g.2,k⟩
    refine ch_injective (dl.finish hl (sub g.1) t) ?_
    rw [r.restrict hl hm (p:=fun s => decide (t < s)) (fun s c h =>
      not_lt_of_ge (b.trans (of_decide_eq_true c).le) h.2.2)]
    exact dm.finish hm (sub g.1) t
  apply Option.some.inj
  rw [← dl.before hl x t,← dm.before hm x t,
    r.restrict hl hm (p:=fun s => decide (s ≤ t))
      (fun s c h => g ⟨h.1,h.2.1.trans_le (of_decide_eq_true c)⟩)]

theorem Mirror.lo (r : Mirror V l m) (hl : So' Timed.t l) (hm : So' Timed.t m)
    (dl : Driven Q l u v) (dm : Driven Q m u v) (sub : V.sites ⊆ Q.sites) :
    wordAt u l V.t0 = wordAt u m V.t0 :=
  funext fun x => r.word hl hm dl dm sub x _ (fun k => lt_irrefl _ k.2.1)
theorem Mirror.hi (r : Mirror V l m) (hl : So' Timed.t l) (hm : So' Timed.t m)
    (dl : Driven Q l u v) (dm : Driven Q m u v) (sub : V.sites ⊆ Q.sites) :
    wordAt u l V.t1 = wordAt u m V.t1 :=
  funext fun x => r.word hl hm dl dm sub x _ (fun k => lt_irrefl _ k.2.2)

theorem Mirror.join (r : Mirror V l m) (hl : So' Timed.t l) (hm : So' Timed.t m)
    (dl : Driven Q l u v) (s : Still V l)
    (b : ∀ x ∈ V.sites, ch (mid V x m) (wordAt u l V.t0 x) = some (wordAt u l V.t1 x)) :
    Driven Q m u v := by
  obtain ⟨y,r₀,j⟩ := dl
  refine ⟨y,(run_ch _ _ _).2 fun x => ?_,j⟩
  by_cases a : x ∈ V.sites
  · have e := (run_ch _ _ _).1 r₀ x
    rw [split_at Prod.fst (alx_sorted hl x) V.t1,ch_append,word_ch hl r₀ V.t1 x,Option.bind_some] at e
    rw [split_at Prod.fst (alx_sorted hm x) V.t1,(r.still s).split hm a,
      ch_append,ch_append,← r.early hl hm x,FH.RiskF.early,word_ch hl r₀ V.t0 x,Option.bind_some,
      b x a,Option.bind_some]
    change ch (FH.RiskF.late V x m) _ = _
    rw [← r.late hl hm x]
    exact e
  rw [← r.site hl hm a]
  exact (run_ch _ _ _).1 r₀ x

#print axioms Mirror.join
#print axioms Mirror.hi
end FH.RiskF
end

/-
All exterior support words and visible timed actions agree. In particular the slope term after subtracting the new interior occupation is independent of the filling.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open Classical
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {Q V : Box} {l m n : List Timed} {x : Site} {t : ℝ}
variable {u w y v a : Word}

theorem Mirror.agree (r : Mirror V l m) (hl : So' Timed.t l) (hm : So' Timed.t m)
    (dl : Driven Q l u v) (dm : Driven Q m u v) (sub : V.sites ⊆ Q.sites)
    {X} (s : Surgery.outer Q V X) : AgreeOn X ⟨u,l⟩ ⟨u,m⟩ := by
  intro z hz
  have k (t) (a : t ∈ cellTime z.2) : ¬ inside V z.1 t := fun g =>
    s.2 z hz ⟨g.1,g.2.1.trans a.2,a.1.trans_lt g.2.2⟩
  refine ⟨fun t h => r.word hl hm dl dm sub _ _ (k t h),?_⟩
  have key : ∀ (l : List Timed) (I : ∀ a : Timed, Decidable (a.t ∈ cellTime z.2 ∧ ∃ u ∈ a.us, u.x = z.1)),
      ((l.filter fun a => @decide (a.t ∈ cellTime z.2 ∧ ∃ u ∈ a.us, u.x = z.1) (I a)).map
      fun a => (a.t, a.us.filter (fun u => decide (u.x = z.1)), a.pin)) =
      (alx z.1 l).filter fun q => @decide (q.1 ∈ cellTime z.2) (Classical.propDecidable _) :=
    fun l I => by
      unfold alx;rw [List.filter_map,List.filter_filter]
      congr 1; exact List.filter_congr fun a _ => by rw [Bool.eq_iff_iff]; simp
  dsimp only
  exact (key l _).trans ((r.restrict hl hm
    (p:=fun t => @decide (t ∈ cellTime z.2) (Classical.propDecidable _))
    (fun _ e => k _ (of_decide_eq_true e))).trans (key m _).symm)

def remainderO (Q V : Box) (w : Word) (l : List Timed) :=
  occupation Q w l - occupation V w l

theorem occ_indicator (h : Q.t0 ≤ V.t0 ∧ V.t1 ≤ Q.t1) (w : Word) (l : List Timed) :
    occupation V w l = ∫ t in Set.Ioo Q.t0 Q.t1, (Set.Ioo V.t0 V.t1).indicator
      (fun t => (count V.sites (wordAt w l t) : ℝ)) t := by
  rw [occ_set,setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_self_of_subset_right (Set.Ioo_subset_Ioo h.1 h.2)]

theorem Mirror.occ (r : Mirror V l m) (hl : So' Timed.t l) (hm : So' Timed.t m)
    (dl : Driven Q l u v) (dm : Driven Q m u v)
    (sub : V.sites ⊆ Q.sites ∧ Q.t0 ≤ V.t0 ∧ V.t1 ≤ Q.t1) :
    remainderO Q V u l = remainderO Q V u m := by
  unfold remainderO
  rw [occ_indicator sub.2,occ_indicator sub.2,occ_set,occ_set,
    ← integral_sub (cnt_int _ _ _ _ _) ((cnt_int _ _ _ _ _).indicator measurableSet_Ioo),
    ← integral_sub (cnt_int _ _ _ _ _) ((cnt_int _ _ _ _ _).indicator measurableSet_Ioo)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  dsimp only
  by_cases h : t ∈ Set.Ioo V.t0 V.t1
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
    change (count _ _:ℝ) - (count _ _:ℝ) = (count _ _:ℝ) - (count _ _:ℝ)
    have d (a : Word) : (count Q.sites a:ℝ) - count V.sites a = count (Q.sites \ V.sites) a := by
      rw [sub_eq_iff_eq_add,← Int.cast_add]
      exact congrArg _ (Finset.sum_sdiff sub.1).symm
    rw [d,d]
    exact congrArg _ (Finset.sum_congr rfl fun x hx => by
      rw [r.word hl hm dl dm sub.1 x t (fun a => (Finset.mem_sdiff.1 hx).2 a.1)])
  have k : wordAt u l t = wordAt u m t :=
    funext fun x => r.word hl hm dl dm sub.1 _ _ fun a => h a.2
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,k]

theorem same_occ (h : ∀ x ∈ V.sites, ∀ t, V.t0 < t → t < V.t1 →
    wordAt w n t x = wordAt u l t x) :
    occupation V w n = occupation V u l := by
  rw [occ_set,occ_set]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  unfold count
  congr 1
  exact Finset.sum_congr rfl fun x hx => by rw [h x hx t ht.1 ht.2]

#print axioms Mirror.occ
#print axioms Mirror.agree
end FH.RiskF
end
