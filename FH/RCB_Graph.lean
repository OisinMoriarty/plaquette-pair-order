import FH.RCB_Transfer

/-
Track depths through the immutable original tail of each full edge. Repeated caps never create cumulative drift.
-/


open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu

open FH.BR
variable {X : FHG.Fix3} {Cs C4 u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
variable {W : Wit} {A : Box} {n : ℕ} {q : ℝ≥0∞}

def idle (Q : Box) := Node.station (Q.x1-1,Q.x2) 0
def home (G : Graph) (e : Fin G.E) : V3 :=
  ((G.edge e).tl₀.1.1,(G.edge e).tl₀.1.2,(G.edge e).tl₀.2)

theorem near_home (h : GraphOk Q G) (e) :
    markAt (G.node (G.edge e).tl) ∈ Q3 (home G e) 2 := by
  obtain ⟨a,_,b,_⟩ := h.ends e
  simp [Q3,markAt,home,a]
  unfold η at b
  linarith

structure Rigid (Q : Box) (G : Graph) (y : ℝ) : Prop where
  live : ∀ i, (G.node i).In Q ∨ G.node i = idle Q
  tight : ∀ e, (G.node (G.edge e).tl).In Q ↔ (G.node (G.edge e).hd).In Q
  depth : ∀ e, Full Q G e → Q.deep (home G e) (y+2)

theorem rigid_start (h : FH.U.GraphOk Q G) (a : ∀ e, Full Q G e)
    (m : ∀ i,Q.deep (markAt (G.node i)) (Q.s/6)) (y : ℝ) (b : y+4 ≤ Q.s/6) :
    Rigid Q G y := by
  refine ⟨fun i => Or.inl ?_,fun e => iff_of_true (a e).1 (a e).2,fun e _ _ z => ?_⟩
  · obtain ⟨e,rfl|rfl⟩ := h.noiso i
    exact (a e).1
    exact (a e).2
  exact m _ (spot_add z (spot_swap (near_home h.toGraphOk e)) (by linarith))

variable {y₀ : ℝ}
theorem Rigid.next (r : Rigid S.Q S.G y₀) (h : S.Valid) : Rigid S.Q S.graph y₀ := by
  constructor
  · intro i
    by_cases a : S.graph.node i = S.sink
    · exact Or.inr a
    rcases S.real a with ⟨v,_,_,z⟩|⟨e,_,d,z⟩
    · rw [z];exact r.live _
    rw [z]
    obtain ⟨m,p,q⟩ := h.inside _ d
    exact Or.inl ⟨h.sub.1 m,h.sub.2.1.trans_lt p,q.trans_le h.sub.2.2⟩
  · intro e
    rcases S.edges e with ⟨i,rfl⟩|⟨v,rfl⟩
    · rw [S.at_idx,Surgery.adj]
      split
      · rfl
      next a => exact (S.parent h a (Or.inl rfl)).trans ((r.tight i).trans (S.parent h a (Or.inr rfl)).symm)
    rw [S.at_ext];rfl
  intro e i
  rcases S.edges e with ⟨j,rfl⟩|⟨v,rfl⟩
  · obtain ⟨b,c⟩ := (S.at_full h j).mp i
    have eq : home S.graph (S.idx j) = home S.G j := by
      simp only [home,S.at_idx,Surgery.adj,if_neg c]
    rw [eq];exact r.depth j b
  exact (S.no_full v i).elim

theorem Rigid.caps (r : Rigid Q G y₀) (rk) : capsOf rk Q G = [] := by
  have n : ∀ i, ¬Crossing Q G i := fun i m => m (r.tight i)
  simp [capsOf,n]

theorem Rigid.station (r : Rigid Q G y₀) (h : FH.U.GraphOk Q G)
    (z : ¬∃ e, Full Q G e) (v) : G.node v = idle Q := by
  refine (r.live v).resolve_left (fun i => z ?_)
  obtain ⟨e,j⟩ := h.noiso v
  refine ⟨e,?_⟩
  rcases j with rfl|rfl
  · exact ⟨i,(r.tight e).mp i⟩
  exact ⟨(r.tight e).mpr i,i⟩

theorem Rigid.target (r : Rigid Q G y₀) (h : FH.U.GraphOk Q G)
    (i : ∃ e, Full Q G e) : ∃ x,Q.deep x y₀ ∧ Target x G := by
  obtain ⟨e,k⟩ := i
  refine ⟨markAt (G.node (G.edge e).tl),fun y z => ?_,node_target h _⟩
  exact r.depth e k (spot_add z (near_home h.toGraphOk e) le_rfl)
#print axioms Rigid.target
#print axioms Rigid.next
end FH.RiskC
end

/-
At a terminal graph every remaining marker is on one cell. This costs at most two units even in the conditional convention. It is free if the original graph was empty.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu

open FH.BR
variable {X : FHG.Fix3} {Cs C4 u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
variable {W : Wit} {A : Box} {n : ℕ} {q : ℝ≥0∞}

open FH.RiskF.Surgery
theorem station_bound {Φ : MPot} {ε : ℝ} (h : Weak ε Φ) (v : ∀ i,G.node i = idle Q) 
    (E : ExtM) (Y : History) :
    PhiOnM Φ Q E G.marks Y ≤ PhiOnM Φ Q E [] Y + 2 := by
  obtain ⟨β,p,q⟩ := h.norm
  let z : Cell := ((idle Q).site,⌊(idle Q).time⌋)
  let D := fun X => Φ X (hist E Y) (marks E G.marks) - Φ X (hist E Y) (marks E [])
  have a : ∀ X, |D X| ≤ 2*β X := fun X => (abs_sub ..).trans (by linarith only [p X (hist E Y) (marks E G.marks),p X (hist E Y) (marks E [])])
  have b : ∀ (w : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, w ∈ X) →
      ∑ X ∈ S, (1+(cdiam X:ℝ))^6 * (2*β X) ≤ 2*ε := by
    intro w S i
    have k := mul_le_mul_of_nonneg_left (q w S i) (by norm_num : (0:ℝ) ≤ 2)
    rw [Finset.mul_sum] at k
    exact (Finset.sum_congr rfl (fun _ _ => by ring)).trans_le k
  have m : ∀ X, zone Q E X → D X ≠ 0 → ∃ w ∈ ({z}:Finset Cell), w ∈ X := by
    intro X _ y
    refine ⟨z,Finset.mem_singleton_self _,?_⟩
    by_contra i
    refine y (sub_eq_zero.mpr (h.reads _ _ _ _ _ (fun _ _ => ⟨fun _ _ => rfl,rfl⟩) ?_))
    have l : visible X G.marks = [] := by
      apply List.filter_eq_nil_iff.2
      intro j hj s
      obtain ⟨k,rfl⟩ := marker_origin hj
      rw [v k] at s
      exact i (of_decide_eq_true s)
    unfold visible at l
    rw [marks,marks,List.filter_append,List.filter_append,l,List.filter_nil]
  haveI : FHGR.U.Item3 := ⟨fun _ => False, fun _ h => h.elim⟩
  have i := (FHGR.U.inc_sum a b _ _ m).2
  rw [Finset.card_singleton,Nat.cast_one,mul_one] at i
  rw [vision,vision,← sub_le_iff_le_add',← (zone_sum h (Q:=Q) (E:=E) (r:=zone Q E)
    (fun _ h => h) _ _).tsum_sub (zone_sum h (Q:=Q) (E:=E) (r:=zone Q E) (fun _ h => h) _ _)]
  refine le_trans (le_of_eq (tsum_congr ?_)) ((le_abs_self _).trans (i.trans (by linarith [h.small])))
  intro X
  unfold slice D
  split <;> simp

theorem inactive (z : ∀ i,G.node i = idle Q) (p : plain lam)
    (h : ∀ y, PhiOnM c.Φ Q E G.marks y ≤ PhiOnM c.Φ Q E [] y + t) :
    total E rk c 0 Q lam G [] none none ≤ expE t * Zo c.P c.g 0 c.Φ E Q lam := by
  have ko : ¬ (idle Q).In Q := by simp [Node.In,idle,Node.site,Box.sites]
  have m : ∀ i, ¬ (G.node i).In Q := fun i => by rw [z];exact ko
  have n : ∀ i, ¬Full Q G i := fun i e => m _ e.1
  rw [total_eq p]
  simp [Zw,ZG,n,nSrc,m,edgeX,no_caps p,nodes,er]
  exact FH.T.kernelF_tail c.P c.g 0 h Q lam.wlo lam.whi lam.timed fun _ => 1
#print axioms station_bound
#print axioms inactive
end FH.RiskC
end

/-
One fixed admitted parent with an arbitrary allowed exterior. A full-size exit invokes the local F estimate directly.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu

open FH.BR
variable {X : FHG.Fix3} {Cs C4 u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
variable {W : Wit} {A : Box} {n : ℕ} {q : ℝ≥0∞}

structure Room (rk : RankRule) (X : FHG.Fix3) (c : Case) (Cs C4 : ℝ) (W : Wit) : Prop where
  auth : Fund rk X Cs C4 c
  wall : Unrestr W.Q W.wall
  ext : FH.U.ExtOk W.ext W.Q W.wall
  box : W.Q.IsCube
  side : W.Q.s = c.D
  admit : Admitted c.P c.H W.Q W.wall

structure Pending (c : Case) (d : ℝ) (W : Wit) (G : Graph) (Fl : List Flag) : Prop where
  graph : FH.U.GraphOk W.Q G
  charge : ∀ i,c.Λ ≤ (G.edge i).charge
  rigid : Rigid W.Q G (d*c.D)
  flags : FlagsOk c.P c.r₀ c.D W.Q Fl
  deep : ∀ F ∈ Fl, W.Q.deep F.x (d*c.D)

def baseZ (c : Case) (W : Wit) := Zo c.P c.g 0 c.Φ W.ext W.Q W.wall
def cover (c : Case) (W : Wit) := expE 2 * baseZ c W
def lowerLevel (rk : RankRule) (c : Case) (d : ℝ) (W : Wit) (n : ℕ) :=
  ∀ G Fl, Pending c d W G Fl → level W.Q G Fl ≤ n →
    total W.ext rk c 0 W.Q W.wall G Fl none none ≤ cover c W

theorem Pending.sub (a : Pending c d W G Fl) (j : Fa.Sublist Fl) : Pending c d W G Fa :=
  ⟨a.graph,a.charge,a.rigid,subflags a.flags j,fun F m => a.deep F (j.subset m)⟩

theorem covered (c : Case) (W : Wit) : baseZ c W ≤ cover c W :=
  (one_mul _).symm.trans_le (mul_le_mul' (show 1 ≤ expE 2 from by
    simp [expE]) le_rfl)

namespace Room
variable (h : Room rk X c Cs C4 W)
include h
theorem plain_ : plain W.wall := fun _ m => (h.wall _ m).1
theorem caps : W.wall.caps = [] := by
  apply List.filter_eq_nil_iff.2
  intro a m
  simp [h.plain_ a m]

theorem idle_rate (a : Pending c X.X.d W G []) (n : ¬∃ e, Full W.Q G e) :
    total W.ext rk c 0 W.Q W.wall G [] none none ≤ cover c W :=
  inactive (a.rigid.station a.graph n) h.plain_ (station_bound h.auth.pot
    (a.rigid.station a.graph n) W.ext)

theorem top_exit (a : Pending c X.X.d W G Fl) (z : Trigger W.Q c X.X.d c.D F) :
    total W.ext rk c 0 W.Q W.wall G Fl none (some F) ≤ cheap c.D * cover c W := by
  have k : W.wall.caps.Perm (capsOf rk W.Q G) := by rw [h.caps,a.rigid.caps]
  have u := h.auth.regular _ h.auth.wide le_rfl W.Q W.wall W.ext G Fl F h.box h.side
    h.admit k h.ext a.graph a.charge a.flags z
  let S : Surgery := ⟨W.Q,W.Q,G,rk,c.Λ⟩
  have m := gap_loss (S:=S) h.auth h.admit k h.box h.side
    (h.auth.floor_le.trans h.auth.wide)
  have y : 0 ≤ S.cost (shield X.X.P₀*c.D^2+6) := by
    unfold Surgery.cost Surgery.costIn Surgery.costOut
    have := shield_nn X.X.P₀
    positivity
  rw [total_some h.plain_]
  exact u.trans (mul_le_mul' (expE_le (by linarith [m])) (covered _ _))

#print axioms top_exit
end Room
end FH.RiskC
end

/-
Every admitted smaller candidate yields a valid marked recut at a strictly lower combinatorial level.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu

open FH.BR
variable {X : FHG.Fix3} {Cs C4 u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
variable {W : Wit} {A : Box} {n : ℕ} {q : ℝ≥0∞}

theorem exit_bound (h : Fund S.rk X Cs C4 c)
    (k : S.V.IsCube) (hs : S.V.s = u) (lo : 3/2*c.Df ≤ u) (hi : u ≤ c.D)
    (l : Unrestr S.Q lam) (d : FH.U.ExtOk E S.Q lam) 
    (v : Visit S.V) (w : Clear S.V lam S.G)
    (g : FH.U.GraphOk S.Q S.G)
    (sub : S.V.sites ⊆ S.Q.sites ∧ S.Q.t0 ≤ S.V.t0 ∧ S.V.t1 ≤ S.Q.t1)
    (z : S.minC = c.Λ) (charge : ∀ i,S.minC ≤ (S.G.edge i).charge)
    (a : Allocate S.V Fl Fi Fo none f (shield X.X.P₀*u^2)) (x : Exit c X.X.d u S.V S.G Fi f)
    (bound : S.Valid → total E S.rk c 0 S.Q lam S.graph Fo none none ≤ q) :
    mass S.Q (input S E c 0 lam Fl none f) ≤ cheap u * q := by
  by_cases j : ∀ ℓ,input S E c 0 lam Fl none f ℓ = 0
  · simp [mass_eq,j]
  push_neg at j
  obtain ⟨ℓ,y⟩ := j
  have i := S.of_adm g sub charge h.tools.rank (positive y).2 (by rw [trial_caps])
  refine le_trans ?_ (mul_le_mul_left' (bound i) _)
  refine replace_marked i a h.tools.borel h.pot unit h.tools.trim w ?_ l d
    (fun _ m => (l _ m).1) (by simp) v
  cases f with
  | none =>
    obtain ⟨rfl,sm,edge⟩ := x
    exact terminal_exit h (le_antisymm sm lo) i z k hs edge
  | some F => exact regular_exit h x.2.1 hi i z k hs x.1 x.2.2

namespace Room
variable (h : Room rk X c Cs C4 W)
include h
theorem eligible (a : Eligible c x G u f) (j : Fit x u V)
    (w : FlagsOk c.P c.r₀ u V Fi) :
    (∀ g ∈ f, Interior V g) ∧ Exit c X.X.d u V G Fi f := by
  cases f with
  | none =>
    obtain ⟨s₀,p⟩ := a
    refine ⟨by simp,?_,s₀,p V u j⟩
    apply List.eq_nil_iff_forall_not_mem.2
    intro F m
    have k := (w.scale F m).2.trans (div_le_self (by linarith [j.low]) (by linarith [h.auth.K₀]))
    linarith [(w.scale F m).1,h.auth.cheap,h.auth.df]
  | some F =>
    obtain ⟨l,rfl,k,i,b,g⟩ := a
    have q := mul_le_mul_of_nonneg_right h.auth.K₀ (show 0 ≤ F.r by linarith)
    have d : X.X.d*u ≤ u/20 := by
      linarith only [mul_le_mul_of_nonneg_right h.auth.ok.x.dd.2 (show 0 ≤ u by linarith [j.low])]
    have v : u ≤ 2*(c.P.K:ℝ)^2 * F.r := by
      linarith only [g,mul_le_mul_of_nonneg_right h.auth.K₀ (show 0 ≤ c.P.K*F.r by linarith),q,i]
    exact ⟨by simpa using housed i j.deep (by linarith),
      w,l,k,(spot_mono d).trans j.deep,b,g.le,v⟩


set_option maxHeartbeats 950000 in
theorem inner_exit (a : Pending c X.X.d W G Fl) (z : lowerLevel rk c X.X.d W n)
    (i : W.Q.deep x (X.X.d*c.D)) (sp : Sparse x Fl) (pr : Progress W G Fl x n)
    (lo : 3/2*c.Df ≤ u) (hi : u ≤ c.D/c.P.K) (y : Eligible c x G u f)
    (j : Fit x u V) (v : ∀ m, (G.node m).time ≠ V.t1) :
    mass W.Q (fun ℓ => pay W.ext rk c 0 W.Q W.wall G Fl none f ℓ *
      gate rk c W.Q W.wall G (some V) ℓ) ≤ cheap u * cover c W := by
  let S : Surgery := ⟨W.Q,V,G,rk,c.Λ⟩
  have M := j.margin i (by linarith [h.auth.radius,j.low])
  have N : Inset W.Q V 20 := by
    refine (margin_iff (by norm_num : (0:ℝ) ≤ 20)).2 ?_
    intro y hy z hz
    exact i (spot_add hz (j.close hy) (by linarith [h.auth.radius,j.low]))
  have m := N.wall h.wall v
  have u₀ := j.low
  have u₁ : u ≤ c.D := hi.trans (div_le_self (by linarith [h.auth.D]) (by linarith [h.auth.K₀]))
  let Fa := cool c.P V u Fl
  have b : Fa.Sublist Fl := List.filter_sublist
  have l : (stays V Fa).Sublist Fl := List.filter_sublist.trans b
  have c₀ := cool_clean c.P V u Fl
  have gone := cool_omit (burn_marked a.flags h.auth j.cube j.side u₀ (sp.width j))
  have fl := subflags a.flags b
  have fi := enter_marked h.auth fl c₀ (by linarith) u₁
  obtain ⟨ex,xx⟩ := h.eligible y j fi
  have all := allocate_marked h.auth fl c₀ gone ex (o:=none) (by simp)
  refine exit_bound (S:=S) h.auth j.cube j.side lo u₁ h.wall h.ext j.visit m a.graph
    M.sub rfl a.charge all xx ?_
  intro ok
  exact z S.graph (stays V Fa)
    ⟨S.graph_ok ok,fun i => (S.legal ok i).charge,a.rigid.next ok,
      subflags a.flags l,fun _ x => a.deep _ (l.subset x)⟩
    (pr.step (S:=S) j (S.full_count ok) l)

#print axioms inner_exit
end Room
end FH.RiskC
end
