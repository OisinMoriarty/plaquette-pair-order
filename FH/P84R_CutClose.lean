/-
CutStep for the actual model: both single-cube comparisons of the state
recursion. The retained flags lie outside every cut; the ordinary flags are
divided as in P84T_Share; the reduced state is earlier and keeps its retained
flags.
-/
import FH.P84R_CutPrice
import FH.P84R_LocalStep
import FH.P84T_All
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84R
set_option linter.unusedSectionVars false
attribute [local irreducible] FHG.cps
open FH Classical FH.RiskF
open FHG (Fix3 Par Thr Model prm Pref Fld)
open FHGR.U
open FH.T (pull)
open P84T (Share Clearly Sized Meets far nested close dropped load premiumT localFlags housedFlag
  fullCharge chargesT)

variable {d J : ℕ} {Q : Box} {x : V3} {u ρ K r₀ rm : ℝ} {R Fs Fo : List FHG.Flag}
  {Fi : List (P84A.Offset × FHG.Flag)}

/-- a point far from the retained flags has cuts outside all their readings -/
theorem retained_clear (p : P84A.Place d J Q) (f : RiskF.Fit x u Q) (hu : u ≤ ρ)
    (s : Retained d J ρ K R) (big : 1024*K ≤ ρ) (K0 : 0 < K) (w : 8*ρ ≤ d) (per : d ≤ J)
    (h : Far d J R x (30*ρ)) : ∀ F ∈ R, Clearly d J Q F := by
  intro F m
  obtain ⟨a,b⟩ := s.radius F m
  have ρ0 : 0 ≤ ρ := by linarith [f.low]
  refine P84T.far_clear p ⟨s.dom F m,?_,by linarith,per⟩ ?_
  · by_contra c
    nlinarith [not_le.mp c]
  rintro ⟨o,z,i,j⟩
  exact h F m ⟨o,spot_mono (by linarith) (spot_add (spot_swap (f.close i)) j le_rfl)⟩

theorem share_append (s : Share d J Q Fs Fi Fo) (c : ∀ F ∈ R, Clearly d J Q F) :
    Share d J Q (Fs++R) Fi (Fo++R) := by
  refine ⟨fun F m => ?_,s.inner,fun f h => ?_⟩
  · rcases List.mem_append.mp m with m|m
    · exact s.outer F m
    · exact c F m
  rw [List.map_append,List.prod_append,List.map_append,List.prod_append]
  refine (mul_le_mul_right' (s.sub f h) _).trans (le_of_eq ?_)
  ring

theorem unit_load (Fi : List FHG.Flag) : premiumT (Fi.map unit) = load Fi := by
  unfold premiumT load
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun F _ => one_mul _)

theorem housed_load (Fi : List (P84A.Offset × FHG.Flag)) :
    load (localFlags d J Fi) = load (Fi.map Prod.snd) := by
  unfold load localFlags
  rw [List.map_map,List.map_map]
  rfl

theorem nested_unit {P : Params} (ok : FHG.FlagsOkT r₀ rm d J Fs) (hu : 0 ≤ u) :
    FHG.FlagsOk P r₀ u Q ((localFlags d J (nested d J Q P.K u Fs)).map unit) := by
  have get {F : FHG.Flag} (m : F ∈ (localFlags d J (nested d J Q P.K u Fs)).map unit) :
      ∃ p : P84A.Offset × FHG.Flag, p.2 ∈ Fs ∧ P84T.Deep d J Q P.K u p ∧
        unit (housedFlag p d J) = F := by
    obtain ⟨F',m₁,rfl⟩ := List.mem_map.mp m
    unfold localFlags at m₁
    obtain ⟨p,m₂,rfl⟩ := List.mem_map.mp m₁
    have k := List.mem_filter.mp m₂
    exact ⟨p,(P84T.close_mem k.1).1,by simpa using k.2,rfl⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro F m
    obtain ⟨p,i,g,rfl⟩ := get m
    exact ⟨(ok.scale _ i).1,g.1⟩
  · intro F m
    obtain ⟨p,i,g,rfl⟩ := get m
    change FHG.Q3 (housedFlag p d J).x _ ⊆ _
    rw [P84T.housed_x]
    exact g.2
  · unfold localFlags nested close
    rw [List.pairwise_map,List.pairwise_map]
    refine List.Pairwise.sublist List.filter_sublist ?_
    rw [List.pairwise_map]
    refine (ok.disj.sublist List.filter_sublist).imp fun h => ?_
    change Disjoint (FHG.Q3 (housedFlag _ d J).x _) (FHG.Q3 (housedFlag _ d J).x _)
    rw [P84T.housed_x,P84T.housed_x]
    exact P84T.image_disjoint h
  · intro F m
    obtain ⟨p,i,g,rfl⟩ := get m
    change (0:ℝ) ≤ 1 ∧ (1:ℝ) ≤ _
    exact ⟨zero_le_one,by linarith [Real.rpow_nonneg hu (-P.δ)]⟩
  · intro F m
    obtain ⟨p,i,g,rfl⟩ := get m
    exact (P84T.law (P84A.spaceT d p.1) (P84A.clockT J p.1) p.2).trans (ok.law _ i)

namespace Stage
variable {q : World} {a : Stage q} {e : Option FHG.Flag}

/-- the state left by a cut -/
def recut (a : Stage q) (s : Fs.Sublist a.Fl) (p : (a.ctx Fs).Opened x u Q)
    (s' : Fo.Sublist Fs) (v : q.live (folded p.valid.recut)) : Stage q :=
  ⟨p.valid.toCut.after.graph,p.valid.recut,p.valid.toCut.inheritNames a.N,Fo,a.R,v,
    restricted a.ok (s'.trans s),a.sep⟩

theorem recut_amount (s : Fs.Sublist a.Fl) (p : (a.ctx Fs).Opened x u Q)
    (s' : Fo.Sublist Fs) (v : q.live (folded p.valid.recut)) :
    (p.remainder (Fo++a.R) (q.price p.valid.toCut.after.graph.E Fo)).total none =
      (a.recut s p s' v).amount := rfl

theorem recut_before (s : Fs.Sublist a.Fl) (p : (a.ctx Fs).Opened x u Q)
    (s' : Fo.Sublist Fs) (v : q.live (folded p.valid.recut))
    (h : Fs.length < a.Fl.length ∨ 0 < FHG.nFull Q ((a.ctx Fs).localGraph x u)) :
    (a.recut s p s' v).Before a := by
  rcases h with h|h
  · exact State.fewer_flags (a:=a.state) (b:=(a.recut s p s' v).state)
      (s'.length_le.trans_lt h)
  · exact State.fewer_edges (a:=a.state) (b:=(a.recut s p s' v).state)
      (s'.trans s).length_le (P84T.Arena.edges_drop p h)

/-- which of the two measures drops, for every request -/
theorem request_drop (small : q.rm ≤ q.ρ) (r0 : 0 ≤ q.r₀) (ρ0 : 0 ≤ q.ρ)
    (h : a.state.request Fs x) :
    Fs.Sublist a.Fl ∧ Far q.L q.J a.R x (30*q.ρ) ∧
    (∀ F ∈ Fs, ¬Near q.L q.J x F.x (16*F.r)) ∧
    ∀ {u Q}, (a.ctx Fs).Opened x u Q →
      Fs.length < a.Fl.length ∨ 0 < FHG.nFull Q ((a.ctx Fs).localGraph x u) := by
  rcases h with ⟨s,⟨e,w,rfl⟩,f⟩|⟨rfl,g,⟨i,rfl⟩,f⟩
  · have k : FHG.FlagsOkT q.r₀ q.rm q.L q.J (e::Fs) := by
      refine ⟨fun F m => a.ok.scale F (w.subset m),fun F m => a.ok.dom F (w.subset m),
        fun F m => a.ok.emb F (w.subset m),?_,fun F m => a.ok.law F (w.subset m)⟩
      refine (w.pairwise_iff ?_).mpr a.ok.disj
      intro F F' h c
      have z := (P84T.image_disjoint (o:=c) (o':=0) h).symm
      rw [move_zero] at z
      rw [shifted_box]
      exact z
    refine ⟨s,f,P84T.apart_head k r0,fun _ => Or.inl ?_⟩
    have l := w.length_eq
    change _ = a.Fl.length at l
    rw [← l]
    simp
  · refine ⟨List.Sublist.refl _,f.mono (by linarith),fun F m n => ?_,fun p => Or.inr ?_⟩
    · exact a.state.flag_disjoint g f m (n.mono (by linarith [(a.ok.scale F m).2]))
    · exact P84T.Arena.mark_full (c:=a.ctx a.Fl) i p

#print axioms request_drop
#print axioms recut_before
end Stage
#print axioms retained_clear
#print axioms nested_unit

section Model
variable [Item3] {M : Model} {F : Fix3} {q : Par} {μ m s₀ c Cs : ℝ} {b L J : ℕ} {t : Thr}

/-- what the two comparisons use at one scale -/
structure CutData (M : Model) (F : Fix3) (q : Par) (μ m Cs : ℝ) (b L J : ℕ) : Prop where
  adm : F.Ok
  even : Even L
  per : L ≤ J
  pot : FHGR.U.PotOkM q.ε₀ (Pref M F q μ L)
  loose : P84T.Loose (Pref M F q μ L)
  fund : RiskC.Fund rank F Cs F.X.C4 (actualCase M F q μ m b L)
  scales : Scales (actual M F q μ m b L J)
  wide : 8*radius b L F.X.P₀.K ≤ L
  small : 1024*(F.X.P₀.K:ℝ) ≤ 3/2*q.Df

variable (D : CutData M F q μ m Cs b L J)
local notation "ww" => actual M F q μ m b L J
include D

theorem CutData.top_small : (ww).rm ≤ (ww).ρ := by
  have k := D.scales.k
  have h := D.scales.rhi
  rcases le_or_gt (ww).rm 0 with m|m
  · linarith [D.scales.d,D.scales.hi]
  nlinarith

theorem CutData.K256 : (256:ℝ) ≤ F.X.P₀.K := by exact_mod_cast D.adm.x.kk.2.1

theorem CutData.r0 : 1024 ≤ q.r₀ := D.fund.large

/-- one opened cut with a priced interior -/
theorem CutData.step {a : Stage ww} {Fs : List FHG.Flag} {x : V3} {u κ : ℝ} {Q : Box}
    {e : Option FHG.Flag} {Fi : List (P84A.Offset × FHG.Flag)} {Fo : List FHG.Flag} {z : ℝ≥0∞}
    (rq : a.state.request Fs x) (hu : u ≤ (ww).ρ)
    (p : (a.ctx Fs).Opened x u Q) (s' : Fo.Sublist Fs) (sh : Share L J Q Fs Fi Fo)
    (ex : ∀ F' ∈ e, P84T.Nested L J Q 0 F')
    (bill : (ww).price a.G.E Fs + 6*chargesT a.A ((a.ctx Fs).window x u) Q +
      fullCharge Q ((a.ctx Fs).localGraph x u) - premiumT (localFlags L J Fi) ≤
        (ww).price p.valid.toCut.after.graph.E Fo + κ)
    (price : P84T.LocalPrice (prm M F q μ m) ⊤ 0 Fld.zero (Pref M F q μ L) Q
      ((a.ctx Fs).localGraph x u) (localFlags L J Fi) e z)
    (small : expE κ * z ≤ paid u) :
    (a.ctx Fs).single e x u Q ≤ paid u * a.limit := by
  obtain ⟨s,f,_,dr⟩ := Stage.request_drop D.top_small (by have := D.r0; change 0 ≤ q.r₀; linarith)
    (by linarith [D.scales.d,D.scales.hi]) rq
  have big : 1024*(F.X.P₀.K:ℝ) ≤ (ww).ρ := D.small.trans D.scales.hi
  have cl := retained_clear p.local_cut.place p.fit hu a.sep big
    (by change (0:ℝ) < F.X.P₀.K; linarith [D.K256]) D.wide D.per f
  have pr : P84T.Arena.Priced p e Fi (Fo++a.R) ((ww).price p.valid.toCut.after.graph.E Fo) κ z := by
    refine ⟨P84A.centered_of_cube p.local_cut.place p.period p.fit.cube
      (p.fit.side ▸ p.fit.low) (p.fit.side ▸ p.width),le_rfl,D.even,D.loose,
      share_append sh cl,ex,?_,price⟩
    have y0 : (a.ctx Fs).y.vec 2 = 0 := by
      change Fld.zero.vec 2 = 0
      rw [no_field]; rfl
    rw [y0,abs_zero,mul_zero,zero_mul,add_zero]
    exact bill
  refine P84T.Arena.contracted p (P84T.Soft.of D.pot) D.pot.meas pr small ?_
  rw [Stage.recut_amount s p s' trivial]
  exact budget_ge _ (Stage.recut_before s p s' trivial (dr p)) rfl

theorem CutData.regular (a : Stage ww) (Fs : List FHG.Flag) (x : V3) (rq : a.state.request Fs x)
    (F₀ : FHG.Flag) (hx : F₀.x = x) (law : ∑' ph, F₀.law ph = 1) (r : (F.X.P₀.B:ℝ) ≤ F₀.r)
    (lo : 3/2*q.Df ≤ F.X.P₀.K*F₀.r) (hi : F.X.P₀.K*F₀.r ≤ (ww).ρ) :
    a.fixed Fs x (some F₀) (F.X.P₀.K*F₀.r) := by
  intro Q p
  have K1 := D.K256
  have K0 : (0:ℝ) < F.X.P₀.K := by linarith
  have r1 : 1024 ≤ F₀.r := by
    by_contra h
    nlinarith [not_le.mp h,D.small]
  set u := (F.X.P₀.K:ℝ)*F₀.r with hu
  have ur : 256*F₀.r ≤ u := mul_le_mul_of_nonneg_right K1 (by linarith)
  have u0 : 0 ≤ u := by linarith
  obtain ⟨s,_,ap,_⟩ := Stage.request_drop D.top_small (by have := D.r0; change 0 ≤ q.r₀; linarith)
    (by linarith [D.scales.d,D.scales.hi]) rq
  have ok : FHG.FlagsOkT q.r₀ (ww).rm L J Fs := restricted a.ok s
  let G := (a.ctx Fs).localGraph x u
  have gr : FHGR.U.GraphOk Q G := a.A.graph_ok _ p.valid.toCut.cover
  let In := nested L J Q F.X.P₀.K u Fs
  let Fo := far L J Q Fs
  have w8 : 8*(ww).ρ ≤ (L:ℝ) := D.wide
  have rm8 : 8*(ww).rm ≤ (L:ℝ) := by linarith [D.top_small]
  by_cases ex : ∃ r : Record, Admitted (prm M F q μ m) ⊤ Q r ∧
      r.caps.Perm (FHG.capsOf P84T.actual Q G)
  swap
  · refine (P84T.Arena.single_zero (e:=some F₀) Q ?_).trans_le (zero_le _)
    rintro ⟨hh,ad⟩
    exact ex ⟨_,ad,List.Perm.of_eq (P84T.record_caps hh _ Q)⟩
  obtain ⟨r',ad,pr⟩ := ex
  have price := regular_price (Q:=Q) (G:=G) (Fi:=localFlags L J In) (F₀:=F₀) D.fund lo hi
    p.fit.cube p.fit.side gr (nested_unit ok u0) law
    (by
      intro z hz
      refine p.fit.deep (spot_mono ?_ (hx ▸ hz))
      have := mul_le_mul_of_nonneg_right D.adm.x.dd.2 u0
      linarith) r le_rfl
    (by nlinarith)
  have sv : expE (6*(chargesT a.A ((a.ctx Fs).window x u) Q:ℝ) + shield F.X.P₀*u^2) * _ ≤ _ :=
    regular_saving D.fund ad pr p.fit.cube p.fit.side lo
  have lost := P84T.dropped_load (P:=F.X.P₀) (by linarith) p.fit ok
    (by linarith [D.r0]) ap
  refine D.step (κ:=6*chargesT a.A ((a.ctx Fs).window x u) Q + shield F.X.P₀*u^2 -
      shift q.Λ Q G (localFlags L J In)) rq hi p List.filter_sublist
    (P84T.share_flags p.local_cut.place ok D.r0 rm8 D.per) ?_ ?_ price ?_
  · intro F' h
    cases h
    exact P84T.Arena.centre_nested p hx r1 ur
  · have cut := p.valid.toCut.count
    change _ + FHG.nFull Q G = a.G.E at cut
    have cutR : (p.valid.toCut.after.graph.E:ℝ) + FHG.nFull Q G = a.G.E := by exact_mod_cast cut
    have dv := P84T.divide_load (d:=L) (J:=J) (Q:=Q) (K:=F.X.P₀.K) (u:=u) (Fl:=Fs)
    have ul := unit_load (localFlags L J In)
    rw [housed_load] at ul
    unfold shift World.price
    rw [← cutR,ul]
    change -(q.Λ*_ - 1*load Fs) + _ + _ - _ ≤ -(q.Λ*_ - 1*load Fo) + _
    change load Fs = load Fo + load (In.map Prod.snd) + _ at dv
    linarith
  · refine le_trans (le_of_eq ?_) sv
    rw [← mul_assoc,← expE_add]
    congr 2
    ring

theorem CutData.first (a : Stage ww) (g : a.state.Gathered) (i : Fin a.state.net.n)
    (f : Far L J a.R (a.state.net.loc i) (60*(ww).ρ)) :
    a.fixed a.Fl (a.state.net.loc i) none (3/2*q.Df) := by
  intro Q p
  set x := a.state.net.loc i
  set u := 3/2*q.Df with hu
  have rq : a.state.request a.Fl x := .inr ⟨rfl,g,⟨i,rfl⟩,f⟩
  have hi : u ≤ (ww).ρ := D.scales.hi
  have ρ0 : 0 ≤ (ww).ρ := by linarith [D.scales.d,D.scales.hi]
  let G := (a.ctx a.Fl).localGraph x u
  have gr : FHGR.U.GraphOk Q G := a.A.graph_ok _ p.valid.toCut.cover
  have full : 0 < FHG.nFull Q G := P84T.Arena.mark_full (c:=a.ctx a.Fl) i p
  have w8 : 8*(ww).ρ ≤ (L:ℝ) := D.wide
  have rm8 : 8*(ww).rm ≤ (L:ℝ) := by linarith [D.top_small]
  have clear : ∀ F ∈ a.Fl, Clearly L J Q F := by
    intro F' m'
    have sc := a.ok.scale F' m'
    have r0 : 1024 ≤ F'.r := D.r0.trans sc.1
    refine P84T.far_clear p.local_cut.place ⟨a.ok.dom F' m',r0,by linarith [sc.2],D.per⟩ ?_
    rintro ⟨o,z,j,k⟩
    refine a.state.flag_disjoint g f m' ⟨o,spot_mono ?_ (spot_add (spot_swap (p.fit.close j)) k le_rfl)⟩
    have := D.top_small
    linarith [sc.2]
  have price := terminal_price (M:=M) (μ:=μ) (m:=m) (b:=b) (L:=L) (Q:=Q) (A:=a.A)
    (W:=(a.ctx a.Fl).window x u) D.fund hu p.fit.cube p.fit.side gr full
  refine D.step (Fi:=[]) (Fo:=a.Fl) (κ:=6*chargesT a.A ((a.ctx a.Fl).window x u) Q -
      shift q.Λ Q G []) rq hi p (List.Sublist.refl _)
    ⟨clear,by simp,fun h _ => by simp⟩ (by simp) ?_ price ?_
  · have cut := p.valid.toCut.count
    change _ + FHG.nFull Q G = a.G.E at cut
    have cutR : (p.valid.toCut.after.graph.E:ℝ) + FHG.nFull Q G = a.G.E := by exact_mod_cast cut
    unfold shift World.price
    rw [← cutR]
    change -(q.Λ*_ - _) + _ + _ - _ ≤ -(q.Λ*_ - _) + _
    have z₀ : premiumT (([]:List FHG.Flag)) = 0 := rfl
    have z₁ : fullCharge Q ((a.ctx a.Fl).localGraph x u) = fullCharge Q G := rfl
    simp only [List.map_nil,localFlags,z₀,z₁]
    linarith
  · rw [← mul_assoc,← mul_assoc,← expE_add,← expE_add]
    refine mul_le_of_le_one_left' ?_
    refine (expE_le (y:=0) (le_of_eq ?_)).trans (by simp [expE])
    change 6*(chargesT a.A ((a.ctx a.Fl).window x u) Q:ℝ) - shift q.Λ Q G [] + shift q.Λ Q G [] +
      -(6*(chargesT a.A ((a.ctx a.Fl).window x u) Q:ℝ)) = 0
    ring

theorem CutData.cuts : Stage.Cuts ww where
  regular := fun a Fs x rq F₀ hx law r lo hi => D.regular a Fs x rq F₀ hx law r lo hi
  first := fun a g i f => D.first a g i f

#print axioms CutData.cuts
end Model
end FH.P84R
