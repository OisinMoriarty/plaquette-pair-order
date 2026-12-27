import FH.RCB_Iteration

/-
Read the comparison with the Part G types, preserving the original law and exact premium.
-/


open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu

open FHG (Fix3 Par Thr Model Fld prm Rj Jd InI Pref)
open FHGR.U.W
open Classical
variable {rk : RankRule} {M : FHG.Model} {F : Fix3} {q : Par}
variable {μ m g D s C4 Cs C' Clow s₀ u : ℝ} {i j : ℕ} {t : Thr}

def currentCase (M : FHG.Model) (F : Fix3) (q : Par) (μ m : ℝ) (j : ℕ) (g D : ℝ) : Case :=
  ⟨prm M F q μ m,q.Df,q.Λ+1,q.r₀,FHGR.Hof g,FHGR.Hof g,M.pref F q μ j Fld.zero g,D⟩

theorem rate (g₀ : 0 ≤ g) (g₁ : g ≤ 1) : gOf (FHGR.Hof g) = g := by
  by_cases z : g=0
  · simp [FHGR.Hof,gOf,z]
  have m : 0 < g := lt_of_le_of_ne g₀ (Ne.symm z)
  have a : 1 ≤ 1/g := (le_div_iff₀ m).mpr (by simpa)
  rw [FHGR.Hof,if_neg z,gOf,if_neg ENNReal.ofReal_ne_top,FHG.er,
    ENNReal.toReal_ofReal (Real.log_nonneg a),Real.exp_neg,Real.exp_log (by positivity),_root_.one_div,inv_inv]

theorem act_rate (g₀ : 0 ≤ g) (g₁ : g ≤ 1) :
    (currentCase M F q μ m j g D).g = g := rate g₀ g₁

theorem pull_compare [FHGR.U.Item3] (g₀ : 0 ≤ g) (g₁ : g ≤ 1) 
    (w : ∀ D, Rj F q j ≤ D → D ≤ 2*Rj F q j →
      ClearAt rk (currentCase M F q μ m j g D)) :
    FHGR.U.LCa (pull rk) M F q μ m j g (q.Λ+1) 1 := by
  intro Q lam ext b l u h p d G Fl hg a y k z
  have f : ∀ i,Full Q (tG G) i := fun i => (full_eq Q G i).symm ▸ a i
  have m₁ : ∀ i,Q.deep (markAt ((tG G).node i)) (Q.s/6) := by
    intro i
    have e : markAt ((tG G).node i) = FHG.pt (G.node i) := by
      simp [markAt,tG,FHG.pt]
    rw [e];exact y i
  have m₂ : ∀ i ∈ Fl.map tF,Q.deep i.x (Q.s/6) := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hi
    exact z v hv
  have r := w _ l u Q lam (tX ext) b rfl h p (FH.T.U.extOk_iff.1 d) (tG G) (Fl.map tF)
    ((FH.T.U.graphOk_iff _ _).1 hg) f m₁ ((flagsOk_iff _ _ _ _ _).1 k) m₂
  unfold rawKernel Zo at r
  rw [act_rate g₀ g₁,zG_eq,zoF_eq] at r
  refine le_trans (le_of_eq ?_) (r.trans_eq ?_)
  · congr 1;funext fl
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun e _ => (prob_eq rk _ _ e ⟨Q,lam,G,fl,false⟩).symm
  unfold demand
  rw [List.map_map,one_mul]
  rfl
#print axioms pull_compare
end FH.RiskC
end

/-
Choose the width and stage cutoffs before all variable model parameters, ambient dimensions, pin rates and exteriors.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu

open FHG (Fix3 Par Thr Model Fld prm Rj Jd InI Pref)
open FHGR.U.W
open Classical
variable {rk : RankRule} {M : FHG.Model} {F : Fix3} {q : Par}
variable {μ m g D s C4 Cs C' Clow s₀ u : ℝ} {i j : ℕ} {t : Thr}

structure SetUp (M : FHG.Model) (F : Fix3) (q : Par) (s₀ C4 : ℝ) : Prop where
  base : (F.X.P₀.B:ℝ) ≤ 3/2*q.Df/F.X.P₀.K
  enough : ∀ u, 3/2*q.Df/F.X.P₀.K ≤ u → 
    Budget F.X.P₀ (2*M.cμ) C4 (provision F) u
  interval : s₀ ≤ 3/2*q.Df
  span : ∀ j, 3/2*q.Df ≤ Rj F q j/F.X.P₀.K
  start : ∀ j, 1 ≤ Rj F q j

theorem threshold (M : FHG.Model) (h : F.Ok) (s₀ C4 : ℝ) :
    ∃ t : Thr, ∀ q : Par, q.Ok F t → SetUp M F q s₀ C4 := by
  obtain ⟨y,w⟩ := eventually_atTop.1 (budget_late h (2*M.cμ) C4 (provision F))
  let K : ℝ := F.X.P₀.K
  have k₀ : 256 ≤ K := by unfold K; exact_mod_cast h.x.kk.2.1
  have k : 0 < K := by linarith
  refine ⟨⟨max s₀ (max y F.X.P₀.B*K),fun Df _ _ _ => max 1 (3/2*Df*K),1,one_pos⟩,
    fun q hq => ?_⟩
  have a : max s₀ (max y F.X.P₀.B*K) ≤ q.Df := hq.Df.1
  have b : max 1 (3/2*q.Df*K) ≤ q.R₀ := hq.R.2
  have d := hq.Df.2
  have z : max y (F.X.P₀.B:ℝ) ≤ 3/2*q.Df/K :=
    (le_div_iff₀ k).2 (by linarith [(max_le_iff.mp a).2])
  have r := max_le_iff.1 b
  have f : ∀ j, q.R₀ ≤ Rj F q j := FHGR.Rj_ge h (by linarith [r.1])
  exact ⟨(le_max_right ..).trans z,fun _ p => w _ ((le_max_left ..).trans (z.trans p)),
    by linarith [(max_le_iff.mp a).1], fun j => (le_div_iff₀ k).2 (r.2.trans (f j)),
    fun j => r.1.trans (f j)⟩

theorem charge_same : SameP F.X.P₀ (prm M F q μ m) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem slope (p : M.Ok) (h : F.Ok) (k : q.Ok F t) (d : 1 ≤ D) (x : InI M F q D μ) :
    FH.B.Stand (2*M.cμ) {prm M F q μ m with ν:=1} := by
  have b := p.pos.2.2.2.2
  have r : D^(-F.δμ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos d (by unfold FHG.Fix3.δμ;linarith [h.gpos])
  have z := mul_le_mul_of_nonneg_left r (mul_pos b k.e0.1).le
  have a : |μ| ≤ 2*M.cμ*q.ε₀ := by unfold InI at x;linarith
  exact ⟨k.e0.1.le,k.e0.2.1.trans (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg q.Λ])),
    a,zero_le_one,by norm_num⟩

theorem pin_same (P : Params) (u : ℝ) (y : 0 ≤ u) (H : ℝ≥0∞) : B9 P u H H := by
  refine ⟨?_,le_rfl⟩
  have m : er (1-u^(-P.δ)) ≤ 1 := ENNReal.ofReal_le_one.mpr 
    (sub_le_self _ (Real.rpow_nonneg y _))
  exact (mul_le_mul' m le_rfl).trans_eq (one_mul _)

theorem prepare (p : M.Ok) (h : F.Ok) (k : q.Ok F t) (d : 1 ≤ D) (x : InI M F q D μ)
    (tools : Tools rk) (f : SetUp M F q s₀ C4) (u₀ : Rj F q j ≤ u)
    (w : Weak q.ε₀ (M.pref F q μ j Fld.zero g))
    (b : ∀ v, 3/2*q.Df ≤ v → v ≤ u → Regular rk (currentCase M F q μ m j g u) F.X.d v)
    (l : Terminal (currentCase M F q μ m j g u) C4 (3/2*q.Df)) :
    Fund rk F (2*M.cμ) C4 (currentCase M F q μ m j g u) := by
  have a := (f.start j).trans u₀
  have y : Real.exp (2*(q.Λ+1-1)^2) ≤ q.r₀ := by rw [show q.Λ+1-1=q.Λ by ring];exact k.r
  exact ⟨h,tools,charge_same,w,slope p h k d x,k.Df.2,by
    change q.Df^4 ≤ q.Λ+1;linarith [k.Λ],y,pin_same _ _ (zero_le_one.trans a) _,f.base,
    fun v i => budget_same charge_same (f.enough v i),a,
    (f.span j).trans (div_le_div_of_nonneg_right u₀ (Nat.cast_nonneg _)),b,l⟩

#print axioms prepare
#print axioms threshold
end FH.RiskC
end

/-
Transport the regular part of the actual local input. At zero field its skew factor is exactly one for every path.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu

open FHG (Fix3 Par Thr Model Fld prm Rj Jd InI Pref)
open FHGR.U.W
open Classical
variable {rk : RankRule} {M : FHG.Model} {F : Fix3} {q : Par}
variable {μ m g D s C4 Cs C' Clow s₀ u : ℝ} {i j : ℕ} {t : Thr}

theorem skew_zero : FHG.skewF Fld.zero = fun _ => 1 := by
  funext fl;simp [FHG.skewF,Fld.zero]

theorem rate_regular [FHGR.U.Item3] (p : RankOk rk) (g₀ : 0 ≤ g) (g₁ : g ≤ 1)
    (z : 0 ≤ u) (lo : 3/2*q.Df ≤ u)
    (b : FHGR.U.Loc7 (pull rk) M F q Clow C' μ m j Fld.zero g u) :
    Regular rk (currentCase M F q μ m j g D) F.X.d u := by
  intro Q lam E G Fl e h hs a y ee hg k f t
  have m₀ := FH.W.capsNear_of p hg.toGraphOk hg.base a.2.2.1.2.1 y
  obtain ⟨E,rfl⟩ : ∃ x,tX x=E := ⟨_,tX_sX E⟩
  obtain ⟨G,rfl⟩ : ∃ x,tG x=G := ⟨_,tG_sG G⟩
  obtain ⟨Fl,rfl⟩ : ∃ x : List FHG.Flag,x.map tF=Fl := ⟨_,tFl_sFl Fl⟩
  obtain ⟨e,rfl⟩ : ∃ x,tF x=e := ⟨_,tF_sF e⟩
  have h₁ := (FH.T.U.graphOk_iff _ _).2 hg
  have h₂ := (flagsOk_iff _ _ _ _ _).2 f
  rw [capsOf_eq] at y
  have m₁ : ∀ i,q.Λ+1-u^(-F.X.P₀.δ) ≤ (G.edge i).charge :=
    fun i => (sub_le_self _ (Real.rpow_nonneg z _)).trans (k i)
  have a₁ := (b Q lam E h hs ⟨a,m₀⟩ (FH.T.U.extOk_iff.2 ee)).1 lo G Fl e y h₁ h₁.base
    m₁ h₂ t.law t.deep t.low t.short t.long
  have e₁ : Fld.zero.vec = 0 := by funext i;fin_cases i <;>rfl
  rw [FHGR.Zact_zero,FHGR.Zwact,e₁,skew_zero] at a₁
  simp only [one_mul] at a₁
  rw [act_rate g₀ g₁,zw_eq,Zo,zoF_eq]
  refine le_trans (le_of_eq ?_) (a₁.trans (mul_le_mul' ?_ le_rfl))
  · congr 1;funext fl
    exact prob_eq rk _ _ e ⟨Q,lam,G,fl,false⟩
  exact expE_le (le_add_of_nonneg_right (by norm_num [FH.U.τc]))

#print axioms rate_regular
end FH.RiskC
end

/-
The terminal price uses the absolute local constant and the genuine count power. There is no loss from dividing by small pin rates.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu

open FHG (Fix3 Par Thr Model Fld prm Rj Jd InI Pref)
open FHGR.U.W
open Classical
variable {rk : RankRule} {M : FHG.Model} {F : Fix3} {q : Par}
variable {μ m g D s C4 Cs C' Clow s₀ u : ℝ} {i j : ℕ} {t : Thr}

theorem power_price (g₀ : 0 < g) (g₁ : g ≤ 1) (n : ℕ) :
    expE (-((FHGR.Hof g).toReal * n)) = FHG.er g ^ n := by
  have a : Real.exp (-(FHGR.Hof g).toReal) = g := by
    have y := rate g₀.le g₁
    rw [gOf,if_neg (by simp [FHGR.Hof,g₀.ne',FHG.er])] at y
    exact y
  rw [expE,mul_comm,← mul_neg,Real.exp_nat_mul,a,er,FHG.er,ENNReal.ofReal_pow g₀.le]

theorem rate_terminal [FHGR.U.Item3] (p : F.Ok) (k : 1 ≤ q.Df) (g₀ : 0 < g) (g₁ : g ≤ 1)
    (b : FHGR.U.Loc7 (pull rk) M F q Clow C' μ m j Fld.zero g (3/2*q.Df)) :
    Terminal (currentCase M F q μ m j g D) |C'| (3/2*q.Df) := by
  intro Q lam h s a
  have i := (b Q lam .open_ h s a trivial).2.2 (by linarith)
  rw [FHGR.Zact_zero] at i
  have j₀ : 0 ≤ 3+7*F.σ := by unfold FHG.Fix3.σ;linarith [p.x.g11.1]
  have y : C' * q.Df^(3+7*F.σ) ≤ |C'| * (3/2*q.Df)^(3+7*F.σ) := by
    refine mul_le_mul (le_abs_self _) (Real.rpow_le_rpow (by linarith) (by linarith) j₀)
      (Real.rpow_nonneg (by linarith) _) (abs_nonneg _)
  rw [act_rate g₀.le g₁,sub_eq_add_neg,expE_add,debit]
  change expE _ * expE (-((FHGR.Hof g).toReal * (netCount Q lam).natAbs)) ≤
    Zo (prm M F q μ m) g 0 (M.pref F q μ j Fld.zero g) (tX .open_) Q lam
  rw [power_price g₀ g₁,Zo,zoF_eq]
  exact (mul_le_mul' (expE_le (neg_le_neg y)) le_rfl).trans i

#print axioms power_price
#print axioms rate_terminal
end FH.RiskC
end

/-
G.8 clearing at the actual nonzero rate. The local width bound and both constants are fixed before the stage and the external dimension.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu

open FHG (Fix3 Par Thr Model Fld prm Rj Jd InI Pref)
open FHGR.U.W
open Classical
variable {rk : RankRule} {M : FHG.Model} {F : Fix3} {q : Par}
variable {μ m g D s C4 Cs C' Clow s₀ u : ℝ} {i j : ℕ} {t : Thr}

theorem size_from_stage (h : F.Ok) (K : ℝ) 
    (r : Real.log (2+K)^F.M + 1 ≤ q.R₀) (p : 0 < q.R₀)
    (d : ℕ) (j₀ : j < Jd F q d) : K < d := by
  by_contra y
  have a := (FHGR.Rj_ge h p.le j).trans (FHGR.Rj_lt j₀)
  have m₀ : 0 ≤ F.M := by have := h.s;nlinarith [this.1,this.2.2.2.1]
  have d₀ : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have b : Real.log (2+d)^F.M ≤ Real.log (2+K)^F.M :=
    Real.rpow_le_rpow (Real.log_nonneg (by linarith))
      (Real.log_le_log (by linarith) (by linarith [not_lt.1 y])) m₀
  linarith

theorem positive_stage [FHGR.U.Item3] (p : M.Ok) (k : Tools rk)
    (h : C10zS (pull rk) M) (sh : Shapes M) :
    ClearS (pull rk) M := by
  intro F hF hτ s₀ Clow C'
  obtain ⟨t1,h₁⟩ := threshold M hF.ok s₀ |C'|
  obtain ⟨t2,h₂⟩ := weak_stage h sh (max 1 Clow) (lt_max_of_lt_left one_pos) F hF hτ
  obtain ⟨d0,hd0⟩ := log_pow_small hF.ok.gpos 0 two_pos
  let A := max 1 (d0:ℝ)
  refine ⟨(t1.sup t2).sup ⟨0,fun _ _ _ _ => Real.log (2+A)^F.M + 1,1,one_pos⟩,
    fun q hq μ m d j g hi hs hg hj prev loc => ?_⟩
  have r := R0_pos hq
  have y := size_from_stage hF.ok A hq.right.R.2 r d hj
  have d₁ := (le_max_left (1:ℝ) (d0:ℝ)).trans y.le
  have g₀ : 0 < g := (Real.exp_pos _).trans_le hg.1
  have g₁ : g ≤ 1 := by
    have a : d0 ≤ d := by exact_mod_cast (le_max_right (1:ℝ) (d0:ℝ)).trans y.le
    have b := hd0 d a
    rw [Real.rpow_zero,mul_one] at b
    exact hg.2.trans b
  have a := h₁ q hq.left.left
  have w := h₂ q hq.left.right μ m d j g d₁ hi hs g₀.le g₁
    (fun i u => FHGR.U.LC.mono (a.start i |>.trans' zero_le_one) (prev i u).1 (le_max_right _ _))
  refine pull_compare g₀.le g₁ (fun D x z => FH.RiskC.compare 
    (prepare p hF.ok hq d₁ hi k a x w ?_ ?_))
  · intro v vl vu
    have u₀ := hq.Df.2
    exact rate_regular k.rank g₀.le g₁ (by linarith) vl
      (loc v (a.interval.trans vl) (vu.trans z))
  exact rate_terminal hF.ok hq.Df.2 g₀ g₁
    (loc _ a.interval ((a.span j).trans ((div_le_self 
      (zero_le_one.trans (a.start j)) (by 
        exact_mod_cast (show 1 ≤ F.X.P₀.K by linarith [hF.ok.x.kk.2.1]))).trans (x.trans z))))
#print axioms positive_stage
end FH.RiskC
end
