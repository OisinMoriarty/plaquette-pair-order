/-
RQ_Ratio. The clause `ratio` of `C86Q.Final.ExactAt`: |pf/Zeff - 1| ≤ |Λ|^{-40}, at the actual parameters, N = J(L).
No probe and no `JetExact`: the comparison is that of the scalar partition function.
* `zexp_pf`   the exact doubled trace at zero field and zero pinning is `pf (τJ) (two Hmu)`;
* `ratio_st`  from the state `RZ.St` at N (g = 0), (C25) at N (`HY.TopR`) and 60 log(volume) ≤ R_N^ν;
* `ratio_at`  from the fields of `RZ.Known` and `Wire.Call`.
-/
import FH.C86Q_Final
import FH.C86Q_WireCall
import FH.W13L_Deep
import FH.RZ_Trace
import FH.RZ_Close
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.RQ
open Classical FH.PA FH.R6 FH.HI FH.AR FH.C
open FH.PB hiding stB prefTB prefB
open FH.RiskH.NP.Part (keep pot fam agrees)
open FH.RiskH.NP.General (chosen)
open FH.W13 FH.C86Z FH.C86Z.Physical FH.W13.Phys FH.W13.L.Phys
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI Jd)
local notation "er" => ENNReal.ofReal

theorem zexp_pf (D : Local) (ε μ ν : ℝ) (d J : ℕ) [NeZero d] (h2 : 2 ≤ d) (hor : Bool) :
    FH.P.ZexP D ε μ ν d J (FH.HY.ys 0 hor) 0 = pf (D.τ * J) (two (Hmu D d ε μ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hv : (FH.HY.ys 0 hor).v = 0 := rfl
  have hs : (FH.HY.ys 0 hor).s = 0 := rfl
  have hH : Herm (two (Hmu D (n+1) ε μ)) := FH.HX.two_he (Hmu_herm D (n+1) ε μ)
  have tn : two (-(Hmu D (n+1) ε μ)) = -two (Hmu D (n+1) ε μ) := by
    have := FH.P.two_smul' (-1 : ℂ) (Hmu D (n+1) ε μ)
    rw [neg_one_smul, neg_one_smul] at this; exact this.symm
  unfold FH.P.ZexP pf
  rw [hv, hs, FH.HY.KP_tor D ε μ 0 hor n h2, FH.HX.Pm.gexp_exp hH, tn, zero_mul, zero_mul, neg_zero, Real.exp_zero, one_mul,
    Complex.ofReal_zero, zero_smul, add_zero]
  congr 3
  ext i j
  simp [Matrix.smul_apply]

section pt
variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {d J : ℕ} [NeZero d] [NeZero J] {hor : Bool} {c : Cst} {R₀ : ℝ} {N : ℕ}

set_option maxHeartbeats 2000000 in
theorem ratio_st
    (S : FH.RZ.St b ε P d J hor 0 c R₀ N (stage c R₀ (init b ε P hor d J c.κ) N).1 (stage c R₀ (init b ε P hor d J c.κ) N).2)
    (hD : D.Good) (hε : 0 < ε) (ed : Even d) (d4 : 4 ≤ d) (hτ : P.τ = D.τ)
    (hT : FH.HY.TopR (pmC d J P hor) (Spn (famC (F0B b ε P hor d J c.κ 0))) 0 (stage c R₀ (init b ε P hor d J c.κ) N).1
      c.r₀ (c.Rj R₀ (N-1)) c.Ccl c.ccl)
    (hV : 60 * Real.log (vol d J) ≤ c.Rj R₀ N ^ c.ν) :
    0 < Interface.Zeff b ε P hor d J c R₀ N ∧
    |pf (D.τ * J) (two (Hmu D d ε P.μ)) / Interface.Zeff b ε P hor d J c R₀ N - 1| ≤ (Nn d ^ 40)⁻¹ := by
  have cov := FH.RiskH.NP.General.cover 0 d J P hor
  set Φ₀ := (stage c R₀ (init b ε P hor d J c.κ) N).1 with hΦ
  let M : PM := keep (pmC d J P hor) (chosen 0 d J)
  let Φ : Pot M := pot (chosen 0 d J) Φ₀
  have τ0 : 0 ≤ P.τ := hτ ▸ hD.τpos.le
  have V4 : 4 ≤ vol d J := vol4
  have n0 : ‖(0:FH.C.Fld)‖ ≤ c.del R₀ N := by rw [norm_zero]; exact (FH.PF.del_pos S.hc S.h1 N).le
  have w0 : ∀ ω, M.w 0 ω = 1 := fun ω => FH.HY.w_0 (J := J) P hor ω.1.1
  have tu : ∀ ω G, Φ.tot 0 ω G = Φ.on Finset.univ 0 ω G := fun ω G =>
    FH.PF.CN.tot_on (U := Φ) S.ne 0 ω G
  have en : ∀ ω G, ‖M.w 0 ω * Complex.exp (Φ.tot 0 ω G)‖ₑ = er (Real.exp (Φ.tot 0 ω G).re) := fun ω G => by
    rw [w0, one_mul, ← ofReal_norm, Complex.norm_exp]
  obtain ⟨⟨K0,hE0⟩,-⟩ := FH.PF.CN.abs_pre S.md S.hc S.h1 S.h2 S.pr S.ne S.m5 n0
  have mE : ∀ G, Measurable fun ω => ‖M.w 0 ω * Complex.exp (Φ.tot 0 ω G)‖ₑ := fun G =>
    (hE0.meas.comp (measurable_id.prodMk measurable_const)).enorm
  have Zt : FH.HY.Z00 M 0 Φ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hE0.bd ∅)
  have za : FH.HY.Z00 M 0 Φ = er (Interface.Zeff b ε P hor d J c R₀ N) := by
    have e2 : Interface.Zeff b ε P hor d J c R₀ N = ∫ ω : M.Hist, Real.exp (Φ.tot 0 ω ∅).re ∂M.mu 0 ∅ := by
      have q := (FH.RiskH.Part.int_val cov.ms (cov.mu ∅) fun ω : HB d J => ((Real.exp ((Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 ω ∅).re : ℝ) : ℂ)).symm
      have q1 := (integral_complex_ofReal (μ := (pmC d J P hor).mu 0 ∅) (f := fun ω : HB d J => Real.exp ((Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 ω ∅).re)).symm.trans
        (q.trans (integral_complex_ofReal (f := fun ω : M.Hist => Real.exp ((Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 ω.1 ∅).re)))
      refine (Complex.ofReal_injective q1).trans (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_))
      exact congrArg (fun z : ℂ => Real.exp z.re) (tu ω ∅).symm
    rw [e2]
    have m := mE ∅
    simp only [en] at m
    have m' : Measurable fun ω => Real.exp (Φ.tot 0 ω ∅).re := by
      have := m.ennreal_toReal
      simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using this
    have z : FH.HY.Z00 M 0 Φ = ∫⁻ ω, er (Real.exp (Φ.tot 0 ω ∅).re) ∂M.mu 0 ∅ := lintegral_congr fun ω => en ω ∅
    rw [z] at Zt ⊢
    refine (ofReal_integral_eq_lintegral_ofReal ⟨m'.aestronglyMeasurable,?_⟩ (ae_of_all _ fun ω => (Real.exp_pos _).le)).symm
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => (Real.exp_pos _).le)).2 (lt_top_iff_ne_top.2 Zt)
  have zb : FH.HY.Z00 (pmC d J P hor) 0 Φ₀ = FH.HY.Z00 M 0 Φ :=
    (FH.RiskH.Part.lint_val cov.ms (cov.mu ∅) (fun ω => ‖(pmC d J P hor).w 0 ω * Complex.exp (Φ₀.tot 0 ω ∅)‖ₑ)).symm
  have hT' : FH.HY.TopR M (Spn (M := pmC d J P hor) (famC (F0B b ε P hor d J c.κ 0))) 0 Φ c.r₀ (c.Rj R₀ (N-1)) c.Ccl c.ccl := by
    have := FH.RZ.GT.keep_major cov (0 : FH.C.Fld) hT
    rw [zb] at this
    exact this
  have κ1 : c.Ccl ≤ c.κ := by linarith [S.hc.k, le_max_left c.Ccl 0]
  have T := FH.HY.sum_le S.md S.ok S.hc S.h1 S.h2 S.pr S.ne S.m5 n0 κ1 (by linarith [S.hc.c0.1, S.hc.c0.2]) hT'
  -- the reference integral is real
  have y0 : FH.W.cx (FH.HY.ys 0 hor) = 0 := by
    rw [FH.HY.ys_cx]; funext i; fin_cases i <;> simp [FH.HY.e3]
  have mr := FH.RZ.mass_real S (y := FH.HY.ys 0 hor) rfl (by rw [y0]; exact n0) rfl
  have ml : ∫⁻ ω, ‖FH.CY.GT.expr P hor (FH.HY.ys 0 hor) Φ₀ ω ∅‖ₑ ∂muB P J 0 ∅ = FH.HY.Z00 M 0 Φ := by
    rw [← zb]; unfold FH.CY.GT.expr; rw [y0]; rfl
  rw [y0, ml, za] at mr
  have ex : Zrep Φ (fam (chosen 0 d J) (stage c R₀ (init b ε P hor d J c.κ) N).2) 0 =
      ((pf (D.τ * J) (two (Hmu D d ε P.μ)) : ℝ) : ℂ) := by
    refine (S.tr 0 n0).trans ?_
    have a := FH.PE.exact_allC b ε P hor d J hD hε ed d4 hτ (κ := c.κ) le_rfl (y := FH.HY.ys 0 hor) rfl (by simp [FH.HY.ys])
    rw [y0, zexp_pf D ε P.μ P.ν d J (by omega) hor] at a
    exact a
  have Ze0 : 0 ≤ Interface.Zeff b ε P hor d J c R₀ N := integral_nonneg fun _ => (Real.exp_pos _).le
  have Zp : 0 < Interface.Zeff b ε P hor d J c R₀ N := by
    refine lt_of_le_of_ne Ze0 fun h => ?_
    have : FH.HY.Z00 M 0 Φ = 0 := by rw [za, ← h, ENNReal.ofReal_zero]
    have low : er (Real.exp (-(vol d J))) ≤ FH.HY.Z00 M 0 Φ := by
      calc er (Real.exp (-(vol d J))) ≤ er (Real.exp (-(vol d J))) * M.mu 0 ∅ Set.univ :=
            le_mul_of_one_le_right' (FH.RiskH.NP.Spin.full cov (FH.HY.static_low (d := d) (J := J) P 0))
        _ = ∫⁻ ω, er (Real.exp (-(vol d J))) ∂M.mu 0 ∅ := (lintegral_const _).symm
        _ ≤ _ := lintegral_mono fun ω => by
          dsimp only; rw [en]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have := (Complex.abs_re_le_norm _).trans (FH.PF.CN.tot_bd S.hc S.h1 S.h2 S.pr.c17 S.pr.pot S.ne n0 ω ∅)
          exact (abs_le.1 this).1
    rw [this] at low
    exact absurd (le_antisymm low zero_le') (by simp [Real.exp_pos])
  refine ⟨Zp, ?_⟩
  set Z := Interface.Zeff b ε P hor d J c R₀ N with hZ
  set X := pf (D.τ * J) (two (Hmu D d ε P.μ)) with hX
  have e1 : ‖Zrep Φ (fam (chosen 0 d J) (stage c R₀ (init b ε P hor d J c.κ) N).2) 0 - FH.C.Zper M 0 Φ 0‖ₑ = er |X - Z| := by
    have mr' : FH.C.Zper M 0 Φ 0 = ((Z : ℝ) : ℂ) := by rw [← ENNReal.toReal_ofReal Ze0]; exact mr
    rw [ex, mr', ← Complex.ofReal_sub, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
  rw [e1, za, ← ENNReal.ofReal_add Ze0 (abs_nonneg _), ← ENNReal.ofReal_mul Ze0] at T
  have T := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 T
  have dc : 60 * Real.log (vol d J) ≤ c.lam R₀ N * 2 ^ N := hV.trans (FH.TR9.lam_ge S.hc S.h1 N)
  have sn := FH.W13.L.Phys.small_num (k := 1) zero_le_one (by linarith) (by linarith) dc
  have cd : ((Fintype.card M.Cell : ℕ) : ℝ) = vol d J := rfl
  rw [cd] at T
  have v12 : 1 ≤ vol d J ^ 12 := one_le_pow₀ (by linarith)
  have e0 : 0 ≤ Real.exp (vol d J * Real.exp (-(c.lam R₀ N * 2 ^ N))) - 1 := by
    linarith [Real.one_le_exp (show 0 ≤ vol d J * Real.exp (-(c.lam R₀ N * 2 ^ N)) by positivity)]
  have sn' : Real.exp (vol d J * Real.exp (-(c.lam R₀ N * 2 ^ N))) - 1 ≤ (Nn d ^ 40)⁻¹ := by
    refine le_trans ?_ (sn.trans FH.W13.L.Phys.nn_inv)
    rw [one_mul]; exact le_mul_of_one_le_left e0 v12
  have r : X / Z - 1 = (X - Z) / Z := by field_simp
  rw [r, abs_div, abs_of_pos Zp, div_le_iff₀ Zp]
  nlinarith [mul_le_mul_of_nonneg_left sn' Zp.le]
end pt

open FH.C86Q.Wire (Call Zc)
/-- the clause `ratio` with the quantifiers of `C86Q.Final.NeedExact` -/
def NeedRatio [FHGR.U.Item3] {D : Local} (rk : FHG.RankRule) (b : SBas D) (cst : CstF) (hor : Bool) : Prop :=
  ∀ c₀ Cβ : ℝ, 0 < c₀ → c₀ < Cβ → ∀ A : ℝ, 0 ≤ A →
    ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∃ t : Thr,
      ∀ q : Par, ∃ L1 : ℕ, ∀ ε, Par.Ok F t { q with ε := ε } →
        ∀ (L : ℕ) [NeZero L], L1 ≤ L → ∀ (μ m : ℝ) (n : ℕ) [NeZero (2*L*n)]
          (h : Call rk b cst hor F c₀ Cβ A { q with ε := ε } L μ m n),
          0 < Zc b cst hor F { q with ε := ε } L μ m n ∧
          |pf (D.τ * (2*L*n)) (two (Hmu D L ε μ)) / Zc b cst hor F { q with ε := ε } L μ m n - 1| ≤ (Nn L ^ 40)⁻¹

set_option maxHeartbeats 2000000 in
theorem ratio_at : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 : Fix3 → Thr},
    CstB6 Cf D cst t1 → FH.CN.CstLC D cst t1 → (∃ t, FH.RiskH.NP.SimplePath.TestBridge D b cst rk t) →
    (∀ A > 0, ∃ t, FH.CY.GT.TopBrL D b cst rk A t) →
    (∃ Clow > 0, FH.HY.LCin rk (FH.P.modelP D (prefB D b cst)) Clow) → ∀ hor, NeedRatio rk b cst hor := by
  obtain ⟨Cf, H⟩ := FH.RZ.stK
  refine ⟨fun v => max (Cf v) (CN.C40 v), fun {_ D} hD {b cst rk t1} h1 hLC l h5 hlc hor c₀ Cβ hc₀ hcβ A hA F hF hτ => ?_⟩
  have h1a : CstB6 Cf D cst t1 := FH.HY.CstB6.mono h1 (fun v => le_max_left _ _)
  have h1b : CstB6 CN.C40 D cst t1 := FH.HY.CstB6.mono h1 (fun v => le_max_right _ _)
  obtain ⟨t3, h3⟩ := FH.CT.cht hD b cst
  obtain ⟨_, l⟩ := l
  obtain ⟨_, h4⟩ := FH.RiskH.NP.SimplePath.of_test hD h1b h3 l
  obtain ⟨Clow, hCl, hlc⟩ := hlc
  obtain ⟨ts, H⟩ := H hD (b := b) (rk := rk) h1a hLC h4 Clow hCl
  obtain ⟨t5, h5⟩ := h5 Clow hCl
  obtain ⟨tl, hlc⟩ := hlc F hF hτ
  obtain ⟨Cv, -, hc⟩ := h1a
  obtain ⟨C4, -, hc⟩ := hc F hF hτ
  refine ⟨((ts F).sup (t5 F)).sup ((t1 F).sup (tl.sup ⟨0, fun _ _ _ _ => 1, 1, one_pos⟩)), fun q => ?_⟩
  by_cases hR : 1 ≤ q.R₀
  swap
  · exact ⟨0, fun ε ok => absurd ok.right.right.right.R.2 hR⟩
  obtain ⟨L1, hlc⟩ := hlc q
  obtain ⟨L2, HD⟩ := FH.W13.L.Phys.deep_at hF.ok hR 0 ((2 + |Cβ|) / D.τ)
  refine ⟨max L1 L2, fun ε ok L _ hL μ m n _ C => ?_⟩
  have LC := hlc ε ok.right.right.left L inferInstance C.even ((le_max_left _ _).trans hL) μ m C.mu C.ini C.sub C.top C.pot
  have K1 : 1 ≤ Jd F q L := C.stage
  have L1' : (1:ℝ) ≤ L := by exact_mod_cast (by have := C.four; omega : 1 ≤ L)
  have LJ : (L:ℝ) ≤ (2*L*n : ℕ) := by
    have : L ≤ 2*L*n := by nlinarith [C.pos]
    exact_mod_cast this
  have sz := C.size (Jd F q L - 1) (show Jd F q L - 1 < Jd F q L by omega)
  have S := H F hF hτ _ ok.left.left μ m L (Jd F q L - 1) 0 L1' C.ini C.sub le_rfl zero_le_one L (2*L*n) C.even ⟨L*n, by ring⟩
    sz (sz.trans LJ) (fun k hk => LC k (by change k < Jd F q L; omega)) (Jd F q L) (by omega) hor
  have T := h5 F hF hτ _ ok.left.right μ m L C.even C.ini C.sub K1 sz LC C.top.1 (2*L*n) ⟨n, rfl⟩ hor
  obtain ⟨⟨⟨-, -, -⟩, eϱ, eν, -⟩, -⟩ := hc _ ok.right.left
  have dp := (HD L ((le_max_right _ _).trans hL) (2*L*n) (FH.W13.L.Phys.side_le hD.τpos (by have := C.four; omega) (by push_cast; exact C.range))).2
  have eR : (cq cst F q).Rj q.R₀ (Jd F q L) = FHG.Rj F q (Jd F q L) := by
    have eϱ' : (cq cst F q).ϱ = F.rh := eϱ
    unfold Cst.Rj FHG.Rj; rw [eϱ']
  have eν' : (cq cst F q).ν = F.νt := eν
  have R := ratio_st S hD ok.left.left.e.1 C.even C.four hτ T (by
    change _ ≤ (cq cst F q).Rj q.R₀ (Jd F q L) ^ (cq cst F q).ν
    rw [eR, eν']; exact dp)
  have ej : D.τ * ((2*L*n : ℕ) : ℝ) = D.τ * (2*L*n) := by push_cast; ring
  rw [ej] at R
  exact R

/-- in the form of `C86Q.Final.NeedExactU` -/
theorem ratioU (hor : Bool) : FH.C86Q.Final.ForAll fun I D hD cst => @NeedRatio I D FH.RZ.RK (FH.RZ.bs hD) cst hor := by
  obtain ⟨Cf, H⟩ := ratio_at
  refine ⟨Cf, fun T D hD cst S K ru => ?_⟩
  obtain ⟨t, h1, h2⟩ := S.cb
  letI := FH.R5.item3 T
  exact H hD h1 h2 K.lcb K.topL K.lcin hor
#print axioms zexp_pf
#print axioms ratio_st
#print axioms ratio_at
#print axioms ratioU
end FH.RQ
