import FH.P84T_Short

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T
open FH FH.HX.U FH.RiskT FH.HI FH.PA FH.R6 FH.P
open FHG (Fld tvol Fix3 Par Thr Model prm Rj Jd topR TorOk InI)
open FHGR.U.W
open Classical
variable {P : Params} {d J : ℕ} {g K μ m Clow Cy : ℝ} {y : Fld} {Φ : FHG.MPot}
  {rk : FHG.RankRule} {H : ℝ≥0∞} {M : Model} {F : Fix3} {q : Par} {t : Thr}

def needed (F : Fix3) (K : ℝ) :=
  max K (ratioCost F.X.P₀.τ * F.Cp * K^3)

theorem short (hr : Range (prm M F q μ m) g y Φ d J)
    (hF : F.Ok) (ht : TorOk F d J) (hq : q.Ok F t)
    (large : needed F K ≤ q.Df) (small : (d:ℝ) ≤ K * q.Df) :
    FHGR.U.C25 rk (prm M F q μ m) H g y Φ q.r₀ (topR F q d) (q.Λ+1) 1 d J := by
  have a := hq.Df.2
  have b : 0 ≤ q.Df := by linarith
  obtain ⟨k,p⟩ := max_le_iff.mp large
  apply paid hr
  · have u : (d:ℝ) ≤ q.Df^2 := small.trans (by rw [pow_two]; gcongr)
    have v : q.Df^2 ≤ q.Df^4 := pow_le_pow_right₀ a (by decide)
    have l : 1 ≤ q.Λ := (one_le_pow₀ a).trans hq.Λ
    exact lt_of_lt_of_le (by nlinarith [hq.Λ,Real.add_one_le_exp (2*q.Λ^2)]) hq.r
  change ratioCost F.X.P₀.τ * tvol d J ≤ _
  have r : 0 ≤ ratioCost F.X.P₀.τ := by unfold ratioCost upperCost baseCost; positivity
  have cp : 0 ≤ F.Cp := by linarith [hF.cp]
  calc
    _ ≤ ratioCost F.X.P₀.τ * ((K*q.Df)^2 * (F.Cp * (K*q.Df))) := by
      unfold tvol
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ (by positivity) small 2)
          (ht.2.2.2.trans (mul_le_mul_of_nonneg_left small cp)) (by positivity) (by positivity)) r
    _ = ratioCost F.X.P₀.τ * F.Cp * K^3 * q.Df^3 := by ring
    _ ≤ q.Df * q.Df^3 := mul_le_mul_of_nonneg_right p (by positivity)
    _ = q.Df^4 := by ring
    _ ≤ q.Λ := hq.Λ

variable [FHGR.U.Item3]
def Prior (rk : FHG.RankRule) (M : Model) (F : Fix3) (q : Par)
    (μ m g Clow : ℝ) (d : ℕ) :=
  ∀ i < Jd F q d, FHGR.U.LC rk M F q μ m i g (q.Λ + 1) 1 Clow ∧
    FHGR.U.LC rk M F q μ m i 0 (q.Λ + 1) 1 Clow

structure Stage (M : Model) (F : Fix3) (q : Par) (μ m g : ℝ) (y : Fld) (d J : ℕ) : Prop where
  range : Range (prm M F q μ m) g y (M.pref F q μ (Jd F q d) y g) d J
  ready : Ready (prm M F q μ m) g y (M.pref F q μ (Jd F q d) y g)

variable {Cf : ℝ → ℝ} {D : Local} {b : SBas D} {cst : CstF} {t1 : Fix3 → Thr}
local notation "M₀" => modelP D (prefB D b cst)

theorem stage (hD : D.Good) (hc : CstB6 Cf D cst t1)
    (cy : C10T rk M₀) (hf : FHGR.U.Adm3 F) (hτ : F.X.P₀.τ = D.τ) (Clow : ℝ) :
    ∃ t : Thr, ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t →
    ∀ μ m (d J : ℕ) g (y : Fld), d0 ≤ d → TorOk F d J → InI M₀ F q d μ →
    FHG.Sub M₀ q.ε μ m → FHGR.G11 F d g → y.nm ≤ Cy * (d:ℝ)^(-F.γ) →
    Prior rk M₀ F q μ m g Clow d → Stage M₀ F q μ m g y d J := by
  obtain ⟨C,t₁,h₁⟩ := c10y_of cy (max 1 Clow) (lt_max_of_lt_left one_pos) F hf hτ
  obtain ⟨t₂,h₂⟩ := real_shapes (b:=b) hD hc F hf hτ
  obtain ⟨t₃,h₃⟩ := sum_stages hf C
  obtain ⟨t₄,h₄⟩ := FH.HX.Ex.prm_bd hD (prefB D b cst)
  refine ⟨(t₁.sup t₂).sup (t₃.sup t₄),fun Cy hy => ?_⟩
  obtain ⟨d1,p⟩ := h₁ Cy hy
  obtain ⟨d2,v⟩ := log_pow_small hf.ok.gpos 0 (show 0 < 4 by norm_num)
  obtain ⟨d3,w⟩ := log_pow_small hf.ok.gpos 0 (show 0 < 16*Cy by positivity)
  refine ⟨max (max d1 d2) (max d3 1),fun q hq μ m d J g y hd ht hi hs hg hY hl => ?_⟩
  simp only [max_le_iff] at hd
  have vp := v d hd.1.2
  have wp := w d hd.2.1
  rw [Real.rpow_zero,mul_one] at vp wp
  have d₀ : (1:ℝ) ≤ d := by exact_mod_cast hd.2.2
  have g₀ : 0 < g := (Real.exp_pos _).trans_le hg.1
  have g₁ : g < 1 := by linarith [hg.2]
  obtain ⟨ε₀,ε₁,hμ,hν⟩ := h₄ F hf q hq.right.right _ μ m d₀ hi hs
  obtain ⟨z,u⟩ := h₂ q hq.left.right μ m _ g d₀ hi hs g₀.le g₁.le y
  have a := h₃ q hq.right.left _ _ _ _ (Jd F q d) z (u _) (fun i li =>
    p q hq.left.left μ m d i g y hd.1.1 hi hs hg li hY fun k hk =>
      FHGR.U.LC.mono (Rj_pos hf.ok (R0_pos hq) k).le (hl k (hk.trans_lt li)).1 (le_max_right ..))
  exact ⟨⟨hd.2.2,lt_of_lt_of_le hd.2.2 ht.2.2.1,show |μ| ≤ 2 by linarith,hν,by linarith,
    ⟨q.ε₀,ε₁,⟨a.norm,a.meas⟩⟩,g₀.le,g₁.le⟩,⟨hμ,hν,ε₀,g₀,g₁,by linarith,a⟩⟩

abbrev rank := FH.T.pull (FH.W.rkF (FH.K.rkK FH.b₀))

/-- Short-period branch for the actual rank and model. K may be chosen after F. -/
theorem short_actual (hD : D.Good) (hc : CstB6 Cf D cst t1)
    (cy : C10T rank M₀) (hf : FHGR.U.Adm3 F) (hτ : F.X.P₀.τ = D.τ) (Clow K : ℝ) :
    ∃ t : Thr, ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t →
    ∀ μ m (d J : ℕ) g (y : Fld), d0 ≤ d → TorOk F d J → InI M₀ F q d μ →
    FHG.Sub M₀ q.ε μ m → FHGR.G11 F d g → y.nm ≤ Cy * (d:ℝ)^(-F.γ) →
    Prior rank M₀ F q μ m g Clow d → (d:ℝ) ≤ K*q.Df →
    FHGR.U.C25 rank (prm M₀ F q μ m) (FHGR.Hof g) g y
      ((M₀).pref F q μ (Jd F q d) y g) q.r₀ (topR F q d) (q.Λ+1) 1 d J := by
  obtain ⟨t,s⟩ := stage hD hc cy hf hτ Clow
  refine ⟨t.sup ⟨needed F K,fun _ _ _ _ => 0,1,one_pos⟩,fun Cy hp => ?_⟩
  obtain ⟨d0,v⟩ := s Cy hp
  refine ⟨d0,fun q hq μ m d J g y hd ht hi hs hg hy hl small =>
    short (v q hq.left μ m d J g y hd ht hi hs hg hy hl).range hf.ok ht hq hq.right.Df.1 small⟩

#print axioms short
#print axioms stage
#print axioms short_actual
end P84T
