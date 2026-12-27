/-
FH.TR9_All: **the field `trace`** (`trace_of`): Theorem G.9(b), exact trace against the reference partition function: positivity, value, first derivatives in the fields.
CONDITIONAL on `LCbrS` (the field `lcb`, by `lcb_iff_c12`) and `NeedShift` (named in FH.CY_NeedShift). (C25) is a premise of `TraceB`; the fields `top`, `topBr` are not used. No axioms, no `sorry`.
-/
import FH.TR9_Zero
import FH.TR9_Stage
import FH.TR9_Num
import FH.CT_Chart
import FH.HY_All
open MeasureTheory
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.TR9
open FH.R6 FH.C FH.HI FH.PA
open FH.R6.CN
open FH.CN (CstLC LCbrS)
open FH.PB (Spn F0B)
open FHG (Fix3 Par Thr Jd Rj G11 TorOk InI)
open FHGR.U (Adm3)
open FH.CY.GT (expr NeedShift SmallField)
lemma cx_nm (h : FHG.Fld) (n : h.nm ≤ 1) : ‖FH.W.cx h‖ ≤ 1 := (FHGR.U.R3.cx_le h).trans n
lemma small_cx {f : FHG.Fld} (h : ‖FH.W.cx f‖ ≤ 1 / 6) : SmallField f := by
  have k : ∀ i, ‖FH.W.cx f i‖ ≤ 1 / 6 := fun i => (norm_le_pi_norm _ i).trans h
  have a0 := k 0; have a1 := k 1; have a2 := k 2; have a3 := k 3
  simp only [FH.W.cx, Matrix.cons_val, Complex.norm_real, Real.norm_eq_abs] at a0 a1 a2 a3
  refine ⟨by linarith, fun i => ?_⟩
  fin_cases i <;> simp [FHG.Fld.vec] <;> linarith
variable [FHGR.U.Item3]
/-- what `torus` gives, in the form of `TraceB` -/
theorem finish {Ze : ℝ → ℝ} {Z : ℝ → ℝ≥0∞} {V η a θ C Cp : ℝ} (h32 : 32 / θ * η ≤ a) (θ0 : 0 < θ) (θ1 : θ ≤ 1) (η0 : 0 ≤ η) (hC : 24 / θ ≤ C) (C0 : 0 ≤ C) (cp : 1 ≤ Cp)
    (h : 0 < Ze 0 ∧ Z 0 ≠ 0 ∧ Z 0 ≠ ⊤ ∧ |Ze 0 - (Z 0).toReal| ≤ η * (Z 0).toReal ∧ |deriv (fun x => Real.log (Ze x) / V) 0 - deriv (fun x => Real.log (Z x).toReal / V) 0| ≤ 32 / θ * η ∧ |deriv (fun x => Real.log (Ze x) / V) 0| ≤ 24 / θ) :
    0 < Ze 0 ∧ Z 0 ≠ 0 ∧ Z 0 ≠ ⊤ ∧ |Ze 0 / (Z 0).toReal - 1| ≤ a ∧
    |deriv (fun x => Real.log (Ze x) / V) 0 - deriv (fun x => Real.log (Z x).toReal / V) 0| ≤ a ∧ |deriv (fun x => Real.log (Ze x) / V) 0| ≤ C * Cp := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have p := ENNReal.toReal_pos h2 h3
  refine ⟨h1, h2, h3, ?_, h5.trans h32, h6.trans (hC.trans (le_mul_of_one_le_right C0 cp))⟩
  have e : Ze 0 / (Z 0).toReal - 1 = (Ze 0 - (Z 0).toReal) / (Z 0).toReal := by field_simp
  rw [e, abs_div, abs_of_pos p, div_le_iff₀ p]
  refine h4.trans (mul_le_mul_of_nonneg_right ((le_mul_of_one_le_left η0 ?_).trans h32) p.le)
  rw [le_div_iff₀ θ0]; linarith
set_option maxHeartbeats 3000000 in
omit [FHGR.U.Item3] in
/-- **the field `trace`** -/
theorem trace_of : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t4 t5 : Fix3 → Thr},
    CstB6 Cf D cst t1 → CstLC D cst t1 → LCbrS D b cst rk t4 → NeedShift D b cst t5 → FHGR.U.TraceB rk (FH.P.modelP D (prefB D b cst)) := by
  classical
  obtain ⟨Cf, H⟩ := stK
  refine ⟨fun v => max (Cf v) (FH.R6.CN.C40 v), fun {_ D} hD {b cst rk t1 t4 t5} h1 hLC h4 hS => ?_⟩
  have h1a : CstB6 Cf D cst t1 := FH.HY.CstB6.mono h1 (fun v => le_max_left _ _)
  have h1b : CstB6 FH.R6.CN.C40 D cst t1 := FH.HY.CstB6.mono h1 (fun v => le_max_right _ _)
  obtain ⟨t3, hch⟩ := FH.CT.cht hD b cst
  have H := H hD (b := b) (rk := rk) h1a hLC h4
  have τ0 : 0 ≤ D.τ := hD.τpos.le
  set θ := tht D.τ with hθ
  have θ0 : 0 < θ := tht_pos τ0
  have θ2 : θ ≤ 1 / 92 := tht_le τ0
  refine ⟨24 / θ, by positivity, fun F hF hτ Clow hCl => ?_⟩
  obtain ⟨ts, H⟩ := H Clow hCl
  obtain ⟨tt, T⟩ := tilt2 (rk := rk) hD h1b hLC hch h4 hS Clow hCl
  obtain ⟨tz, Z0⟩ := st0 (b := b) hD h1a
  obtain ⟨Cv, -, hc⟩ := h1a
  let E : Cst → ℝ := fun c => if h : c.Ok then (FH.PF.e2_small h 1 one_pos).choose else 0
  refine ⟨(((t1 F).sup (ts F)).sup ((tt F).sup (tz F))).sup ⟨10, fun a b r e => max (E (cst F a b r e)) (1 / (thin (cst F a b r e) (Clow + 1)).cs), 1, one_pos⟩, fun Cy hCy n => ?_⟩
  obtain ⟨d1, d14, hnum⟩ := num F hF.ok n θ0 (by linarith)
  obtain ⟨d2, hroom⟩ := room F hF.ok Cy hCy
  refine ⟨max d1 d2, fun q hq μ m d J hd htor hi hs hl h25 g y hg hy => ?_⟩
  have hnum := hnum d ((le_max_left _ _).trans hd)
  obtain ⟨r1, r2, r3, r4, r5⟩ := hroom d ((le_max_right _ _).trans hd)
  have d4 : 4 ≤ d := d14.trans ((le_max_left _ _).trans hd)
  obtain ⟨ed, eJ, dJ, hJ⟩ := id htor
  haveI : NeZero d := ⟨by omega⟩
  haveI : NeZero J := ⟨by omega⟩
  have dJ' : (d:ℝ) ≤ J := by exact_mod_cast dJ
  have dr1 : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have Jp : (0:ℝ) < J := by linarith
  have dp : (0:ℝ) < d := by linarith
  obtain ⟨C4, -, hc⟩ := hc F hF hτ
  obtain ⟨⟨⟨c1, -, -⟩, eϱ, eν, -, er, -⟩, -⟩ := hc q hq.left.left.left
  have hcl := hLC F hF hτ q hq.left.left.left
  have hbig := hq.right.R.2
  have b1 := (le_max_left _ _).trans hbig
  have b2 := (le_max_right _ _).trans hbig
  change E (cq cst F q) ≤ q.R₀ at b1
  change 1 / (thin (cq cst F q) (Clow + 1)).cs ≤ q.R₀ at b2
  set c := cq cst F q with hcdef
  have g0 : 0 ≤ g := (Real.exp_pos _).le.trans hg.1
  have g1 : g ≤ 1 := hg.2.trans r2
  have hi' : InI (FH.P.modelP0 D) F q d μ := hi
  have hs' : FHG.Sub (FH.P.modelP0 D) q.ε μ m := hs
  have hr3 := FH.CY.GT.flag_large hq hq.right.Df.1
  have hΛ : 0 ≤ q.Λ + 1 := by
    have : 0 ≤ q.Λ := (by positivity : (0:ℝ) ≤ q.Df ^ 4).trans hq.Λ
    linarith
  set L := Real.log (2 + (d:ℝ)) ^ F.M with hL
  have cy : ‖FH.W.cx y‖ ≤ Cy * (d:ℝ) ^ (-F.γ) := (FHGR.U.R3.cx_le y).trans hy
  obtain ⟨⟨hb1, hb2⟩, -⟩ := Z0 F hF hτ q hq.left.right.right μ m d g dr1 hi' hs' g0 g1 d J y.hor ed d4
  have hε := hq.e.1
  have cRC : ((Fintype.card (RC d J) : ℕ) : ℝ) = 4 * ((d:ℝ) ^ 2 * J) := card_RC d J
  -- the radius
  have ρ1 : θ / FHG.tvol d J ≤ 1 / 92 / d := by
    rw [div_le_div_iff₀ (by unfold FHG.tvol; positivity) (by linarith)]
    have : (d:ℝ) ≤ FHG.tvol d J := by unfold FHG.tvol; nlinarith
    exact mul_le_mul θ2 this (by linarith) (by norm_num)
  have ρ0 : 0 < θ / FHG.tvol d J := by
    have : 0 < FHG.tvol d J := by unfold FHG.tvol; positivity
    positivity
  have Rp : 0 < q.R₀ := by linarith [hq.R.1]
  have R1 : 1 ≤ q.R₀ := by linarith [hq.R.1]
  have eR : ∀ j, c.Rj q.R₀ j = Rj F q j := fun j => by unfold Cst.Rj FHG.Rj; rw [eϱ]
  have top := FHGR.U.Rj_mem hF.ok Rp (d:ℝ)
  have pe : ∀ y' : FHG.Fld, (FH.P.modelP D (prefB D b cst)).pref F q μ (Jd F q d) y' g = prefB D b cst F q μ m (Jd F q d) y' g := fun y' => FH.P.modelP_pref hs F _ y' g
  have hη := hnum c q.R₀ (Jd F q d) c1 R1 eν (by rw [eR]; exact top) J hJ
  have h25 := h25 g y hg hy
  rw [pe] at h25
  set K := Jd F q d with hK
  set η := Real.exp (Fintype.card (RC d J) * Real.exp (-(c.lam q.R₀ K * 2 ^ K))) - 1 with hηd
  rw [← cRC] at hη
  have η0 : 0 ≤ η := by linarith [Real.one_le_exp (show 0 ≤ (Fintype.card (RC d J) : ℝ) * Real.exp (-(c.lam q.R₀ K * 2 ^ K)) by positivity)]
  have an : (d:ℝ) ^ (-(n:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos dr1 (by simp)
  have η2 : η ≤ 1 / 2 := by
    have a : 32 / θ * η ≤ 1 := hη.trans an
    have b : 2 ≤ 32 / θ := by rw [le_div_iff₀ θ0]; linarith
    nlinarith
  -- it is enough to have the conclusion of `torus` for every direction
  let Zf : FHG.Fld → ℝ≥0∞ := fun y' => FHG.Zper (Pm' D F q μ m) g y' (prefB D b cst F q μ m K y' g) d J
  have suff : (∀ h : FHG.Fld, h.nm ≤ 1 → h.hor = y.hor → 0 < FH.P.ZexP D q.ε μ (2 * m) d J y g ∧ Zf (y.add h 0) ≠ 0 ∧ Zf (y.add h 0) ≠ ⊤ ∧
      |FH.P.ZexP D q.ε μ (2 * m) d J y g - (Zf (y.add h 0)).toReal| ≤ η * (Zf (y.add h 0)).toReal ∧
      |deriv (fun x => Real.log (FH.P.ZexP D q.ε μ (2 * m) d J (y.add h x) g) / FHG.tvol d J) 0 - deriv (fun x => Real.log (Zf (y.add h x)).toReal / FHG.tvol d J) 0| ≤ 32 / θ * η ∧
      |deriv (fun x => Real.log (FH.P.ZexP D q.ε μ (2 * m) d J (y.add h x) g) / FHG.tvol d J) 0| ≤ 24 / θ) →
      0 < FH.P.ZexP D q.ε μ (2 * m) d J y g ∧ Zf y ≠ 0 ∧ Zf y ≠ ⊤ ∧ |FH.P.ZexP D q.ε μ (2 * m) d J y g / (Zf y).toReal - 1| ≤ (d:ℝ) ^ (-(n:ℝ)) ∧
      ∀ h : FHG.Fld, h.nm ≤ 1 → h.hor = y.hor →
        |deriv (fun x => Real.log (FH.P.ZexP D q.ε μ (2 * m) d J (y.add h x) g) / FHG.tvol d J) 0 - deriv (fun x => Real.log (Zf (y.add h x)).toReal / FHG.tvol d J) 0| ≤ (d:ℝ) ^ (-(n:ℝ)) ∧
        |deriv (fun x => Real.log (FH.P.ZexP D q.ε μ (2 * m) d J (y.add h x) g) / FHG.tvol d J) 0| ≤ 24 / θ * F.Cp := fun h => by
    have fin : ∀ h' : FHG.Fld, h'.nm ≤ 1 → h'.hor = y.hor → _ := fun h' n' o' =>
      finish (Ze := fun x => FH.P.ZexP D q.ε μ (2 * m) d J (y.add h' x) g) (Z := fun x => Zf (y.add h' x)) (V := FHG.tvol d J) hη θ0 (by linarith) η0 (le_refl (24 / θ)) (by positivity) hF.ok.cp (by simpa only [add_zero'] using h h' n' o')
    obtain ⟨a1, a2, a3, a4, -⟩ := fin ⟨0, 0, 0, 0, y.hor⟩ (by simp [FHG.Fld.nm]) rfl
    simp only [add_zero'] at a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4, fun h' n' o' => (fin h' n' o').2.2.2.2⟩
  have goal := suff fun h n1 o => ?_
  · obtain ⟨a1, a2, a3, a4, a5⟩ := goal
    have ez : ∀ y', FHG.ZPhi (FH.P.modelP D (prefB D b cst)) F q μ m d J y' g = Zf y' := fun y' => by
      unfold FHG.ZPhi; rw [pe]; rfl
    unfold FHG.Pd FHGR.PPhi
    simp only [ez]
    exact ⟨a1, a2, a3, a4, a5⟩
  have cn : ∀ x : ℝ, |x| < θ / FHG.tvol d J → ‖FH.W.cx (y.add h x)‖ ≤ ‖FH.W.cx y‖ + θ / FHG.tvol d J := fun x hx => by
    rw [cx_add]; refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cx_nm h n1)).trans hx.le
  have ρ3 : θ / FHG.tvol d J ≤ 1 / 92 := ρ1.trans (div_le_self (by norm_num) dr1)
  have sm : ∀ x : ℝ, |x| < θ / FHG.tvol d J → SmallField (y.add h x) := fun x hx => small_cx ((cn x hx).trans (by linarith))
  have θe : tht (Pm' D F q μ m).τ = θ := congrArg tht hτ
  have Pτ : (Pm' D F q μ m).τ = D.τ := hτ
  have τ1 : 0 ≤ (Pm' D F q μ m).τ := by rw [Pτ]; exact τ0
  have sy : SmallField y := small_cx (by linarith)
  have L2 : q.Λ + 1 + 1 ≤ c.Ccl := by linarith [hcl.1]
  rcases Nat.eq_zero_or_pos K with k0 | k1
  · -- no stage
    obtain ⟨-, S⟩ := Z0 F hF hτ q hq.left.right.right μ m d g dr1 hi' hs' g0 g1 d J y.hor ed d4
    have dz : (c8 c).del q.R₀ 0 = 1 / 8 := rfl
    have zero : ∀ y' X h mk, prefB D b cst F q μ m K y' g X h mk = 0 := fun y' X h mk => by rw [k0]; exact prefB_zero y' g X h mk
    have tr0 : FHG.topR F q d = 0 := by unfold FHG.topR; rw [if_pos k0]
    rw [tr0] at h25
    have mj := major0 S hD τ1 (by omega) g0 g1 sy rfl (by rw [dz]; linarith) (zero y) hΛ L2 hcl.2.1 h25 hr3
    have k := torus S hD hε ed d4 hτ hb1 hb2 g0 g1 rfl o (cx_nm h n1) (by rw [dz]; linarith) (by unfold FH.PF.e2S; simp) (by rw [dz, θe]; linarith) (r₁ := 0) (fun a i => i.elim)
      (Z := fun x => Zf (y.add h x)) (by simp only [add_zero']; rw [show (c8 c).r₀ = q.r₀ from er]; exact mj)
      (fun x hx => by
        rw [θe] at hx
        exact mass0 S τ1 (by omega) g0 g1 (sm x hx) rfl (by rw [dz]; linarith [cn x hx]) (zero _)) (η := η) (by rw [hηd, k0]; rfl) η2
    rw [θe] at k; exact k
  · -- at least one stage
    have hlog : Rj F q (K - 1) ≤ L := FHGR.Rj_lt (F := F) (q := q) (d := (d:ℝ)) (show K - 1 < Jd F q d by omega)
    have hρ : 1 < F.rh := hF.ok.s.2.1
    have RK : q.R₀ ≤ Rj F q (K - 1) := FHGR.Rj_ge hF.ok (by linarith) _
    have hsz : 200 * Rj F q (K - 1) ≤ d := by
      refine le_trans ?_ r3
      have : Rj F q (K - 1) ≤ F.rh * L := hlog.trans (le_mul_of_one_le_left (by linarith) hρ.le)
      linarith
    have S := H F hF hτ q hq.left.left.right μ m d (K - 1) g dr1 hi' hs' g0 g1 d J ed eJ hsz (hsz.trans dJ') (fun k hk => FH.R5.lc2_of (hl g (Or.inl hg) k (by omega))) K (by omega) y.hor
    have hcA := thin_ok (A := Clow + 1) c1 (by linarith)
    have hcs : 0 < (thin c (Clow + 1)).cs := hcA.s.1
    have L0 : 0 < L := by linarith
    have low : 1 / L ^ 11 ≤ (thin c (Clow + 1)).del q.R₀ K := by
      obtain ⟨j, hjj⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
      have hd' : (thin c (Clow + 1)).del q.R₀ K = (thin c (Clow + 1)).cs / (Rj F q (K - 1)) ^ 10 := by
        rw [hjj, Nat.add_sub_cancel, ← eR]; rfl
      rw [hd']
      set R := Rj F q (K - 1)
      have R0 : 0 < R := by linarith
      have z : 1 ≤ (thin c (Clow + 1)).cs * R := by rw [div_le_iff₀ hcs] at b2; nlinarith
      refine (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ R0.le hlog 11)).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0:ℝ) < R ^ 10 := by positivity
      calc 1 * R ^ 10 ≤ ((thin c (Clow + 1)).cs * R) * R ^ 10 := mul_le_mul_of_nonneg_right z this.le
        _ = _ := by ring
    have wd : (thin c (Clow + 1)).del q.R₀ K ≤ c.del q.R₀ K := FH.CY.GT.wide c1 (by linarith)
    have y4 : ‖FH.W.cx y‖ ≤ 1 / L ^ 11 / 4 := by
      refine cy.trans ?_
      rw [div_div, le_div_iff₀ (by positivity)]; linarith
    have ρ4 : θ / FHG.tvol d J ≤ 1 / L ^ 11 / 92 := by
      refine ρ1.trans ?_
      rw [div_right_comm]; exact div_le_div_of_nonneg_right (one_div_le_one_div_of_le (by positivity) r5) (by norm_num)
    have lp : 0 < 1 / L ^ 11 := by positivity
    have T := fun y' (h1 : SmallField y') h2 h3 => T F hF hτ q hq.left.right.left μ m d J (by omega) r3 htor hi' hs' k1 g y' g0 g1 h1 h2 h3
    have tr0 : FHG.topR F q d = Rj F q (K - 1) := by unfold FHG.topR; rw [if_neg (by omega)]
    rw [tr0] at h25
    have mj := (T y sy (by linarith) (fun i hi => hl g (Or.inl hg) i hi)).1 h25
    have he : FH.PF.e2S c q.R₀ K ≤ 1 := by
      have e : E c = (FH.PF.e2_small c1 1 one_pos).choose := dif_pos c1
      rw [e] at b1
      exact (FH.PF.e2_small c1 1 one_pos).choose_spec.2 q.R₀ b1 K
    have hr : ∀ a i, ((stB D b cst F q μ m d J y.hor g K).2.lab a).r i ≤ c.Rj q.R₀ (K - 1) := fun a i => by
      have r2 := ((S.pr.lab a).2.2.2.2.2 i).2
      refine r2.trans ?_
      have ϱ := c1.r.2.2.1
      obtain ⟨j, hjj⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
      rw [hjj, Nat.add_sub_cancel, div_le_iff₀ (by linarith)]; unfold Cst.Rj; rw [pow_succ]; linarith
    have k := torus S hD hε ed d4 hτ hb1 hb2 g0 g1 rfl o (cx_nm h n1) (by linarith) he (by rw [θe]; linarith) hr
      (Z := fun x => Zf (y.add h x)) (by simp only [add_zero']; exact mj)
      (fun x hx => by
        rw [θe] at hx
        exact (T (y.add h x) (sm x hx) (by linarith [cn x hx]) (fun i hi => hl g (Or.inl hg) i hi)).2) (η := η) hηd η2
    rw [θe] at k; exact k
#print axioms trace_of
end FH.TR9
