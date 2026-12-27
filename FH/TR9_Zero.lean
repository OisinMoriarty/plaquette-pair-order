/-
FH.TR9_Zero: the case `J(d) = 0` (no stage; the torus may be smaller than `R₀`): the state at stage `0` for every even `d ≥ 4` (`st0`), the majorant from (C25) and the equality of
the masses (`major0`, `mass0`). No axioms, no `sorry`.
-/
import FH.TR9_Torus
import FH.CY_RData
open MeasureTheory
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.TR9
open FH.C FH.HI FH.PA FH.PB FH.R6
open FHG hiding Fld C17
open FH.R5 (c10T_of2 Mx)
section main
variable [FHGR.U.Item3]
open FHGR.U (Adm3 LC2 C10T2)
/-- the constants with the disc `1/8` at the first stage -/
def c8 (c : Cst) : Cst := { c with ys := 1 / 8 }
omit [FHGR.U.Item3] in
lemma c8_ok {c : Cst} (h : c.Ok) : (c8 c).Ok := ⟨h.c0, h.k, h.v, h.K1, h.r, h.n, h.P, ⟨h.s.1, h.s.2.1.trans h.s.2.2, le_rfl⟩, h.pos⟩
set_option maxHeartbeats 4000000 in
/-- `inpC` of FH.R6_OutB with `4 ≤ d` in place of `200 R_i ≤ d`, and with the disc `ys = 1/8` (the proof is the same) -/
theorem inp0 {Cf : ℝ → ℝ} {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {t1 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1) (hK : KerJ) (hA : AdmJ) : ∃ t2 : Fix3 → Thr, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t1 F) → q.Ok F (t2 F) →
    ∀ (μ m S : ℝ) (g : ℝ), 1 ≤ S → InI (FH.P.modelP0 D) F q S μ → Sub (FH.P.modelP0 D) q.ε μ m → 0 ≤ g → g ≤ 1 → ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), Even d → 4 ≤ d →
      let P := Pm' D F q μ m; let c := c8 (cq cst F q); let F₀ := famC (F0B b q.ε P hor d J c.κ g)
      (|P.μ| ≤ 1 ∧ |P.ν| ≤ 6) ∧ Mod6 (pmC d J P hor) (mGB d J) KiB (Spn F₀) g agB c c5 q.R₀ ∧ In5 (M := pmC d J P hor) (mGB d J) agB c (c.lam q.R₀ 0) 14 F₀ := by
  classical
  obtain ⟨cc, c0, hB⟩ := BLe_exp hD b
  obtain ⟨e1, e1p, hs⟩ := FH.HX.Ex.sub_bd hD (fun _ _ _ _ _ _ => fun _ _ _ => 0)
  obtain ⟨Cv, hv, h1⟩ := h1
  have t0 := hD.τpos
  let AA : Cst → ℝ := fun c => 66 * c.κ + Real.log ((1 + D.τ) / cc)
  refine ⟨fun F => ⟨0, fun a b' r e => max 3000 (if h : (c8 (cst F a b' r e)).Ok then (eth _ h 6 (AA (c8 (cst F a b' r e)))).choose else 0), e1, e1p⟩, fun F hF hτ q hq hq2 μ m S g hS hi hsu g0 g1 d J _ _ hor ed d4 => ?_⟩
  obtain ⟨C4, -, h1⟩ := h1 F hF hτ
  obtain ⟨⟨⟨ok, cv, c4⟩, e2, e3, -⟩, cn⟩ := h1 q hq
  intro P c F₀
  replace ok := c8_ok ok
  change (c8 (cq cst F q)).Ok at ok
  change (c8 (cq cst F q)).Cv = Cv at cv
  have R3 : 3000 ≤ q.R₀ := (le_max_left _ _).trans hq2.R.2
  have hk0 : 0 ≤ c.κ := by have := ok.k; have := le_max_right c.Ccl 0; linarith
  have hys : c.ys ≤ 1 / 8 := ok.s.2.2
  have hF' := (Adm3.ok hF)
  have gp := hF'.gpos
  have Λ1 : 1 ≤ q.Λ := (one_le_pow₀ hq.Df.2).trans hq.Λ
  have e4 : q.ε₀ ≤ 1 / 4 := by
    refine hq.e0.2.1.trans ?_
    have a : Real.exp (-(4 * q.Λ ^ 2)) ≤ Real.exp (-(3:ℝ)) := Real.exp_le_exp.2 (by nlinarith)
    have b := Real.add_one_le_exp (3:ℝ)
    have e : Real.exp (-(3:ℝ)) ≤ 1 / 4 := by rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact a.trans e
  have mu : |μ| ≤ 1 / 2 := by
    have a : |μ| ≤ 1 * q.ε₀ + 1 * q.ε₀ * S ^ (-F.δμ) := hi
    have b : S ^ (-F.δμ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS (by unfold Fix3.δμ; linarith)
    nlinarith [hq.e0.1]
  have mm : |m| ≤ 3 := hs q.ε hq.e.1 hq2.e.2.2.2 μ m mu hsu.1
  have Pτ : P.τ = D.τ := hτ
  have Pμ : P.μ = μ := rfl
  have Pν : P.ν = 2 * m := rfl
  have nu : |P.ν| ≤ 6 := by rw [Pν, abs_mul, abs_two]; linarith
  have hcC : cC2 P ≤ c.Cn := by
    refine le_trans ?_ cn
    unfold cC2 cnD; rw [Pτ, Pμ]
    have : D.τ * |μ| ≤ D.τ * (1 / 2) := mul_le_mul_of_nonneg_left mu t0.le
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num); linarith
  have hcW : cW P ≤ c5 := by unfold cW c5; linarith
  have rp := hF'.x.g11
  have th : 0 ≤ P.θ₁ := by have a : 0 < F.X.P₀.σ := rp.1; have b : 50 * F.X.P₀.σ < F.X.P₀.θ₁ := rp.2.2.2.2.1; show 0 ≤ F.X.P₀.θ₁; linarith
  have lp : 0 ≤ c.lam q.R₀ 0 := by
    have R1 : (1:ℝ) ≤ q.R₀ := by linarith
    unfold Cst.lam
    rw [(lam_tail ok R1 0).tsum_eq]; unfold Cst.Rj
    have h1 : 0 ≤ Real.log (2 * (q.R₀ * c.ϱ ^ 0)) := Real.log_nonneg (by rw [pow_zero]; linarith)
    have h2 : 0 ≤ Real.log c.ϱ := Real.log_nonneg (by linarith [ok.r.1])
    have h3 : 0 ≤ c.CP := by linarith [ok.P]
    have h4 := Real.rpow_nonneg (by linarith : 0 ≤ q.R₀) c.ν
    positivity
  have he : q.ε ≤ cc * Real.exp (-(6 * c.lam q.R₀ 0 + 66 * c.κ)) / (1 + D.τ) := by
    have r := (le_max_right _ _).trans hq2.R.2
    have r' : (eth c ok 6 (AA c)).choose ≤ q.R₀ := by
      have e : (if h : (c8 (cst F q.Df q.Λ q.r₀ q.ε₀)).Ok then (eth _ h 6 (AA (c8 (cst F q.Df q.Λ q.r₀ q.ε₀)))).choose else 0) = (eth c ok 6 (AA c)).choose := dif_pos ok
      rw [← e]; exact r
    have k := (eth c ok 6 (AA c)).choose_spec.2 q.R₀ r'
    refine hq.e.2.2.1.trans ?_
    have x : 0 < (1 + D.τ) / cc := by positivity
    calc Real.exp (-q.R₀) ≤ Real.exp (-(6 * c.lam q.R₀ 0 + 66 * c.κ) - Real.log ((1 + D.τ) / cc)) := Real.exp_le_exp.2 (by simp only [AA] at k; linarith)
      _ = _ := by rw [Real.exp_sub, Real.exp_log x]; field_simp
  have hBL := hB c (c.lam q.R₀ 0) D.τ hk0 lp t0.le q.ε hq.e.1 he P (by rw [Pτ, Pμ, abs_mul, abs_of_pos t0]; nlinarith) hor d J ed d4 g
  refine ⟨⟨by rw [Pμ]; linarith, nu⟩, { rate := ⟨g0, g1⟩, crude := crudeC (by rw [Pτ]; exact t0.le) hor g0 g1 (fun X G h => spn_bal hD b q.ε P hor c.κ g X G h) hcC hys, geo := geoC P hor (by rw [cv]; exact hv) R3 gp.le th, bgeo := bgeoC P hor, balg := balgC P hor, bconn := bconnC P hor, den := denC P hor hcW, ms := ms6C P hor g, loc := locC P hor g, gx := gxC P hor (by rw [cv]; linarith), lx := lxC P hor g, mx := ⟨mG_un, mG_has, hK P hor g g0 g1 d J, hA P hor g g0 g1 d J, fun Q G e => kerC_fin P g Q.1 (len_lt Q) G e⟩ }, in5C hD b hq.e.1 P hor ed d4 c hk0 hys g _ hBL⟩

omit [FHGR.U.Item3] in
/-- the state before stage `0` -/
theorem pre0 {M : PM} {mG : MeasurableSpace (ML M)} {g : ℝ} {agree} {c : Cst} {R₀ Cr : ℝ} {F₀ : Fam M g} {ok : Finset M.Cell → ML M → Prop} (r1 : 1 ≤ R₀) (r6 : 200 * Cr ≤ R₀)
    (hI : In5 mG agree c (c.lam R₀ 0) Cr F₀) (hm : ∀ a, FH.R6.CN.LokS ok (F₀.lab a)) : FH.R6.CN.Pre5 mG ok agree c R₀ 0 (Pot.zero M) F₀ := by
  have e0 : c.Rj R₀ 0 = R₀ := by simp [Cst.Rj]
  refine ⟨fun a => ⟨hI.ok a, ?_⟩, fun a => a.elim, fun i hi => absurd hi (Nat.not_lt_zero _), hI.B, hm⟩
  have hs := hI.size a
  have m1 : (1 : ℝ) ≤ (F₀.lab a).m := by exact_mod_cast (hI.ok a).m1
  have d0 := FH.BR.diam_nonneg (F₀.lab a).S
  have c0 : (0 : ℝ) ≤ (F₀.lab a).S.card := Nat.cast_nonneg _
  haveI := hI.flag a
  show C10 c R₀ 0 (F₀.lab a)
  unfold C10; rw [e0]
  have hCr : Cr * (F₀.lab a).m ≤ 1 / 200 * R₀ * (F₀.lab a).m := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hR3 : R₀ ≤ R₀ ^ 3 := by nlinarith [mul_self_nonneg (R₀ - 1)]
  refine ⟨(hI.ok a).m1, ?_, ?_, ?_, fun i => isEmptyElim i⟩
  · rw [pow_zero, div_one]; linarith
  · rw [pow_zero, div_one]; nlinarith
  · rw [show (F₀.lab a).fsum = 0 by unfold Label.fsum; simp]; positivity
/-- **the state at stage `0` on every torus with even `d ≥ 4`** -/
theorem st0 {Cf : ℝ → ℝ} {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {t1 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1) : ∃ t : Fix3 → Thr, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) →
    ∀ (μ m S : ℝ) (g : ℝ), 1 ≤ S → InI (FH.P.modelP0 D) F q S μ → Sub (FH.P.modelP0 D) q.ε μ m → 0 ≤ g → g ≤ 1 → ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), Even d → 4 ≤ d →
      (|(Pm' D F q μ m).μ| ≤ 1 ∧ |(Pm' D F q μ m).ν| ≤ 6) ∧
      St b q.ε (Pm' D F q μ m) d J hor g (c8 (cq cst F q)) q.R₀ 0 (Pot.zero _) (famC (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ g)) := by
  obtain ⟨t2, h2⟩ := inp0 (b := b) hD h1 FH.SY.kerJ FH.SY.admJ
  obtain ⟨Cv, -, h1⟩ := h1
  refine ⟨fun F => ((t1 F).sup (t2 F)).sup ⟨0, fun a b r e => max 2800 (2 * (cst F a b r e).C4), 1, one_pos⟩, fun F hF hτ q hq μ m S g hS hi hs g0 g1 d J _ _ hor ed d4 => ?_⟩
  obtain ⟨C4, -, h1⟩ := h1 F hF hτ
  obtain ⟨⟨⟨c1, -, -⟩, -⟩, -⟩ := h1 q hq.left.left
  obtain ⟨hb, md, inp⟩ := h2 F hF hτ q hq.left.left hq.left.right μ m S g hS hi hs g0 g1 d J hor ed d4
  have hR := hq.right.R.2
  have R1 : 2800 ≤ q.R₀ := (le_max_left _ _).trans hR
  exact ⟨hb, ⟨c8_ok c1, by linarith, (le_max_right _ _).trans hR, md, spn_ok _ (fun a => (inp.ok a).conn.1),
    pre0 (by linarith) (by linarith) inp (fun a => FH.CN.spn_lokS _ (fun a => inp.flag a) a), fun a => a.elim, fun _ _ => rfl⟩⟩
section maj
open FH.CY.GT
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool} {g : ℝ} {f : FHG.Fld} {Φ : FHG.MPot} {D : Local} {b : SBas D} {ε : ℝ} {c : Cst} {R₀ : ℝ}
omit [FHGR.U.Item3] in
lemma tot0 (y ω G) : (Pot.zero (pmC d J P hor)).tot y ω G = 0 := by
  haveI : IsEmpty (Pot.zero (pmC d J P hor)).ι := inferInstanceAs (IsEmpty Empty)
  exact tsum_empty
omit [FHGR.U.Item3] in
lemma en0 (h : ∀ X h mk, Φ X h mk = 0) (H : FHG.THist) : FH.CY.GT.energy Φ H = 0 := by
  unfold FH.CY.GT.energy FHG.PhiT; simp only [h, mul_zero, ite_self, tsum_zero]
omit [FHGR.U.Item3] in
theorem meas0 {k : ℕ} {U : Pot (pmC d J P hor)} {Fm : Fam (pmC d J P hor) g} (S : St b ε P d J hor g c R₀ k U Fm) (hτ : 0 ≤ P.τ) (g0 : 0 ≤ g) (g1 : g ≤ 1) (n : ‖FH.W.cx f‖ ≤ c.del R₀ k) : DataMeas P hor f U := fun G => by
  obtain ⟨⟨K, hE⟩, -⟩ := FH.PF.CN.abs_pre S.md S.hc S.h1 S.h2 S.pr S.ne (FH.PF.md5C (P := P) (d := d) (J := J) hτ hor g0 g1 S.hc.s.2.2) n
  rw [← FH.CY.GT.eq_expr] at hE
  exact (hE.meas.comp (measurable_id.prodMk measurable_const)).enorm
omit [FHGR.U.Item3] in
/-- **the masses are equal**, no stage -/
theorem mass0 {Fm : Fam (pmC d J P hor) g} (S : St b ε P d J hor g c R₀ 0 (Pot.zero _) Fm) (hτ : 0 ≤ P.τ) (hd : 2 ≤ d) (g0 : 0 ≤ g) (g1 : g ≤ 1) (s : SmallField f) (hh : f.hor = hor) (n : ‖FH.W.cx f‖ ≤ c.del R₀ 0)
    (h : ∀ X h mk, Φ X h mk = 0) : (∫⁻ ω : HB d J, ‖expr P hor f (Pot.zero (pmC d J P hor)) ω ∅‖ₑ ∂muB P J g ∅) = FHG.Zper P g f Φ d J := by
  have e : expr P hor f (clipped (Pot.zero (pmC d J P hor))) = expr P hor f (Pot.zero _) := by
    funext ω G; unfold expr; rw [clip_tot, tot0, ite_self]
  refine ambient_free (d := d) (J := J) hd g0 s hh (by unfold DataMeas; rw [e]; exact meas0 S hτ g0 g1 n) fun w n ev ts _ k _ => ?_
  rw [clip_tot, tot0, ite_self, en0 h]; rfl
omit [FHGR.U.Item3] in
/-- **the majorant**, no stage, from (C25) with no flags -/
theorem major0 {Fm : Fam (pmC d J P hor) g} (S : St b ε P d J hor g c R₀ 0 (Pot.zero _) Fm) (hD : D.Good) (hτ : 0 ≤ P.τ) (hd : 2 ≤ d) (g0 : 0 ≤ g) (g1 : g ≤ 1) (s : SmallField f) (hh : f.hor = hor) (n : ‖FH.W.cx f‖ ≤ c.del R₀ 0)
    (h : ∀ X h mk, Φ X h mk = 0) {rk : FHG.RankRule} {Λ ρ₀ Ct ct : ℝ} (l0 : 0 ≤ Λ) (L : Λ + 1 ≤ Ct) (k : ct ≤ 1) (h25 : FHGR.U.C25 rk P (FHG.Hof g) g f Φ ρ₀ 0 Λ 1 d J) (lo : 3000 ≤ ρ₀) :
    FH.HY.Maj (pmC d J P hor) (Spn (famC (F0B b ε P hor d J c.κ g))) g (expr P hor f (Pot.zero _)) (FHG.Zper P g f Φ d J) ρ₀ 0 Ct ct := by
  refine general S.md (fun _ hG => FH.RiskH.Wire.diagram_all hD (spn_univ hG)) hd g0 s hh l0 L k h25 lo (by rw [mul_zero]; positivity) (fun G l _ _ _ w n ev ts _ k _ => ?_) (meas0 S hτ g0 g1 n)
  rw [tot0, en0 h, add_zero]; show (0:ℝ) ≤ _; positivity
end maj
#print axioms st0
#print axioms mass0
#print axioms major0
end main
end FH.TR9
