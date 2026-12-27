/-
FH.DX_D17: `DR.D_17v_of_citations` with Operation A needed only for `L ≥ 1` (this is what `OpA_19` gives; the constant of D.14 may be increased),
and the connection of the statements of FH.DX_Stmt (constants before `k₀`) to those of FH.DR_Stmt at `c.kk k`.
The proof of `D_17g_of1` is that of `FH.DR_Cite17`.
-/
import FH.DX_Stmt
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.DR
open FH
variable {A : PriorPreds} {P₀ : Params} {c : DConst} {Pal : Palette} {Ok : State → ℝ → Prop}

/-- `OpA'v` for `L ≥ 1` -/
def OpA1 (P₀ : Params) (c : DConst) (Pal : Palette) : Prop := ∃ C' > 0, ∃ cA > 0, ∀ Cm : ℝ, 0 ≤ Cm → ∃ C'' O w₀ : ℝ, ∀ (S : State), StateOk P₀ c S → MeasOk S.Φ →
  ∀ (Q : Box) (lam : Record) (a L : ℝ) (ext : Ext), Near c Q → (S.P.B : ℝ) ≤ Q.s → w₀ ≤ Q.s → ext.ok Q lam →
    InhPorts S.P Cm a Q lam → 0 ≤ a → a ≤ cA → 1 ≤ L → RatioBelowv c Pal S L Q.s →
    lower (S.P.p * Q.vol - errA S.P C' C'' O L a Q.s) (Zfree S 0 ext Q lam)

/-- the constant of D.14 can be taken `≥ 1` -/
theorem D_14g_one (h : D_14g A P₀ c Pal Ok) : ∃ L : ℝ, 1 ≤ L ∧ ∀ (S : State) (D : ℝ), StateOk P₀ c S → SPrior_D A c S D → Ok S D →
    ∀ (Q : Box) (lam : Record) (v : Face → ℝ) (J : ℝ) (ext : Ext), Near c Q → (S.P.B : ℝ) ≤ Q.s → Q.s ≤ D →
    ext.ok Q lam → Regular Pal S.P Q lam v → (∀ f, |v f| ≤ J) → J ≤ c.hstar →
    lower (S.P.p * Q.vol - L * Wc S.P Q.s J) (Zfree S 0 ext Q lam) := by
  obtain ⟨L, _, h⟩ := h
  refine ⟨max L 1, le_max_right _ _, fun S D a1 a2 a3 Q lam v J ext b1 b2 b3 b4 b5 b6 b7 => ?_⟩
  refine le_trans ?_ (h S D a1 a2 a3 Q lam v J ext b1 b2 b3 b4 b5 b6 b7)
  rw [EReal.coe_le_coe_iff]
  have h0 : 0 ≤ Q.s := le_trans (by positivity) b2
  have : 0 ≤ Wc S.P Q.s J := by unfold Wc; positivity
  have := mul_le_mul_of_nonneg_right (le_max_left L 1) this
  linarith

theorem opA1_of (h : OpA_19 P₀ c Pal) {k : ℝ} (hk : KOk P₀ c k) : OpA1 P₀ (c.kk k) Pal := by
  obtain ⟨C', hC, cA, hcA, h⟩ := h
  refine ⟨C', hC, cA, hcA, fun Cm hCm => ?_⟩
  obtain ⟨C'', O, w₀, _, _, h⟩ := h k hk Cm hCm
  exact ⟨C'', O, w₀, fun S hS hM => h S ⟨hS, hM⟩⟩

theorem D8'v_of (h : D_8'_19 P₀ c Pal) {k : ℝ} (hk : KOk P₀ c k) : D_8'v P₀ (c.kk k) Pal := by
  obtain ⟨cH, hcH, C₁, Cρ, _, _, h⟩ := h
  refine ⟨cH, hcH, C₁, Cρ, fun rs Csep hrs => ?_⟩
  obtain ⟨CB, C, L₀, h⟩ := h k hk rs Csep hrs
  exact ⟨CB, C, L₀, fun S hS hM h' mult Q W lam lamW I v Ha T0 N0 ζ₀ EL Tt ext a1 a2 a3 a4 a5 a6 _ a8 _ a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
    a21 a22 a23 a24 a25 a26 => h S ⟨hS, hM⟩ h' mult Q W lam lamW I v Ha T0 N0 ζ₀ EL Tt ext a1 a2 a3 a4 a5 a6 a8 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
      a20.slotsOk a21 a22 a23 a24 a25 a26⟩

set_option maxHeartbeats 4000000 in
/-- **Theorem D.17 from its corrected citations**, for runs with the side condition `Ok`. -/
theorem D_17g_of1 (hOkM : ∀ S D, Ok S D → MeasOk S.Φ) (h14 : D_14g A P₀ c Pal Ok) (h17 : D_17''g A P₀ c Pal Ok) (h8 : D_8'v P₀ c Pal)
    (hA : OpA1 P₀ c Pal) (hcore : Core_grid17v A P₀ c Pal Ok) : D_17g A P₀ c Ok := by
  intro R hRO qj q hq Q lam ext A₅ Csep l hQ hcl0 hflux htot C hC
  have hcl := fun n => (hcl0 n).1
  have he := R.exp
  have hσ := he.σpos
  have hγ : 0 < P₀.γ := by linarith [he.θpos, he.θγ]
  have hraw := raw_cell_v h14 h8
  obtain ⟨L, hL1, h14⟩ := D_14g_one h14
  have hL : 0 < L := by linarith
  obtain ⟨cH, hcH, K, hK, hraw⟩ := hraw
  obtain ⟨C', hC', cA, hcA, hA⟩ := hA
  obtain ⟨C₁, hC₁0, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hC
  have hCC : C₁ < C := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hC₁0).1 h2
  set δ := C - C₁ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set Λ := L + C' * L + 2 * K with hΛ
  obtain ⟨Mv, hMv, ε₁, hε₁, hcore⟩ := hcore R hRO qj q hq Q lam ext A₅ Csep l hQ hcl0 hflux htot C₁ h1 Λ (by positivity)
  obtain ⟨ε', hε', h17⟩ := D17_exposed_v h17 Mv hMv ε₁ hε₁
  obtain ⟨N, z, v, hzv, hcore⟩ := hcore ε' hε'
  obtain ⟨j₁, h17⟩ := h17 R hRO qj q hq N z v hzv
  -- the visited sums are small for `j` large
  obtain ⟨j₂, hj₂⟩ : ∃ j₂ : ℕ, ∀ j ≥ j₂, K * (A₅ * (2 : ℝ) ^ (-(P₀.σ * j))) ≤ δ / 4 := by
    have h3 : Tendsto (fun j : ℕ => (2 : ℝ) ^ (-(P₀.σ * j))) atTop (𝓝 0) := by
      have h4 : Tendsto (fun j : ℕ => ((2 : ℝ) ^ (-P₀.σ)) ^ j) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
      refine h4.congr fun j => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have h5 := (h3.const_mul A₅).const_mul K
    rw [mul_zero, mul_zero] at h5
    exact eventually_atTop.1 (h5.eventually_le_const (by linarith))
  obtain ⟨j, hj, Nc, Hb, Cm, Eg, Cs, hCm, hcore⟩ := hcore (max j₁ j₂)
  obtain ⟨C'', O, w₀, hA⟩ := hA Cm hCm
  have hBp : 0 < P₀.B := by
    obtain ⟨i, hi⟩ := (R.ok 0).d1.Bdy
    rw [← (R.ok 0).same.B, hi]; exact Nat.mul_pos (by norm_num [b₀]) (by positivity)
  set rs : ℝ := 2 * P₀.B with hrs
  obtain ⟨K', L₀, hK', hraw⟩ := hraw rs (max Csep Cs) le_rfl
  have hd0 := (R.ok 0).d1
  have hst := hd0.hspos
  -- constants of the error terms
  set M : ℝ := (Nc : ℝ) * (L + C' * L + K) + Nc * (C' * L * |C''| + K) + Nc * |O| + |Eg| with hM
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  set η' : ℝ := δ / (4 * (M + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  set η₂ : ℝ := δ / (4 * (Nc * K' + 1)) with hη₂
  have hη₂0 : 0 < η₂ := by positivity
  have hsm := R.Dneg hγ
  have hHb : ∀ κ > 0, ∀ᶠ n in atTop, Hb * R.D n ^ (-P₀.γ) ≤ κ := fun κ hκ => by
    have := hsm.const_mul Hb
    rw [mul_zero] at this
    exact this.eventually_le_const hκ
  have hdiv : Tendsto (fun n => R.D n / 2 ^ (j + 1)) atTop atTop := R.top.atTop_div_const (by positivity)
  have hζD : ∀ᶠ n in atTop, R.D n ^ P₀.ζ ≤ R.D n / 2 ^ (j + 1) := by
    filter_upwards [rpow_small R he.ζlt (show (0:ℝ) < 1 / 2 ^ (j + 1) by positivity)] with n hn
    rw [Real.rpow_one] at hn
    calc _ ≤ _ := hn
      _ = _ := by ring
  filter_upwards [hdiv.eventually_ge_atTop w₀, hcore, h17 j (le_trans (le_max_left _ _) hj), hHb c.hstar hst, hHb cH hcH, hHb cA hcA,
    hdiv.eventually_ge_atTop (16 * c.k₀ + P₀.B), R.top.eventually_ge_atTop (L₀ + 16 * c.k₀ + P₀.B), hζD,
    rpow_small R (show 2 + 20 * P₀.σ < 3 - 2 * P₀.γ by linarith [he.s1]) hη'0, log2_small R hη'0,
    terminals_small R rs hη₂0] with n hw0 hG hexp hJ1 hJ2 hJ3 hs1 hs2 hs3 her1 her2 hterm
  obtain ⟨G, hG, hglue, hbud⟩ := hG
  have hok := R.ok n
  have hOn := hRO n
  have hMe := hOkM _ _ hOn
  have hsame := hok.same
  have hD1 := R.one n
  set D := R.D n with hDdef
  set S := R.S n with hSdef
  have hD0 : 0 < D := by linarith
  have hQs : (Q n).s = D := (hQ n).1
  set a := aR S.P D with ha
  have haγ : a = D ^ (-P₀.γ) := by rw [ha]; unfold aR; rw [hsame.γ]
  have ha0 : 0 < a := by rw [haγ]; positivity
  set T := TR S.P D with hT
  have hTe : T = D ^ (3 - 2 * P₀.γ) := by
    rw [hT]; unfold TR; rw [← ha, haγ, ← Real.rpow_natCast (D ^ (-P₀.γ)) 2, ← Real.rpow_mul hD0.le, ← Real.rpow_natCast D 3,
      ← Real.rpow_add hD0]
    congr 1; push_cast; ring
  have hTT : TT S.P ⊤ (Q n).s = T := by
    rw [hQs, hT]; unfold TT TR aR; rw [amp_top _ hok.exp.p1pos _ hD0]
  have hT0 : 0 < T := by rw [hTe]; positivity
  have hk0 : 0 ≤ c.k₀ := by
    have h1 := hd0.k0; have h2 := hd0.cPb
    have : (0:ℝ) ≤ (R.S 0).P.B := by positivity
    have : (0:ℝ) ≤ b₀ := by positivity
    linarith
  have hBR : (0 : ℝ) < P₀.B := by exact_mod_cast hBp
  -- facts about cells
  have hcell : ∀ W : Box, CellOk c D j W → Near c W ∧ (S.P.B : ℝ) ≤ W.s ∧ W.s ≤ D ∧ 0 < W.s ∧ D ^ P₀.ζ ≤ W.s := by
    rintro W ⟨w1, w2, w3⟩
    refine ⟨near_of_core hd0 w1 (by linarith), by rw [hsame.B]; linarith, w3.trans (div_le_self hD0.le (one_le_pow₀ (by norm_num))),
      by linarith, by linarith⟩
  have hD2 : D ^ 2 ≤ D ^ 2 * (1 + Real.log D) ^ 2 := by
    have := Real.log_nonneg hD1
    have : 1 ≤ (1 + Real.log D) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith [sq_nonneg D]
  have hpw : ∀ W : Box, 0 < W.s → W.s ≤ D → W.s ^ (2 + 20 * S.P.σ) ≤ D ^ (2 + 20 * P₀.σ) := fun W h0 h1 => by
    rw [hsame.σ]; exact Real.rpow_le_rpow h0.le h1 (by linarith)
  -- the root record
  have hQN : Near c (Q n) := by
    have hK : c.k₀ ≤ Kn c (Q n).s := by
      unfold Kn
      have : (0:ℝ) ≤ c.cP := le_trans (by positivity) hd0.cPb
      have : (0:ℝ) < P₀.B := hBR
      refine le_min le_rfl ?_
      rw [hQs]
      have : 16 * c.k₀ ≤ D := by
        have := hs1.trans (div_le_self hD0.le (one_le_pow₀ (by norm_num)))
        linarith
      linarith
    obtain ⟨q1, q2, q3, q4⟩ := (hQ n).2.1
    exact ⟨q1, q2.trans hK, q3.trans hK, q4.trans hK⟩
  have hDbig : 16 * c.k₀ + P₀.B ≤ D := hs1.trans (div_le_self hD0.le (one_le_pow₀ (by norm_num)))
  have hBQ : (S.P.B : ℝ) ≤ (Q n).s := by rw [hsame.B, hQs]; linarith
  have hratio : ∀ w ≤ D, RatioBelowv c Pal S L w := fun w hw Q' lam' v' J e r1 r2 r3 r4 r5 r6 r7 =>
    h14 S D hok (R.prior n) hOn Q' lam' v' J e r1 r2 (r3.le.trans hw) r4 r5 r6 r7
  set X := D ^ (2 + 20 * P₀.σ) with hX
  set Y := D ^ 2 * (1 + Real.log D) ^ 2 with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  set root : Fin G.nW → ℝ := fun i => rootSum S.P (2 * S.P.h₀) (Q n) (lam n) (G.W i) (G.I i) (G.emb i) with hroot
  -- exposed cells
  have bE : ∀ t ∈ G.Sl, ∀ i e, Ext.ok (G.E i) (G.rE i t) e →
      lower (S.P.p * (G.E i).vol - a ^ 2 * (G.E i).vol * (qstar q (v (G.kE i)) + ε₁)) (Zfree S 0 e (G.E i) (G.rE i t)) := by
    intro t ht i e hfit
    obtain ⟨g1, g2, g3, g4, g5⟩ := hG.exposed i
    exact hexp (G.kE i) (G.E i) (G.rE i t) (G.uE i) e g1 g2 hfit (g5 t ht) g4
  -- regular cells, by (P5)
  have bU : ∀ t ∈ G.Sl, ∀ i e, Ext.ok (G.U i) (G.rU i t) e →
      lower (S.P.p * (G.U i).vol - (L * (G.JU i ^ 2 * (G.U i).s ^ 3) + L * X)) (Zfree S 0 e (G.U i) (G.rU i t)) := by
    intro t ht i e hfit
    obtain ⟨g1, g2, g3, g4⟩ := hG.regular i
    obtain ⟨w1, w2, w3, w4, w5⟩ := hcell _ g1
    have := h14 S D hok (R.prior n) hOn (G.U i) (G.rU i t) (G.uU i) (G.JU i) e w1 w2 w3 hfit (g4 t ht) g2
      (g3.trans (by rw [haγ]; exact hJ1))
    refine le_trans ?_ this
    rw [EReal.coe_le_coe_iff]
    have := mul_le_mul_of_nonneg_left (hpw _ w4 w3) hL.le
    unfold Wc; linarith
  -- inherited cells, by Operation A
  have bV : ∀ t ∈ G.Sl, ∀ i e, Ext.ok (G.V i) (G.rV i t) e →
      lower (S.P.p * (G.V i).vol - (C' * L * (G.JV i ^ 2 * (G.V i).s ^ 3) + C' * L * X + (C' * L * |C''| + |O|) * Y))
        (Zfree S 0 e (G.V i) (G.rV i t)) := by
    intro t ht i e hfit
    obtain ⟨g1, g2, g3, g4⟩ := hG.inherited i
    obtain ⟨w1, w2, w3, w4, w5⟩ := hcell _ g1
    have := hA S hok hMe (G.V i) (G.rV i t) (G.JV i) L e w1 w2 (hw0.trans g1.2.1) hfit (g4 t ht) g2 (g3.trans (by rw [haγ]; exact hJ3)) hL1
      (hratio _ w3)
    refine le_trans ?_ this
    rw [EReal.coe_le_coe_iff]
    have hB1 : (1:ℝ) ≤ S.P.B := by rw [hsame.B]; exact_mod_cast hBp
    have hl0 : 0 ≤ Real.log (G.V i).s := Real.log_nonneg (hB1.trans w2)
    have hl1 : Real.log (G.V i).s ≤ Real.log D := Real.log_le_log w4 w3
    have k1 : (G.V i).s ^ 2 * (1 + Real.log (G.V i).s) ^ 2 ≤ Y := by rw [hY]; gcongr
    have k2 : (G.V i).s ^ 2 ≤ Y := le_trans (by gcongr) hD2
    have k3 : O * ((G.V i).s ^ 2 * (1 + Real.log (G.V i).s) ^ 2) ≤ |O| * Y := mul_le_mul (le_abs_self _) k1 (by positivity) (abs_nonneg _)
    have k4 : C'' * (G.V i).s ^ 2 ≤ |C''| * Y := mul_le_mul (le_abs_self _) k2 (by positivity) (abs_nonneg _)
    have k5 := hpw _ w4 w3
    have k6 : C' * L * ((G.V i).s ^ (2 + 20 * S.P.σ) + C'' * (G.V i).s ^ 2) ≤ C' * L * (X + |C''| * Y) := by gcongr
    unfold errA; linarith
  -- first-layer cells, by D.8, D.8′ and (P5)
  have bW : ∀ t ∈ G.Sl, ∀ i e, Ext.ok (G.W i) (G.rW i t) e →
      lower (S.P.p * (G.W i).vol - (2 * K * (G.HW i ^ 2 * (G.W i).s ^ 3) + K * X + K * Y + K * root i + K' * (η₂ * T)))
        (Zfree S 0 e (G.W i) (G.rW i t)) := by
    intro t ht i e hfit
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hG.raw i
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := g7 t ht
    obtain ⟨w1, w2, w3, w4, w5⟩ := hcell _ g1
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := D17_raw_hyps hok.exp (hcl n) (by rw [hQs]; exact hD1) f5.rawFrom f6
      (by rw [hQs, hsame.ζ]; exact w5)
    have hsep : ∀ b ∈ (G.rW i t).added, ∀ r ∈ (lam n).clock, (Q n).s ^ (-(max Csep Cs)) ≤ |b.t - r| := fun b hb r hr => by
      refine le_trans ?_ (r4 b hb r hr)
      rw [hQs]
      exact Real.rpow_le_rpow_of_exponent_le hD1 (neg_le_neg (le_max_left _ _))
    have key := hraw S D hok (R.prior n) hOn hMe (2 * S.P.h₀) 2 (Q n) (G.W i) (lam n) (G.rW i t) (G.I i) (G.uW i) (G.HW i) (G.HW i)
      (G.HW i) S.P.ζ (2 * (Q n).s ^ (-10 * S.P.σ) * TT S.P ⊤ (Q n).s) (TT S.P ⊤ (Q n).s) e
      (by linarith [hok.d1.h0pos]) le_rfl (by norm_num) le_rfl (by rw [hQs]; linarith) (by rw [hQs]; exact w3) hQs.le hQN w1 w2
      (by have q1 := hd0.k0; rw [(R.ok 0).same.B] at q1; have q2 := g1.2.1; have q3 := hd0.cPb; have q4 : (0:ℝ) ≤ b₀ := by positivity
          rw [hrs]; linarith)
      hfit g5 (Or.inl rfl) r1 (by rw [hQs] at r1 ⊢; positivity) r2 f5.rawFrom r3 hsep f7 r5
      ⟨f1, f4, f2, f3, g6, r6⟩ g2 g3 (g4.trans (by rw [haγ]; exact hJ2)) (fun f hf _ => g2 f hf) (fun f hf _ => g2 f hf)
    refine le_trans ?_ key
    rw [EReal.coe_le_coe_iff]
    have hbv := badVol_le hok.d1 (hcl n) hBQ f5 fun T₁ T₂ a1 a2 a3 a4 a5 => (hG.inj i i T₁ T₂ a1 a2 a3 a4 a5).2
    have hbv0 : 0 ≤ badVol S.P (2 * S.P.h₀) (G.W i) (G.rW i t) (G.I i) := by
      unfold badVol
      exact Finset.sum_nonneg fun T' _ => by have : 0 ≤ T'.width (G.W i) := by { unfold Tile.width; positivity }
                                             positivity
    rw [hTT, hQs, hTe] at hbv
    rw [hsame.σ] at hbv
    have hte := hterm _ hbv0 hbv
    rw [rawSum_eq f5, hTT, hQs, hsame.σ, hsame.ζ, hTe]
    have k2 : (G.W i).s ^ 2 ≤ Y := le_trans (by gcongr) hD2
    have k5 := hpw _ w4 w3
    rw [hsame.σ] at k5
    have k6 := mul_le_mul_of_nonneg_left hte hK'
    have k7 : K * ((G.W i).s ^ 2 + (G.W i).s ^ (2 + 20 * P₀.σ)) ≤ K * (Y + X) := by gcongr
    simp only [hroot]
    linarith
  have hfin := hglue _ _ _ _ fun t ht => ⟨bE t ht, bU t ht, bV t ht, bW t ht⟩
  refine le_trans ?_ hfin
  rw [EReal.coe_le_coe_iff]
  -- accounting
  obtain ⟨t₀, ht₀⟩ := hG.ne
  have hroots : ∑ i, root i ≤ A₅ * (2 : ℝ) ^ (-(P₀.σ * j)) * T := by
    have := rawSum_total hok.exp hok.d1 (hcl n) hBQ j G.W (fun i => G.rW i t₀) G.I G.emb
      (fun i => ((hG.raw i).2.2.2.2.2.2 t₀ ht₀).2.2.2.2.1) hG.inj fun i => by
        obtain ⟨g1, -⟩ := hG.raw i
        rw [hQs]
        exact ⟨(hcell _ g1).2.2.2.1.le, g1.2.2⟩
    rw [hTT, hsame.σ] at this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) this
    exact (rawSum_eq ((hG.raw i).2.2.2.2.2.2 t₀ ht₀).2.2.2.2.1).symm
  have hKr : K * ∑ i, root i ≤ δ / 4 * T := by
    calc K * ∑ i, root i ≤ K * (A₅ * (2 : ℝ) ^ (-(P₀.σ * j)) * T) := by gcongr
      _ = K * (A₅ * (2 : ℝ) ^ (-(P₀.σ * j))) * T := by ring
      _ ≤ _ := by gcongr; exact hj₂ j (le_trans (le_max_right _ _) hj)
  have hcard := hG.card
  have cU : (G.nU : ℝ) ≤ Nc := by exact_mod_cast (by omega : G.nU ≤ Nc)
  have cV : (G.nV : ℝ) ≤ Nc := by exact_mod_cast (by omega : G.nV ≤ Nc)
  have cW : (G.nW : ℝ) ≤ Nc := by exact_mod_cast (by omega : G.nW ≤ Nc)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hvol := congrArg (S.P.p * ·) hG.vol
  simp only [mul_add] at hvol
  have hbud' : ∑ i, a ^ 2 * (G.E i).vol * (qstar q (v (G.kE i)) + ε₁) +
      Λ * (∑ i, G.JU i ^ 2 * (G.U i).s ^ 3 + ∑ i, G.JV i ^ 2 * (G.V i).s ^ 3 + ∑ i, G.HW i ^ 2 * (G.W i).s ^ 3) ≤ C₁ * T := hbud
  have hX1 : X ≤ η' * T := by rw [hTe]; exact her1
  have hY1 : Y ≤ η' * T := by rw [hTe]; exact her2
  have sU : 0 ≤ ∑ i, G.JU i ^ 2 * (G.U i).s ^ 3 := Finset.sum_nonneg fun i _ => by
    have := (hcell _ (hG.regular i).1).2.2.2.1; positivity
  have sV : 0 ≤ ∑ i, G.JV i ^ 2 * (G.V i).s ^ 3 := Finset.sum_nonneg fun i _ => by
    have := (hcell _ (hG.inherited i).1).2.2.2.1; positivity
  have sW : 0 ≤ ∑ i, G.HW i ^ 2 * (G.W i).s ^ 3 := Finset.sum_nonneg fun i _ => by
    have := (hcell _ (hG.raw i).1).2.2.2.1; positivity
  set aU := ∑ i, G.JU i ^ 2 * (G.U i).s ^ 3
  set aV := ∑ i, G.JV i ^ 2 * (G.V i).s ^ 3
  set aW := ∑ i, G.HW i ^ 2 * (G.W i).s ^ 3
  have hCL : 0 < C' * L := by positivity
  have m1 : L * aU + C' * L * aV + 2 * K * aW ≤ Λ * (aU + aV + aW) := by
    rw [hΛ]
    have := mul_nonneg hL.le sV; have := mul_nonneg hL.le sW
    have := mul_nonneg hCL.le sU; have := mul_nonneg hCL.le sW
    have := mul_nonneg hK sU; have := mul_nonneg hK sV
    nlinarith
  have m2 : (G.nU : ℝ) * (L * X) + G.nV * (C' * L * X) + G.nW * (K * X) ≤ Nc * (L + C' * L + K) * X := by
    calc _ ≤ (Nc : ℝ) * (L * X) + Nc * (C' * L * X) + Nc * (K * X) := by gcongr
      _ = _ := by ring
  have m3 : (G.nV : ℝ) * ((C' * L * |C''| + |O|) * Y) + G.nW * (K * Y) + Eg * Y ≤
      (Nc * (C' * L * |C''| + K) + Nc * |O| + |Eg|) * Y := by
    calc _ ≤ (Nc : ℝ) * ((C' * L * |C''| + |O|) * Y) + Nc * (K * Y) + |Eg| * Y := by gcongr; exact le_abs_self _
      _ = _ := by ring
  have m4 : Nc * (L + C' * L + K) * X + (Nc * (C' * L * |C''| + K) + Nc * |O| + |Eg|) * Y ≤ δ / 4 * T := by
    calc _ ≤ Nc * (L + C' * L + K) * (η' * T) + (Nc * (C' * L * |C''| + K) + Nc * |O| + |Eg|) * (η' * T) := by gcongr
      _ = M * η' * T := by rw [hM]; ring
      _ ≤ _ := by
        gcongr
        rw [hη', mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have m5 : (G.nW : ℝ) * (K' * (η₂ * T)) ≤ δ / 4 * T := by
    calc _ ≤ (Nc : ℝ) * (K' * (η₂ * T)) := by gcongr
      _ = Nc * K' * η₂ * T := by ring
      _ ≤ _ := by
        gcongr
        have : 0 ≤ (Nc : ℝ) * K' := by positivity
        rw [hη₂, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have hCT : C * T = C₁ * T + δ * T := by rw [hδ]; ring
  have hδT : 0 ≤ δ * T := by positivity
  have e1 : δ / 4 * T = δ * T / 4 := by ring
  linarith


#print axioms opA1_of
#print axioms D8'v_of
#print axioms D_17g_of1
end FH.DR
