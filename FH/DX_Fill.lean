/-
FH.DX_Fill: the cost of a filling by regular cells (P5), inherited cells (Operation A) and raw cells (D.8′), at one state; common to Lemma D.17″
and Lemma D.20 (lines 3431, 3509). No assumption besides the cited statements.
-/
import FH.DX_OpB
import FH.DX_D17
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {A : PriorPreds} {P₀ : Params} {c : DConst} {Pal : Palette} {Ok : State → ℝ → Prop}

/-- cells with records depending on the crossing times `t ∈ Sl`; `U` regular, `V` with inherited faces, `W` with raw faces and root `(Rt, rt)` -/
structure Fill where
  m : ℕ
  Sl : Set (Fin m → ℝ)
  nU : ℕ
  U : Fin nU → Box
  rU : Fin nU → (Fin m → ℝ) → Record
  uU : Fin nU → Face → ℝ
  nV : ℕ
  V : Fin nV → Box
  rV : Fin nV → (Fin m → ℝ) → Record
  nW : ℕ
  W : Fin nW → Box
  rW : Fin nW → (Fin m → ℝ) → Record
  I : Fin nW → Finset Face
  uW : Fin nW → Face → ℝ
  Rt : Fin nW → Box
  rt : Fin nW → Record
  Rs : Fin nW → ℝ

/-- cells of side `s₀`, anchors `≤ An`, roots of side `d` with tests at `T`, tolerances `h`, `mult`; `Rw` bounds the visited sums. -/
structure FillOk (Pal : Palette) (P : Params) (c : DConst) (Cm Csep h mult : ℝ) (Nc : ℕ) (d s₀ An T Vol Rw : ℝ) (F : Fill) : Prop where
  ne : F.Sl.Nonempty
  card : F.nU + F.nV + F.nW ≤ Nc
  vol : ∑ i, (F.U i).vol + ∑ i, (F.V i).vol + ∑ i, (F.W i).vol = Vol
  reg : ∀ i, Near c (F.U i) ∧ (F.U i).s = s₀ ∧ (∀ f, |F.uU i f| ≤ An) ∧ ∀ t ∈ F.Sl, Regular Pal P (F.U i) (F.rU i t) (F.uU i)
  inh : ∀ i, Near c (F.V i) ∧ (F.V i).s = s₀ ∧ ∀ t ∈ F.Sl, InhPorts P Cm An (F.V i) (F.rV i t)
  raw : ∀ i, Near c (F.W i) ∧ (F.W i).s = s₀ ∧ (∀ f ∉ F.I i, |F.uW i f| ≤ An) ∧ (F.I i).Nonempty ∧ (F.Rt i).s = d ∧
    RootTests P mult (mult * P.C₀) P.ζ (d ^ (-(9 * P.σ)) * T) T (F.Rt i) (F.rt i) ∧ CondQ P (F.Rt i) (F.rt i) ∧
    ∀ t ∈ F.Sl, RawFrom P.B (F.Rt i) (F.rt i) (F.W i) (F.rW i t) (F.I i) ∧
      (∀ a ∈ (F.rW i t).added, ∀ r ∈ (F.rt i).clock, d ^ (-Csep) ≤ |a.t - r|) ∧
      SepStd P Csep (F.Rt i) (F.rt i) (F.W i) (F.rW i t) (F.I i) ∧ RawBox Pal P h (F.W i) (F.rW i t) (F.I i) (F.uW i) ∧
      (∀ T' ∈ allTiles P.B (F.W i), T'.f ∈ F.I i → Bad P h (F.W i) (F.rW i t) T' → T'.width (F.W i) ≤ d ^ P.ζ) ∧
      rawSum P h (F.W i) (F.rW i t) (F.I i) ≤ F.Rs i ∧ badVol P h (F.W i) (F.rW i t) (F.I i) ≤ d ^ (-(9 * P.σ)) * T
  rsum : ∑ i, F.Rs i ≤ Rw

/-- gluing of the cells to a kernel `Z` with loss `loss`, together with a part of log-kernel at least `y` -/
def FillGlue (S : State) (F : Fill) (loss : ℝ) (Z : ℝ≥0∞) : Prop :=
  ∀ (xU : Fin F.nU → ℝ) (xV : Fin F.nV → ℝ) (xW : Fin F.nW → ℝ),
    (∀ t ∈ F.Sl, (∀ i e, Ext.ok (F.U i) (F.rU i t) e → lower (xU i) (Zfree S 0 e (F.U i) (F.rU i t))) ∧
      (∀ i e, Ext.ok (F.V i) (F.rV i t) e → lower (xV i) (Zfree S 0 e (F.V i) (F.rV i t))) ∧
      (∀ i e, Ext.ok (F.W i) (F.rW i t) e → lower (xW i) (Zfree S 0 e (F.W i) (F.rW i t)))) →
    lower (∑ i, xU i + ∑ i, xV i + ∑ i, xW i - loss) Z

/-- `d^{2+20σ}` and `d²(1+log d)²` are `o(T)` when `T ≥ κ²d^{2+50σ}` -/
theorem X_small {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) {η : ℝ} (hη : 0 < η) : ∃ d₀ : ℝ, 1 ≤ d₀ ∧ ∀ d T : ℝ, d₀ ≤ d →
    κ ^ 2 * d ^ (2 + 50 * σ) ≤ T → d ^ (2 + 20 * σ) ≤ η * T := by
  have : Tendsto (fun d : ℝ => κ⁻¹ ^ 2 * d ^ (-(30 * σ))) atTop (𝓝 (κ⁻¹ ^ 2 * 0)) := (tendsto_rpow_neg_atTop (by linarith)).const_mul _
  rw [mul_zero] at this
  obtain ⟨d₁, h1⟩ := eventually_atTop.1 (this.eventually_le_const hη)
  refine ⟨max d₁ 1, le_max_right _ _, fun d T hd hT => ?_⟩
  have h2 := h1 d ((le_max_left _ _).trans hd)
  have hd0 : 0 < d := by linarith [(le_max_right d₁ 1).trans hd]
  have hT0 : 0 ≤ T := le_trans (by positivity) hT
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 hT0)
  calc d ^ (2 + 20 * σ) = κ⁻¹ ^ 2 * d ^ (-(30 * σ)) * (κ ^ 2 * d ^ (2 + 50 * σ)) := by
        rw [show κ⁻¹ ^ 2 * d ^ (-(30 * σ)) * (κ ^ 2 * d ^ (2 + 50 * σ)) = (κ⁻¹ * κ) ^ 2 * (d ^ (-(30 * σ)) * d ^ (2 + 50 * σ)) by ring,
          inv_mul_cancel₀ hκ.ne', ← Real.rpow_add hd0, one_pow, one_mul]; congr 1; ring
    _ ≤ _ := by gcongr

set_option maxHeartbeats 20000000 in
/-- **The cost of a filling**: at most `Ĉ(N·An²s₀³ + Rw) + ηT`. `Ĉ` and the bound `A₀` for the anchors do not depend on the number of cells,
the mesh, `C_m` or `C_sep`. -/
theorem fill_cost {cH C₁ Cρ : ℝ} (hcH : 0 < cH) (hex : ∃ S, StateOk P₀ c S) (hOkM : ∀ S D, Ok S D → DR.MeasOk S.Φ) (h14 : DR.D_14g A P₀ c Pal Ok)
    (h8 : D8at P₀ c Pal cH C₁ Cρ) (hA : DR.OpA1 P₀ c Pal) : ∃ Ch : ℝ, 0 ≤ Ch ∧ ∃ A₀ > 0,
    ∀ (Cm Csep Eg κ η : ℝ) (Nc e : ℕ), 0 ≤ Cm → 0 ≤ Eg → 0 < κ → 0 < η → ∃ d₀ : ℝ, 1 ≤ d₀ ∧ ∀ (S : State) (D : ℝ), StateOk P₀ c S → SPrior_D A c S D → Ok S D →
    ∀ (d h mult An T Vol Rw : ℝ) (F : Fill) (Z : ℝ≥0∞), d₀ ≤ d → d ≤ D → 0 < h → h ≤ 2 * S.P.h₀ → 1 ≤ mult → mult ≤ 2 → 0 ≤ An → An ≤ A₀ →
      κ ^ 2 * d ^ (2 + 50 * S.P.σ) ≤ T → FillOk Pal S.P c Cm Csep h mult Nc d (d / 2 ^ e) An T Vol Rw F →
      FillGlue S F (Eg * (d ^ 2 * (1 + Real.log d) ^ 2)) Z →
      lower (S.P.p * Vol - Ch * ((F.nU + F.nV + F.nW : ℕ) * (An ^ 2 * (d / 2 ^ e) ^ 3) + Rw) - η * T) Z := by
  classical
  obtain ⟨S₀, hS₀⟩ := hex
  have hσ : 0 < P₀.σ := by rw [← hS₀.same.σ]; exact hS₀.exp.σpos
  have hσ1 : 40 * P₀.σ ≤ 1 := by
    rw [← hS₀.same.σ]; linarith [hS₀.exp.s1, hS₀.exp.θγ, hS₀.exp.θpos, hS₀.exp.σpos]
  have hζ : P₀.ζ ≤ 1 - 14 * P₀.σ := by rw [← hS₀.same.σ, ← hS₀.same.ζ]; linarith [hS₀.exp.s2, hS₀.exp.σpos]
  obtain ⟨L, hL1, h14⟩ := DR.D_14g_one h14
  obtain ⟨C', hC', cA, hcA, hA⟩ := hA
  have hm1 : 0 < max c.Cra 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hhst : 0 < c.hstar := hS₀.d1.hspos
  set hb : ℝ := min cH (c.hstar / (2 * max c.Cra 1)) with hhb
  have hhb0 : 0 < hb := lt_min hcH (by positivity)
  have hhb1 : hb ≤ c.hstar := (min_le_right _ _).trans (div_le_self hhst.le (by linarith [le_max_right c.Cra 1]))
  set Ct := |C₁| + |Cρ| with hCt
  have hCt0 : 0 ≤ Ct := by positivity
  have hL0 : 0 ≤ L := by linarith
  refine ⟨L * (1 + C' + 2 * Ct), by positivity, min cA hb, lt_min hcA hhb0, ?_⟩
  intro Cm Csep Eg κ η Nc e hCm hEg hκ hη
  obtain ⟨C'', O, w₀, hA⟩ := hA Cm hCm
  set rs : ℝ := 2 * P₀.B with hrs
  obtain ⟨K', L₀, hK', hraw⟩ := raw_cell19 hcH h8 rs Csep le_rfl
  set M : ℝ := L + C' * L * (1 + |C''|) + |O| + 2 * (L * Ct) with hM
  have hM0 : 0 ≤ M := by positivity
  set η' : ℝ := η / (2 * M * Nc + Nc + 1) with hη'
  have hdn : 0 < 2 * M * Nc + Nc + 1 := by positivity
  have hη'0 : 0 < η' := by positivity
  obtain ⟨d₁, hd₁, hsm1⟩ := errB_small hσ hσ1 hκ K' 0 rs hK' le_rfl (by positivity) hη'0
  obtain ⟨d₂, hd₂, hsm2⟩ := errB_small hσ hσ1 hκ 0 Eg rs le_rfl hEg (by positivity) hη'0
  obtain ⟨d₃, hd₃, hsm3⟩ := errB_small hσ hσ1 hκ 0 1 rs le_rfl zero_le_one (by positivity) hη'0
  obtain ⟨d₄, hd₄, hsm4⟩ := X_small hσ hκ hη'0
  refine ⟨max d₁ (max d₂ (max d₃ (max d₄ (max L₀ (2 ^ e * max w₀ rs))))), hd₁.trans (le_max_left _ _), ?_⟩
  intro S D hok hprior hO d h mult An T Vol Rw F Z hd hdD hh hh2 hmu1 hmu2 hAn0 hAn hT hF hG
  simp only [max_le_iff] at hd
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hd
  have hMe := hOkM _ _ hO
  have hsame := hok.same
  have eσ : S.P.σ = P₀.σ := hsame.σ
  have eζ : S.P.ζ = P₀.ζ := hsame.ζ
  rw [← eσ] at hsm1 hsm2 hsm3 hsm4 hσ hσ1 hζ
  rw [← eζ] at hζ
  have hd1 : 1 ≤ d := hd₁.trans m1
  have hd0 : 0 < d := by linarith
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hT' : κ ^ 2 * d ^ (2 + 20 * S.P.σ) ≤ T := le_trans (by gcongr <;> linarith) hT
  set s₀ := d / 2 ^ e with hs₀
  have h2e : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have hs0d : s₀ ≤ d := div_le_self hd0.le h2e
  have hs0 : max w₀ rs ≤ s₀ := by rw [hs₀, le_div_iff₀ (by positivity)]; linarith
  have hBr : (S.P.B : ℝ) ≤ rs := by rw [hsame.B, hrs]; have : (0 : ℝ) ≤ P₀.B := by positivity
                                    linarith
  have hrs0 : rs ≤ s₀ := (le_max_right _ _).trans hs0
  have hB1 : (1 : ℝ) ≤ S.P.B := by
    obtain ⟨i, hi⟩ := hok.d1.Bdy
    have : 1 ≤ S.P.B := by rw [hi]; exact Nat.mul_pos (by norm_num [b₀]) (by positivity)
    exact_mod_cast this
  have hs01 : 1 ≤ s₀ := hB1.trans (hBr.trans hrs0)
  have hs00 : 0 < s₀ := by linarith
  set X := d ^ (2 + 20 * S.P.σ) with hX
  set Y := d ^ 2 * (1 + Real.log d) ^ 2 with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hld : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hls : 0 ≤ Real.log s₀ := Real.log_nonneg hs01
  have hlsd : Real.log s₀ ≤ Real.log d := Real.log_le_log hs00 hs0d
  have q1 := hsm1 d T m1 hT'
  have q2 := hsm2 d T m2 hT'
  have q3 := hsm3 d T m3 hT'
  have q4 : X ≤ η' * T := hsm4 d T m4 hT
  rw [zero_mul, add_zero] at q1
  rw [zero_mul, zero_add] at q2 q3
  rw [one_mul] at q3
  have hXs : s₀ ^ (2 + 20 * S.P.σ) ≤ X := Real.rpow_le_rpow hs00.le hs0d (by linarith)
  have hYs : s₀ ^ 2 * (1 + Real.log s₀) ^ 2 ≤ Y := by rw [hY]; gcongr
  have hY2 : s₀ ^ 2 ≤ Y := by
    refine le_trans ?_ hYs
    have : 1 ≤ (1 + Real.log s₀) ^ 2 := one_le_pow₀ (by linarith)
    exact le_mul_of_one_le_right (by positivity) this
  set J3 := An ^ 2 * s₀ ^ 3 with hJ3
  have hJ30 : 0 ≤ J3 := by positivity
  set er := M * (X + Y) + η' * T with her
  have her0 : 0 ≤ er := by positivity
  have hAcA : An ≤ cA := hAn.trans (min_le_left _ _)
  have hAhb : An ≤ hb := hAn.trans (min_le_right _ _)
  have hP5 : ∀ w ≤ D, P5At c Pal L S w := fun w hw Q' lam' v' J e' b1 b2 b3 b4 b5 b6 b7 =>
    h14 S D hok hprior hO Q' lam' v' J e' b1 b2 (b3.trans hw) b4 b5 b6 b7
  have key : ∀ t ∈ F.Sl, (∀ i e, Ext.ok (F.U i) (F.rU i t) e → lower (S.P.p * (F.U i).vol - (L * (1 + C' + 2 * Ct) * J3 + er)) (Zfree S 0 e (F.U i) (F.rU i t))) ∧
      (∀ i e, Ext.ok (F.V i) (F.rV i t) e → lower (S.P.p * (F.V i).vol - (L * (1 + C' + 2 * Ct) * J3 + er)) (Zfree S 0 e (F.V i) (F.rV i t))) ∧
      (∀ i e, Ext.ok (F.W i) (F.rW i t) e → lower (S.P.p * (F.W i).vol - (L * (1 + C' + 2 * Ct) * (J3 + F.Rs i) + er)) (Zfree S 0 e (F.W i) (F.rW i t))) := by
    intro t ht
    refine ⟨fun i e' he => ?_, fun i e' he => ?_, fun i e' he => ?_⟩
    · obtain ⟨g1, g2, g3, g4⟩ := hF.reg i
      refine le_trans ?_ (h14 S D hok hprior hO (F.U i) (F.rU i t) (F.uU i) An e' g1 (by rw [g2]; linarith) (by rw [g2]; linarith) he (g4 t ht) g3 (hAhb.trans hhb1))
      rw [EReal.coe_le_coe_iff]
      have e1 : Wc S.P (F.U i).s An ≤ J3 + X := by unfold Wc; rw [g2]; linarith
      have e2 := mul_le_mul_of_nonneg_left e1 hL0
      have e3 : L * J3 ≤ L * (1 + C' + 2 * Ct) * J3 := by
        have : L ≤ L * (1 + C' + 2 * Ct) := le_mul_of_one_le_right hL0 (by linarith)
        gcongr
      have e4 : L * X ≤ er := by
        have : L * X ≤ M * (X + Y) := mul_le_mul (by rw [hM]; have : 0 ≤ C' * L * (1 + |C''|) + |O| + 2 * (L * Ct) := by positivity
                                                     linarith) (by linarith) hX0 hM0
        have : 0 ≤ η' * T := by positivity
        linarith
      linarith
    · obtain ⟨g1, g2, g3⟩ := hF.inh i
      refine le_trans ?_ (hA S hok hMe (F.V i) (F.rV i t) An L e' g1 (by rw [g2]; linarith) (by rw [g2]; exact (le_max_left _ _).trans hs0) he (g3 t ht) hAn0 hAcA hL1
        fun Q' lam' v' J e'' b1 b2 b3 b4 b5 b6 b7 => h14 S D hok hprior hO Q' lam' v' J e'' b1 b2 (by rw [g2] at b3; linarith) b4 b5 b6 b7)
      rw [EReal.coe_le_coe_iff]
      unfold errA
      rw [g2]
      have k3 : O * (s₀ ^ 2 * (1 + Real.log s₀) ^ 2) ≤ |O| * Y := mul_le_mul (le_abs_self _) hYs (by positivity) (abs_nonneg _)
      have k4 : C'' * s₀ ^ 2 ≤ |C''| * Y := mul_le_mul (le_abs_self _) hY2 (by positivity) (abs_nonneg _)
      have k5 : C' * L * (An ^ 2 * s₀ ^ 3 + s₀ ^ (2 + 20 * S.P.σ) + C'' * s₀ ^ 2) ≤ C' * L * (J3 + X + |C''| * Y) := by gcongr
      have k6 : C' * L * J3 ≤ L * (1 + C' + 2 * Ct) * J3 := by
        have : C' * L ≤ L * (1 + C' + 2 * Ct) := by nlinarith
        gcongr
      have k7 : C' * L * (X + |C''| * Y) + |O| * Y ≤ M * (X + Y) := by
        have r1 : X + |C''| * Y ≤ (1 + |C''|) * (X + Y) := by nlinarith [mul_nonneg (abs_nonneg C'') hX0]
        have r2 : C' * L * (X + |C''| * Y) ≤ C' * L * ((1 + |C''|) * (X + Y)) := by gcongr
        have r3 : |O| * Y ≤ |O| * (X + Y) := by gcongr; linarith
        have r4 : 0 ≤ (L + 2 * (L * Ct)) * (X + Y) := by positivity
        rw [hM]; nlinarith
      have : 0 ≤ η' * T := by positivity
      rw [her]
      linarith
    · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hF.raw i
      obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := g8 t ht
      have hh' := hraw S L hL0 ⟨hok, hMe⟩ h mult (F.Rt i) (F.W i) (F.rt i) (F.rW i t) (F.I i) (F.uW i) An An An S.P.ζ (d ^ (-(9 * S.P.σ)) * T) T e'
        hh hh2 hmu1 hmu2 (by rw [g5]; exact m5) (by rw [g2, g5]; exact hs0d) (hP5 _ (by rw [g2]; linarith)) g1 (by rw [g2]; exact hrs0) he g4 (Or.inl rfl) hT0
        (by positivity) g6 p1 g7 (by rw [g5]; exact p2) p3.slotsOk (by rw [g5]; exact p5) p4 g3 hAn0 hAhb (fun f hf _ => g3 f hf) (fun f hf _ => g3 f hf)
      refine le_trans ?_ hh'
      rw [EReal.coe_le_coe_iff, g5, g2]
      have z2 : K' * (d ^ (4 * S.P.σ) * ((1 + d ^ (2 * S.P.σ)) * (d ^ 2 + badVol S.P h (F.W i) (F.rW i t) (F.I i)) + d ^ (-(9 * S.P.σ)) * T) +
          (max rs (2 * d ^ S.P.ζ)) * d ^ S.P.σ * T / d + d ^ 2 * (1 + Real.log d)) ≤ η' * T := by
        refine le_trans ?_ q1
        gcongr
        exact hd1
      have z1 : L * Ct * (An ^ 2 * s₀ ^ 3 + An ^ 2 * s₀ ^ 3 + s₀ ^ 2 + rawSum S.P h (F.W i) (F.rW i t) (F.I i) + s₀ ^ (2 + 20 * S.P.σ)) ≤
          L * Ct * (2 * J3 + Y + F.Rs i + X) := by
        have : An ^ 2 * s₀ ^ 3 + An ^ 2 * s₀ ^ 3 + s₀ ^ 2 + rawSum S.P h (F.W i) (F.rW i t) (F.I i) + s₀ ^ (2 + 20 * S.P.σ) ≤ 2 * J3 + Y + F.Rs i + X := by linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have hRs : 0 ≤ F.Rs i := le_trans (Finset.sum_nonneg fun T' hT' => by
        have := width_ge (by exact_mod_cast hB1) (show (S.P.B : ℝ) ≤ (F.W i).s by rw [g2]; linarith) (Finset.mem_filter.1 hT').1
        have : 0 ≤ T'.width (F.W i) := by linarith
        positivity) p6
      have z3 : L * Ct * (2 * J3 + Y + F.Rs i + X) ≤ L * (1 + C' + 2 * Ct) * (J3 + F.Rs i) + M * (X + Y) := by
        have r1 : 0 ≤ L * Ct := by positivity
        have r2 : 0 ≤ L * (1 + C') * (J3 + F.Rs i) + L * Ct * F.Rs i := by positivity
        have r3 : L * Ct * (X + Y) ≤ M * (X + Y) := by
          have : L * Ct ≤ M := by rw [hM]; have : 0 ≤ L + C' * L * (1 + |C''|) + |O| := by positivity
                                  linarith
          gcongr
        nlinarith
      rw [her]
      linarith
  have hfin := hG _ _ _ key
  refine le_trans ?_ hfin
  rw [EReal.coe_le_coe_iff]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNc : ((F.nU + F.nV + F.nW : ℕ) : ℝ) ≤ Nc := by exact_mod_cast hF.card
  have t1 : ((F.nU + F.nV + F.nW : ℕ) : ℝ) * er + Eg * Y ≤ η * T := by
    calc _ ≤ Nc * er + η' * T := by gcongr
      _ ≤ Nc * (M * (η' * T + η' * T) + η' * T) + η' * T := by rw [her]; gcongr
      _ = η' * (2 * M * Nc + Nc + 1) * T := by ring
      _ = η * T := by rw [hη', div_mul_cancel₀ _ hdn.ne']
  have t2 : L * (1 + C' + 2 * Ct) * ∑ i, F.Rs i ≤ L * (1 + C' + 2 * Ct) * Rw := by have := hF.rsum; gcongr
  rw [← hF.vol]
  push_cast at t1 ⊢
  linarith

#print axioms fill_cost
end FH
