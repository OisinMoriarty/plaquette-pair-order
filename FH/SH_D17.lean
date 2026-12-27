/-
FH.SH_D17: **Theorem D.17 (unpinned lower)** in the form `D_17O` (`DR.D_17g` for records whose caps satisfy the order `O`) from (P5) (`DR.D_14g`), Lemma D.17″ (`DR.D_17''g`), the repaired Lemma D.8′ (`D8atO`), Lemma D.16(i) and the approximation of
the minimiser (`Field17`: Lemmas E.13, E.20, E.21, Theorem E.15). `Grid_ports`, `Core_grid17v` and Operation A are NOT hypotheses: the grid, its ports, the balance, the gluing and the count of the visited tiles are proved (FH.SH_G1 - SH_G7, SH_D17b).
The planes are the dyadic planes of the root itself; no cell has faces inherited from another grid. No axioms, no `sorry`.
-/
import FH.SH_D17b
import FH.SH_RStatement
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH
open FH
variable {A : PriorPreds} {P₀ : Params} {c : DConst} {Pal : Palette} {Ok : State → ℝ → Prop}
/-- **Theorem D.17** for records whose caps satisfy the order `O` ("with the caps in the order of B.D3", v25-21) -/
def D_17O (O : Params → Box → Record → Prop) (A : PriorPreds) (P₀ : Params) (c : DConst) (Ok : State → ℝ → Prop) : Prop := ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) → ∀ (qj : ℕ → V3_D → ℝ) (q : V3_D → ℝ), Density R qj q →
  ∀ (Q : ℕ → Box) (lam : ℕ → Record) (ext : ℕ → Ext) (A₅ Csep : ℝ) (l : FluxSys_D),
    (∀ n, (Q n).s = R.D n ∧ (Q n).IsNearCube c.k₀ ∧ (ext n).ok (Q n) (lam n)) →
    (∀ n, ClassA (R.S n).P A₅ Csep (Q n) (lam n) ∧ CapsNear (Q n) (lam n)) → (∀ n, O (R.S n).P (Q n) (lam n)) →
    FluxConv R (fun n => aR (R.S n).P (R.D n)) Q lam l → tot l = 0 →
    ∀ C : ℝ, Cmin q l < ENNReal.ofReal C → ∀ᶠ n in atTop,
      lower ((R.S n).P.p * (Q n).vol - C * TR (R.S n).P (R.D n)) (Zfree (R.S n) 0 (ext n) (Q n) (lam n))
theorem D_17O_true : D_17O (fun _ _ _ => True) A P₀ c Ok ↔ DR.D_17g A P₀ c Ok :=
  ⟨fun h R a qj q hq Q lam ext A₅ Cs l b1 b2 b3 b4 => h R a qj q hq Q lam ext A₅ Cs l b1 b2 (fun _ => trivial) b3 b4, fun h R a qj q hq Q lam ext A₅ Cs l b1 b2 _ b3 b4 => h R a qj q hq Q lam ext A₅ Cs l b1 b2 b3 b4⟩
/-- the sum of the costs of the cells -/
theorem sum_Fc {L C3 K' a η η' s Er Z : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C3) (hs : 0 ≤ s) {e : ℕ} {K : Finset K3} (hK : K ⊆ cubes e) {pE b : K3 → ℝ} (hEr : 0 ≤ Er) (hZ : 0 ≤ K' * Z) :
    ∑ κ ∈ cubes e, Fc17 L C3 K' a η η' s Er Z K pE b κ ≤ a ^ 2 * s ^ 3 * ((1 + η') * ∑ k ∈ K, pE k + 4 * L * (1 + C3) * ∑ k ∈ cubes e \ K, b k ^ 2 + 4 * L * (1 + C3) * η ^ 2 * 8 ^ e) + 8 ^ e * (L * (1 + C3) * Er + K' * Z) := by
  classical
  have hE0 : 0 ≤ L * (1 + C3) * Er + K' * Z := by positivity
  have hc : ((cubes e \ K).card : ℝ) ≤ 8 ^ e := by rw [← card_cubes]; exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  rw [← Finset.sum_sdiff hK]
  have h1 : ∑ κ ∈ K, Fc17 L C3 K' a η η' s Er Z K pE b κ = a ^ 2 * s ^ 3 * ((1 + η') * ∑ k ∈ K, pE k) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun κ hκ => by unfold Fc17; rw [if_pos hκ]; ring
  have h2 : ∑ κ ∈ cubes e \ K, Fc17 L C3 K' a η η' s Er Z K pE b κ ≤ ∑ κ ∈ cubes e \ K, (a ^ 2 * s ^ 3 * (4 * L * (1 + C3)) * b κ ^ 2 + (a ^ 2 * s ^ 3 * (4 * L * (1 + C3) * η ^ 2) + (L * (1 + C3) * Er + K' * Z))) := by
    refine Finset.sum_le_sum fun κ hκ => ?_
    unfold Fc17; rw [if_neg (Finset.mem_sdiff.1 hκ).2]
    have : (a * (b κ + η)) ^ 2 * s ^ 3 ≤ a ^ 2 * (2 * b κ ^ 2 + 2 * η ^ 2) * s ^ 3 := by
      rw [mul_pow]; gcongr; nlinarith [sq_nonneg (b κ - η)]
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * L * (1 + C3) by positivity)
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h2
  have h3 : ((cubes e \ K).card : ℝ) * (a ^ 2 * s ^ 3 * (4 * L * (1 + C3) * η ^ 2) + (L * (1 + C3) * Er + K' * Z)) ≤ 8 ^ e * (a ^ 2 * s ^ 3 * (4 * L * (1 + C3) * η ^ 2) + (L * (1 + C3) * Er + K' * Z)) := by gcongr
  rw [h1]; linarith
set_option maxHeartbeats 16000000 in
theorem D_17_raw {O : Params → Box → Record → Prop} {cH C₁ Cρ cper C₃ Cq : ℝ} (hcH : 0 < cH) (hOkM : ∀ S D, Ok S D → DR.MeasOk S.Φ) (hfit : Pal.Fits P₀.B) (hnum : 2 * (P₀.B ^ 2 + 16) ≤ Pal.N)
    (h14 : DR.D_14g A P₀ c Pal Ok) (h17 : DR.D_17''g A P₀ c Pal Ok) (h8 : RawBound (fun S => Supp S.Φ) O P₀ c Pal cH C₁ Cρ) (hcper : 0 < cper) (h16 : D_16_ig A P₀ c Ok cper C₃ Cq) (hF : Field17) : D_17O O A P₀ c Ok := by
  classical
  intro R hRO qj q hq Q lam ext A₅ Csep l hQ hcl hOr hflux htot C hC
  have he := R.exp
  have hσ := he.σpos
  have hγ : 0 < P₀.γ := by linarith [he.θpos, he.θγ]
  have hd0 := (R.ok 0).d1
  have hhs : 0 < c.hstar := hd0.hspos
  have hE1 : E1 q := by
    obtain ⟨_, _, h1, h2, _⟩ := h16 R hRO qj q hq
    exact ⟨h1, cper, C₃, hcper, fun z => ⟨(h2 z).1, (h2 z).2.1⟩⟩
  have hE14 : E14 l := E14_limitA R Q lam l (fun n => ⟨(hQ n).1, (hQ n).2.1⟩) (fun n => (hcl n).1) hflux
  obtain ⟨L, hL1, h14⟩ := DR.D_14g_one h14
  have hL : 0 ≤ L := by linarith
  set Cs := max Csep 10 with hCs
  obtain ⟨K', L₀, hK', hraw⟩ := h8 (2 * (P₀.B : ℝ)) Cs le_rfl
  set C3 := |C₁| + |Cρ| with hC3
  have hC30 : 0 ≤ C3 := by positivity
  obtain ⟨C₂, hC₂0, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hC
  have hCC : C₂ < C := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hC₂0).1 h2
  set δ := C - C₂ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set Λ := 4 * L * (1 + C3) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  obtain ⟨Mv, hMv, ε₁, hε₁, hF⟩ := hF q hE1 l hE14 htot C₂ h1 Λ hΛ0
  obtain ⟨ε', hε', h17⟩ := DR.D17_exposed_v h17 Mv hMv ε₁ hε₁
  obtain ⟨N, z, v, hzv, hF⟩ := hF ε' hε'
  obtain ⟨j₁, h17⟩ := h17 R hRO qj q hq N z v hzv
  obtain ⟨j₂, hj₂⟩ : ∃ j₂ : ℕ, ∀ j ≥ j₂, L * C3 * (A₅ * (2 : ℝ) ^ (-(P₀.σ * j))) ≤ δ / 4 := by
    have h3 : Tendsto (fun j : ℕ => (2 : ℝ) ^ (-(P₀.σ * j))) atTop (𝓝 0) := by
      have h4 : Tendsto (fun j : ℕ => ((2 : ℝ) ^ (-P₀.σ)) ^ j) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
      refine h4.congr fun j => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have h5 := (h3.const_mul A₅).const_mul (L * C3)
    rw [mul_zero, mul_zero] at h5
    exact eventually_atTop.1 (h5.eventually_le_const (by linarith))
  obtain ⟨e, hej, g, b, K, kE, hfld, hexpK, hcost⟩ := hF (max (max j₁ j₂) 3)
  simp only [max_le_iff, ge_iff_le] at hej
  obtain ⟨⟨hej1, hej2⟩, hej3⟩ := hej
  have hKs : K ⊆ cubes e := fun k hk => (hexpK k hk).1
  set pE : K3 → ℝ := fun k => qstar q (v (kE k)) + ε₁ with hpE
  have hpE0 : ∀ k, 0 ≤ pE k := fun k => add_nonneg (qstar_nonneg hE1 _) hε₁.le
  -- the small number `η`
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η > 0, η ≤ ε' / 4 ∧ η * C₂ + Λ * η ^ 2 ≤ δ / 4 := by
    refine ⟨min (min 1 (ε' / 4)) (δ / 4 / (C₂ + Λ + 1)), by positivity, (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    set η := min (min 1 (ε' / 4)) (δ / 4 / (C₂ + Λ + 1))
    have k0 : 0 < η := by positivity
    have k1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have k2 : η * (C₂ + Λ + 1) ≤ δ / 4 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have k3 : η ^ 2 ≤ η := by nlinarith
    have k4 : Λ * η ^ 2 ≤ Λ * η := by gcongr
    nlinarith
  obtain ⟨B, hB0, hB⟩ := gx_bd e g
  obtain ⟨Bb, hBb0, hBb⟩ : ∃ Bb : ℝ, 0 ≤ Bb ∧ ∀ k ∈ cubes e, b k ≤ Bb :=
    ⟨∑ k ∈ cubes e, |b k|, by positivity, fun k hk => (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |b k|) (fun k _ => abs_nonneg _) hk)⟩
  set M4 : ℝ := 50 * 400 ^ e with hM4
  have hM40 : 0 < M4 := by positivity
  set κ' := η / M4 with hκ'
  have hκ'0 : 0 < κ' := by positivity
  set m0 : ℝ := min (min cH (c.hstar / (2 * max c.Cra 1))) c.hstar with hm0
  have hm00 : 0 < m0 := by
    have : 0 < max c.Cra 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    rw [hm0]; positivity
  have hsm := R.Dneg hγ
  have small : ∀ X : ℝ, ∀ x > 0, ∀ᶠ n in atTop, R.D n ^ (-P₀.γ) * X ≤ x := fun X x hx => by
    have := hsm.mul_const X; rw [zero_mul] at this; exact this.eventually_le_const hx
  have hdiv : Tendsto (fun n => R.D n / 2 ^ e) atTop atTop := R.top.atTop_div_const (by positivity)
  have hcP : (0 : ℝ) ≤ c.cP := le_trans (by positivity) hd0.cPb
  have hBp : 0 < P₀.B := by
    obtain ⟨i, hi⟩ := (R.ok 0).d1.Bdy
    rw [← (R.ok 0).same.B, hi]; exact Nat.mul_pos (by norm_num [b₀]) (by positivity)
  have hBR : (0 : ℝ) < P₀.B := by exact_mod_cast hBp
  have hk0 : 0 ≤ c.k₀ := by have h1 := hd0.k0; have : (0:ℝ) ≤ b₀ := by positivity
                            have : (0:ℝ) ≤ (R.S 0).P.B := by positivity
                            linarith
  have hfe : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (e + 1), ∀ T ∈ tilesAt j, |flux (R.S n).P (Q n) (lam n) T / (aR (R.S n).P (R.D n) * R.D n ^ 2) - l T| ≤ κ' := by
    rw [Finset.eventually_all]; intro j _
    rw [Finset.eventually_all]; intro T hT
    have h1 := hflux T (by obtain ⟨rfl, h⟩ := mem_tilesAt_D.1 hT; exact h)
    have h2 := (h1.sub_const (l T)).abs
    rw [sub_self, abs_zero] at h2
    exact h2.eventually_le_const hκ'0
  have hζD : ∀ᶠ n in atTop, 3 * R.D n ^ P₀.ζ ≤ R.D n / 2 ^ e := by
    filter_upwards [rpow_small R he.ζlt (show (0:ℝ) < 1 / 3 / 2 ^ e by positivity)] with n hn
    rw [Real.rpow_one] at hn
    calc _ ≤ 3 * (1 / 3 / 2 ^ e * R.D n) := by gcongr
      _ = _ := by ring
  set K1 : ℝ := 8 * ((P₀.B : ℝ) ^ 2 + 8) with hK1
  set lt : ℝ := |Real.log (P₀.τ / 2)| with hlt
  have hlt0 : 0 ≤ lt := abs_nonneg _
  set W1 : ℝ := L * (1 + C3) * 2 + K' + (288 + K1 * (lt + Cs)) with hW1
  have hCs0 : 10 ≤ Cs := le_max_right _ _
  have hW10 : 0 ≤ W1 := by positivity
  set η₂ : ℝ := δ / 4 / (8 ^ e * (W1 + 1)) with hη₂
  have hη₂0 : 0 < η₂ := by positivity
  have hD2 : ∀ᶠ n in atTop, 1 / R.D n ^ (2 - P₀.γ) ≤ κ' := by
    have := (R.Dneg (show 0 < 2 - P₀.γ by linarith [he.γhalf])).eventually_le_const hκ'0
    filter_upwards [this] with n hn
    rw [Real.rpow_neg (by linarith [R.one n])] at hn
    simpa using hn
  filter_upwards [hfe, h17 e hej1, small B (1 / 128) (by norm_num), small (Bb + η) m0 hm00, small η (1 / 128) (by norm_num), hdiv.eventually_gt_atTop (2 * (P₀.B : ℝ)), hdiv.eventually_ge_atTop (c.k₀ / 2 + 4 * c.cP),
    hdiv.eventually_ge_atTop (7 * (c.k₀ / 2 + 4 * c.cP) / η), R.top.eventually_ge_atTop (max L₀ (16 * c.k₀ + P₀.B)), hζD, rpow_small R (show 2 + 20 * P₀.σ < 3 - 2 * P₀.γ by linarith [he.s1]) hη₂0, log2_small R hη₂0,
    terminals_small R (2 * (P₀.B : ℝ)) hη₂0, (R.Dneg one_pos).eventually_le_const Pal.hgap,
    (by have := (R.Dneg one_pos).const_mul (4 * (4 + (e + 1) * K1 + 1)); rw [mul_zero] at this; exact this.eventually_le_const Pal.hlen :
      ∀ᶠ n in atTop, 4 * (4 + (e + 1) * K1 + 1) * R.D n ^ (-(1:ℝ)) ≤ Pal.len), hD2] with n hfn hexp s1 s2 s3 w1 w2 w3 hbig w4 er1 er2 hterm e6 e7 hd2
  simp only [max_le_iff] at hbig
  have hok := R.ok n
  have hsame := hok.same
  have hD1 := R.one n
  have hQn := hQ n
  set S := R.S n with hS
  set D := R.D n with hD
  have hD0 : 0 < D := by linarith
  have hQs : (Q n).s = D := hQn.1
  set a := aR S.P D with ha
  have haγ : a = D ^ (-P₀.γ) := by rw [ha]; unfold aR; rw [hsame.γ]
  have ha0 : 0 < a := by rw [haγ]; positivity
  rw [← haγ] at s1 s2 s3
  set T := TR S.P D with hT
  have hTa : T = a ^ 2 * D ^ 3 := rfl
  have hTe : T = D ^ (3 - 2 * P₀.γ) := by
    rw [hT]; unfold TR; rw [← ha, haγ, ← Real.rpow_natCast (D ^ (-P₀.γ)) 2, ← Real.rpow_mul hD0.le, ← Real.rpow_natCast D 3, ← Real.rpow_add hD0]
    congr 1; push_cast; ring
  have hTT : TT S.P ⊤ (Q n).s = T := by
    rw [hQs, hT]; unfold TT TR aR; rw [amp_top _ hok.exp.p1pos _ hD0]
  have hT0 : 0 < T := by rw [hTe]; positivity
  have hCsD : D ^ (-Cs) ≤ D ^ (-(1:ℝ)) := Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
  have hQN : Near c (Q n) := by
    have hK : c.k₀ ≤ Kn c (Q n).s := by
      unfold Kn
      refine le_min le_rfl ?_
      rw [hQs]; linarith [hbig.2]
    obtain ⟨q1, q2, q3, q4⟩ := hQn.2.1
    exact ⟨q1, q2.trans hK, q3.trans hK, q4.trans hK⟩
  have hA := ClassA.mono (hcl n).1 (le_max_left Csep 10) (by rw [hQs]; exact hD1)
  rw [← hCs] at hA
  set Y := κ' * (a * D ^ 2) with hY
  have hY0 : 0 ≤ Y := by positivity
  have p2 : (0 : ℝ) < 2 ^ e := by positivity
  have haD2 : 1 ≤ κ' * (a * D ^ 2) := by
    have h3 : a * D ^ 2 = D ^ (2 - P₀.γ) := by rw [haγ, ← Real.rpow_natCast D 2, ← Real.rpow_add hD0]; congr 1; push_cast; ring
    rw [h3]
    have : 0 < D ^ (2 - P₀.γ) := by positivity
    rwa [div_le_iff₀ this] at hd2
  -- the anchors' corrections
  have hAη : (1 + 24 * Ys Y e) / ((Q n).s / 2 ^ e) ^ 2 ≤ a * η := by
    rw [hQs, div_le_iff₀ (by positivity)]
    have h3 := Ys_le (Y := Y) e
    have h5 : (400 : ℝ) ^ e = 100 ^ e * (2 ^ e) ^ 2 := by rw [← pow_mul, mul_comm e 2, pow_mul, ← mul_pow]; norm_num
    have h6 : a * η * (D / 2 ^ e) ^ 2 = 50 * 100 ^ e * (κ' * (a * D ^ 2)) := by
      rw [hκ', hM4, h5]; field_simp
    rw [h6]
    have h7 : (0 : ℝ) < 100 ^ e := by positivity
    have h8 : (100 : ℝ) ^ e * (Y + 1) ≤ 100 ^ e * (2 * (κ' * (a * D ^ 2))) := by gcongr; linarith
    nlinarith
  have hterm' : ∀ bv : ℝ, 0 ≤ bv → bv ≤ 2 * (Q n).s ^ (-10 * S.P.σ) * TT S.P ⊤ (Q n).s → (Q n).s ^ (4 * S.P.σ) * ((1 + (Q n).s ^ (2 * S.P.σ)) * ((Q n).s ^ 2 + bv) + 2 * (Q n).s ^ (-10 * S.P.σ) * TT S.P ⊤ (Q n).s) + (max (2 * (P₀.B : ℝ)) (2 * (Q n).s ^ S.P.ζ)) * (Q n).s ^ S.P.σ * TT S.P ⊤ (Q n).s / (Q n).s + (Q n).s ^ 2 * (1 + Real.log (Q n).s) ≤ η₂ * T := by
    intro bv b1 b2
    rw [hTT, hQs, hsame.σ, hTe] at b2
    rw [hTT, hQs, hsame.σ, hsame.ζ, hTe]
    exact hterm bv b1 b2
  have hcap : 4 * (Q n).s ^ (-Cs) * (4 * (Q n).s ^ (2 + 3 * S.P.σ) + (e + 1) * (8 * ((S.P.B : ℝ) ^ 2 + 8) * (Q n).s ^ 2) + 1) ≤ Pal.len := by
    rw [hQs, hsame.σ, hsame.B]
    refine le_trans ?_ e7
    have z1 : D ^ (2 + 3 * P₀.σ) ≤ D ^ 3 := by rw [← Real.rpow_natCast D 3]; exact Real.rpow_le_rpow_of_exponent_le hD1 (by push_cast; linarith [he.s1])
    have z2 : D ^ 2 ≤ D ^ 3 := pow_le_pow_right₀ hD1 (by norm_num)
    have z3 : (1:ℝ) ≤ D ^ 3 := one_le_pow₀ hD1
    have z4 : D ^ (-Cs) * D ^ 3 ≤ D ^ (-(1:ℝ)) := by
      rw [← Real.rpow_natCast D 3, ← Real.rpow_add hD0]; exact Real.rpow_le_rpow_of_exponent_le hD1 (by push_cast; linarith)
    have z5 : 0 ≤ D ^ (-Cs) := by positivity
    have z6 : 0 ≤ K1 := by positivity
    calc 4 * D ^ (-Cs) * (4 * D ^ (2 + 3 * P₀.σ) + (e + 1) * (K1 * D ^ 2) + 1) ≤ 4 * D ^ (-Cs) * (4 * D ^ 3 + (e + 1) * (K1 * D ^ 3) + D ^ 3) := by gcongr
      _ = 4 * (4 + (e + 1) * K1 + 1) * (D ^ (-Cs) * D ^ 3) := by ring
      _ ≤ _ := by gcongr
  have key := cell17 (Pal := Pal) (P₀ := P₀) (c := c) (S := S) (O := O) (cH := cH) (C₁ := C₁) (Cρ := Cρ) (K' := K') (L₀ := L₀) (L := L) (Cs := Cs) (Q := Q n) (lam := lam n) (ext := ext n) (A₅ := A₅) (e := e) (l := l) (g := g) (b := b) (a := a) (Y := Y)
    (An := (1 + 24 * Ys Y e) / ((Q n).s / 2 ^ e) ^ 2) (η := η) (η' := η) (Z := η₂ * T) (K := K) (pE := pE)
    ⟨hok, hOkM _ _ (hRO n)⟩ hok.supp (by rw [hsame.B]; exact hfit) (by rw [hsame.B]; exact hnum) hL hK' (hraw S L hL ⟨hok, hOkM _ _ (hRO n)⟩ hok.supp)
    hA (hcl n).2 (hOr n) hQN hQn.2.2 (fun Q' lam' v' J e' b1 b2 b3 b4 b5 b6 b7 => h14 S D hok (R.prior n) (hRO n) Q' lam' v' J e' b1 b2 (by rw [hQs] at b3; exact b3) b4 b5 b6 b7) (by rw [hQs]; exact hD1) (by omega) (by rw [hQs]; exact hbig.1)
    (by rw [hQs]; exact w1) (by rw [hQs, hsame.ζ]; exact w4) hfld ha0.le hη0.le hY0 le_rfl hAη (hAη.trans s3) (fun k f => by rw [abs_mul, abs_of_pos ha0]; exact (mul_le_mul_of_nonneg_left (hB k f) ha0.le).trans s1)
    (fun κ hκ => (mul_le_mul_of_nonneg_left (add_le_add_right (hBb κ hκ) η) ha0.le).trans s2)
    (fun T' hT' hj => by
      obtain ⟨-, t1⟩ := mem_allTiles hT'
      obtain ⟨-, t2, t3⟩ := mem_tilesAt_D.1 t1
      have h3 := hfn T'.j (Finset.mem_range.2 (by omega)) T' t1
      have h4 := me_l hE14.1 (g := gx e g) (e := e) (fun T hT => by
        obtain ⟨-, u2, u3⟩ := mem_tilesAt_D.1 hT
        unfold gx; rw [if_pos (cubeAt_mem u2 u3)]; exact hfld.bdry T hT) (e - T'.j) T'.j (by omega) T'.f (T'.k1, T'.k2) t2 t3
      rw [h4]
      have h5 : T'.width (Q n) = D / 2 ^ T'.j := by unfold Tile.width; rw [hQs]
      have h6 : (4 : ℝ) ^ T'.j = (2 ^ T'.j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h7 : flux S.P (Q n) (lam n) T' - a * (4 ^ T'.j * l ⟨T'.f, T'.j, T'.k1, T'.k2⟩) * T'.width (Q n) ^ 2 = (flux S.P (Q n) (lam n) T' / (a * D ^ 2) - l T') * (a * D ^ 2) := by
        rw [h5, h6]; field_simp
      rw [h7, abs_mul, abs_of_pos (show 0 < a * D ^ 2 by positivity), hY]
      gcongr)
    hterm'
    (fun k hk => by obtain ⟨-, k1, k2, k3, -⟩ := hexpK k hk; omega) hpE0
    (fun κ hκ W r u b1 b2 b3 b4 => by
      refine hexp (kE κ) W r u .open_ b1 (by rw [b2, hQs]) trivial b3 fun f => ?_
      have k1 := b4 f
      have k2 := (hexpK κ hκ).2.2.2.2 f
      have k3 : |a * g κ f - a * f.dot (v (kE κ))| ≤ a * (ε' / 4) := by rw [← mul_sub, abs_mul, abs_of_pos ha0]; gcongr
      have k4 := abs_sub_le (u f) (a * g κ f) (a * f.dot (v (kE κ)))
      have k5 : a * η ≤ a * (ε' / 4) := by gcongr
      linarith [hAη])
    (by rw [hQs]; exact w2) (by rw [hQs]; rw [div_le_iff₀ hη0] at w3; linarith) (by rw [hQs]; exact hCsD.trans e6) hcap
  refine le_trans ?_ key
  rw [EReal.coe_le_coe_iff]
  have hsum := sum_Fc (L := L) (C3 := C3) (K' := K') (a := a) (η := η) (η' := η) (s := (Q n).s / 2 ^ e) (Er := (Q n).s ^ 2 + (Q n).s ^ (2 + 20 * S.P.σ)) (Z := η₂ * T) hL hC30 (by rw [hQs]; positivity) hKs (pE := pE) (b := b) (by rw [hQs]; positivity) (by positivity)
  rw [hTT]
  rw [hQs, hsame.σ, hsame.B, hsame.τ] at *
  have h8p : (0:ℝ) < 8 ^ e := by positivity
  have h8 : (8 : ℝ) ^ e = (2 ^ e) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hTs : a ^ 2 * (D / 2 ^ e) ^ 3 = T / 8 ^ e := by rw [hTa, h8]; field_simp
  rw [hTs] at hsum
  rw [← Finset.sum_div, ← Finset.sum_div] at hcost
  set SK := ∑ k ∈ K, pE k with hSK
  set SO := ∑ k ∈ cubes e \ K, b k ^ 2 with hSO
  have hSK0 : 0 ≤ SK := Finset.sum_nonneg fun k _ => hpE0 k
  have hSO0 : 0 ≤ SO := Finset.sum_nonneg fun k _ => sq_nonneg _
  have c1 : SK / 8 ^ e + Λ * (SO / 8 ^ e) ≤ C₂ := hcost
  have c2 : SK / 8 ^ e ≤ C₂ := by have : 0 ≤ Λ * (SO / 8 ^ e) := by positivity
                                  linarith
  have c3 : T / 8 ^ e * ((1 + η) * SK + Λ * SO + Λ * η ^ 2 * 8 ^ e) ≤ T * (C₂ + δ / 4) := by
    calc _ = T * ((SK / 8 ^ e + Λ * (SO / 8 ^ e)) + (η * (SK / 8 ^ e) + Λ * η ^ 2)) := by field_simp; ring
      _ ≤ T * (C₂ + (η * C₂ + Λ * η ^ 2)) := by gcongr
      _ ≤ _ := by gcongr
  have hl : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hl2 : (1 : ℝ) ≤ (1 + Real.log D) ^ 2 := one_le_pow₀ (by linarith)
  set Y2 := D ^ 2 * (1 + Real.log D) ^ 2 with hY2
  have y1 : D ^ 2 ≤ Y2 := le_mul_of_one_le_right (by positivity) hl2
  have d1 : D ^ 2 + D ^ (2 + 20 * P₀.σ) ≤ 2 * (η₂ * T) := by rw [hTe]; linarith
  have d2 : 288 * D ^ 2 + K1 * D ^ 2 * (lt + |Real.log (D ^ (-Cs))|) ≤ (288 + K1 * (lt + Cs)) * (η₂ * T) := by
    have b2 : |Real.log (D ^ (-Cs))| = Cs * Real.log D := by rw [Real.log_rpow hD0, abs_mul, abs_neg, abs_of_nonneg hl, abs_of_nonneg (by linarith)]
    have b3 : lt + Cs * Real.log D ≤ (lt + Cs) * (1 + Real.log D) ^ 2 := by
      have c1 : lt ≤ lt * (1 + Real.log D) ^ 2 := le_mul_of_one_le_right hlt0 hl2
      have c2 : Cs * Real.log D ≤ Cs * (1 + Real.log D) ^ 2 := by gcongr; nlinarith
      linarith
    rw [b2]
    calc _ ≤ 288 * Y2 + K1 * D ^ 2 * ((lt + Cs) * (1 + Real.log D) ^ 2) := by gcongr
      _ = (288 + K1 * (lt + Cs)) * Y2 := by rw [hY2]; ring
      _ ≤ _ := by rw [hTe]; gcongr
  have d3 : 8 ^ e * (L * (1 + C3) * (D ^ 2 + D ^ (2 + 20 * P₀.σ)) + K' * (η₂ * T)) + 8 ^ e * (288 * D ^ 2 + K1 * D ^ 2 * (lt + |Real.log (D ^ (-Cs))|)) ≤ δ / 4 * T := by
    calc _ ≤ 8 ^ e * (L * (1 + C3) * (2 * (η₂ * T)) + K' * (η₂ * T)) + 8 ^ e * ((288 + K1 * (lt + Cs)) * (η₂ * T)) := by gcongr
      _ = 8 ^ e * W1 * η₂ * T := by rw [hW1]; ring
      _ ≤ 8 ^ e * (W1 + 1) * η₂ * T := by gcongr; linarith
      _ = _ := by rw [hη₂]; field_simp
  have d4 : L * C3 * (A₅ * (2 : ℝ) ^ (-(P₀.σ * e)) * T) ≤ δ / 4 * T := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hj₂ e hej2) hT0.le
  have hCT : C * T = C₂ * T + δ * T := by rw [hδ]; ring
  have hδT : 0 ≤ δ * T := by positivity
  linarith

set_option linter.unusedVariables false in
/-- Backward-compatible form using the raw decomposition hypothesis. -/
theorem D_17_S {O : Params → Box → Record → Prop} {cH C₁ Cρ cper C₃ Cq : ℝ} (hcH : 0 < cH) (hOkM : ∀ S D, Ok S D → DR.MeasOk S.Φ) (hOkE : ∀ S D, Ok S D → Supp S.Φ) (hfit : Pal.Fits P₀.B) (hnum : 2 * (P₀.B ^ 2 + 16) ≤ Pal.N)
    (h14 : DR.D_14g A P₀ c Pal Ok) (h17 : DR.D_17''g A P₀ c Pal Ok) (h8 : D8atO (fun S => Supp S.Φ) O P₀ c Pal cH C₁ Cρ) (hcper : 0 < cper) (h16 : D_16_ig A P₀ c Ok cper C₃ Cq) (hF : Field17) : D_17O O A P₀ c Ok :=
  D_17_raw hcH hOkM hfit hnum h14 h17 (RawBound.of_D8atO hcH h8) hcper h16 hF

#print axioms D_17_raw
#print axioms D_17_S
end FH.QG.SH
