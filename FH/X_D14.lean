/-
FH.X_D14: Theorem D.14 from `Core_fill14` with cubes of level at least 1 (`1 ≤ q.1`; D.13.1: `n < M_g`, D.14: `n ≤ M_g/2`). The proofs are those of FH.DX-D14b, FH.DX-D14c:
the caller takes `η ≤ 1` in Lemma D.15, so an exceptional cube of level 0 (cost 1) does not occur, and a pure one cannot meet the boundary (`field15`).
No axioms, no `sorry`.
-/
import FH.DX_D14c
import FH.X_OpB
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.X
open FH
variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Pal : Palette}

/-- CORRECTED: every cube of the field has level `≥ 1`, i.e. `n ≤ M_g/2` (D.13.1, D.14). **Core_fill14**. "Assign to every face of the fine mesh the integral of `aU` times `s²`, replace the totals on `∂W` by the
actual ones, round (D.6) and solve parity. Erase the internal assignments inside each pure cube", with D.13.1, D.13.4, D.13.5 and
"Gluing". `C₇` is absolute; `J` and then `k₀ ≥ 2c_P(2^J+1)+4𝖡+4c_P` before `C_m, E_g`. For every phase outside a set of measure
`½c_P`, the box is filled by cubes `V q` of `2^{J-j}` mesh cells: pure ones on the common mesh with ports for Operation B, exceptional
ones in the class with inherited data. R3: the pure cubes are new boxes on the common mesh; they have the rounding convention of the cut box (`CutConv`). ORDER: the excluded set `Θb` is chosen before the vectors `w` and the field, because the
velocities come with the records and so with the phase (D.13.3); D.13.5 allows this if the time planes of ALL dyadic cubes of mesh
cells are avoided, not only those of the cubes of the field. No lower bound of a kernel is asserted. -/
def Core_fill14 (P₀ : Params) (c : DConst) (Pal : Palette) : Prop := ∃ C₇ ≥ 0, ∀ (gb Hb : ℝ) (jmax J : ℕ), jmax + 2 ≤ J → ∀ k,
  2 * c.cP * ((2 : ℝ) ^ J + 1) + 4 * P₀.B + 4 * c.cP ≤ k → ∃ Cm Eg : ℝ, 0 ≤ Cm ∧ 0 ≤ Eg ∧ ∀ ω > 0, ∃ s₀ : ℝ,
  ∀ (S : State), SOk P₀ (c.kk k) S → ∀ (Q : Box) (lam : Record) (v : Face → ℝ) (ext : Ext), Near (c.kk k) Q → s₀ ≤ Q.s →
  ext.ok Q lam → Regular Pal S.P Q lam v → let a := Q.s ^ (-(γp S.P))
  (∀ f, |meanNorm S.P a Q lam f| ≤ gb) → ∀ qP : ℕ, CPis c qP → ∀ m : ℕ, (b₀ * qP) ∣ m → |(m : ℝ) - Q.s / 2 ^ J| ≤ c.cP / 2 →
    ∃ Θb : Set ℝ, volume Θb ≤ ENNReal.ofReal (c.cP / 2) ∧ ∀ θ ∈ Set.Ico 0 c.cP \ Θb,
      ∀ (n : ℕ) (w : Fin n → V3_D) (U : V3_D → V3_D) (pure exc : Finset (ℕ × ℕ × ℕ × ℕ)) (κ : ℕ × ℕ × ℕ × ℕ → Fin n),
      (∀ i, Real.sqrt (V3_D.sq (w i)) ≤ Hb) → FieldOk (meanNorm S.P a Q lam) w Hb jmax U pure exc κ → (∀ q ∈ pure ∪ exc, 1 ≤ q.1) →
      ∃ (N : ℕ) (Sl : Set (Fin N → ℝ)) (V : ℕ × ℕ × ℕ × ℕ → Box) (rV : ℕ × ℕ × ℕ × ℕ → (Fin N → ℝ) → Record), Sl.Nonempty ∧
        ∑ q ∈ pure ∪ exc, (V q).vol = Q.vol ∧ (∀ q ∈ pure ∪ exc, (V q).s = 2 ^ (J - q.1) * m) ∧
        (∀ q ∈ pure, CutConv (V q) ∧ (V q).OnLattice ∧ (V q).L1 = 2 ^ (J - q.1) * m ∧ (V q).L2 = 2 ^ (J - q.1) * m ∧
          (V q).len = 2 ^ (J - q.1) * m ∧ ((b₀ * qP : ℕ) : ℤ) ∣ (V q).x1 - Q.ph.o.1 ∧ ((b₀ * qP : ℕ) : ℤ) ∣ (V q).x2 - Q.ph.o.2 ∧
          (∃ i : ℤ, (V q).t0 = θ + i * c.cP) ∧ ∀ t ∈ Sl, PortsB Pal S.P a ω (J - q.1) (w (κ q)) (V q) (rV q t)) ∧
        (∀ q ∈ exc, Near (c.kk k) (V q) ∧ ∀ t ∈ Sl, InhPorts S.P Cm (C₇ * Hb * a) (V q) (rV q t)) ∧
        ∀ x : ℕ × ℕ × ℕ × ℕ → ℝ, (∀ t ∈ Sl, ∀ q ∈ pure ∪ exc, ∀ e, Ext.ok (V q) (rV q t) e →
            lower (x q) (Zfree S 0 e (V q) (rV q t))) →
          lower (∑ q ∈ pure ∪ exc, x q - Eg * (Q.s ^ 2 * (1 + Real.log Q.s) ^ 2)) (Zfree S 0 ext Q lam)

set_option maxHeartbeats 2000000 in
/-- **One localised box** (lines 3373-3388). `C₈` bounds the anchors in units of `a = s^{-γ'}`. -/
theorem box14 (hσ : 0 < P₀.σ) (hσ1 : 40 * P₀.σ ≤ 1) (hcP : ∃ qP, CPis c qP) (hgap : c.cgap ≤ 1 / 4)
    (hA : OpA_19 P₀ c Pal) (hB : OpB A G14 P₀ c Pal) (hrec : D_10_13 A G14 P₀ c) (h15 : D_15 (20 * P₀.σ))
    (hfill : Core_fill14 P₀ c Pal) (C₈ : ℝ) (hC₈ : 0 ≤ C₈) :
    ∃ k, KOk P₀ c k ∧ ∃ K₁ s₁ : ℝ, 0 ≤ K₁ ∧ 1 ≤ s₁ ∧ ∀ (S : State) (D : ℝ), SOk P₀ (c.kk k) S → SPrior_D A (c.kk k) S D →
    Tori G14 (c.kk k) S D → ∀ L ≥ 1, P5At (c.kk k) Pal L S D → ∀ (Q : Box) (lam : Record) (v : Face → ℝ) (ext : Ext),
    Near (c.kk k) Q → s₁ ≤ Q.s → Q.s ≤ D → ext.ok Q lam → Regular Pal S.P Q lam v →
    (∀ f, |v f| ≤ C₈ * Q.s ^ (-(γp P₀))) →
    lower (S.P.p * Q.vol - (L / 8 + K₁) * Q.s ^ (2 + 20 * P₀.σ)) (Zfree S 0 ext Q lam) := by
  classical
  obtain ⟨qP, hqP⟩ := hcP
  have hb0 : 0 < b₀ := by norm_num [b₀]
  have hper : 0 < b₀ * qP := Nat.mul_pos hb0 hqP.1
  have hcPv : c.cP = ((b₀ * qP : ℕ) : ℝ) := by rw [hqP.2]; push_cast; ring
  have hcP0 : 0 < c.cP := by rw [hcPv]; exact_mod_cast hper
  obtain ⟨CA, hCA, cA, hcA, hA⟩ := hA
  obtain ⟨cp, hcp, C', hrec⟩ := hrec
  obtain ⟨Ctet, C15, h15⟩ := field15 h15
  obtain ⟨C₇, hC₇, hfill⟩ := hfill
  -- `ḡ, H_v, M₀, C_H`
  set gb := C₈ + 4 with hgb
  set Hv := max (Ctet * gb) 0 + 1 with hHv
  obtain ⟨M₀, hM₀, nn, u, hhull, CH, hCH, hrec⟩ := hrec Hv (by positivity)
  set Mv := |C'| * M₀ with hMv
  set Hb := max (C15 * (gb + Mv)) Mv with hHb
  have hMv0 : 0 ≤ Mv := by positivity
  have hHb0 : 0 ≤ Hb := hMv0.trans (le_max_right _ _)
  obtain ⟨CB, hCB, hB⟩ := hB CH Mv
  -- `η`, then `j_max, N`
  set KA := CA * (8 * ((C₇ * Hb) ^ 2 + 1)) with hKA
  have hKA0 : 0 ≤ KA := by positivity
  set ηη := min 1 (1 / (32 * (KA + 1))) with hηη
  have hη0 : 0 < ηη := by positivity
  have hη1 : KA * ηη ≤ 1 / 32 := by
    have h1 : ηη ≤ 1 / (32 * (KA + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨jmax, N, h15⟩ := h15 gb Hv (by positivity) (by have := le_max_left (Ctet * gb) 0; linarith) (by positivity) ηη hη0
    (min_le_left _ _)
  -- the mesh `M_g = 2^J`
  obtain ⟨J, hJ1, hJ2⟩ : ∃ J : ℕ, jmax + 2 ≤ J ∧ (N : ℝ) * (CB * (4 * (1 / 2) ^ (20 * P₀.σ * J))) ≤ 1 / 32 := by
    have h1 : Tendsto (fun J : ℕ => (N : ℝ) * (CB * (4 * ((1 / 2 : ℝ) ^ (20 * P₀.σ)) ^ J))) atTop (𝓝 (N * (CB * (4 * 0)))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity))).const_mul 4 |>.const_mul CB).const_mul _
    rw [mul_zero, mul_zero, mul_zero] at h1
    obtain ⟨J, h2, h3⟩ := ((h1.eventually_le_const (show (0 : ℝ) < 1 / 32 by norm_num)).and (eventually_ge_atTop (jmax + 2))).exists
    refine ⟨J, h3, ?_⟩
    rwa [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  -- `k₀`
  set k := 2 * c.cP * ((2 : ℝ) ^ J + 1) + 4 * P₀.B + 4 * c.cP with hk
  have hKOk : KOk P₀ c k := by unfold KOk; rw [hk]; have : 0 ≤ 2 * c.cP * ((2 : ℝ) ^ J + 1) := by positivity
                               linarith
  obtain ⟨Cm, Eg, hCm, hEg, hfill⟩ := hfill gb Hb jmax J hJ1 k le_rfl
  obtain ⟨C'', O, w₀, hC'', hO, hA⟩ := hA k hKOk Cm hCm
  -- thresholds of the records and of Operation B
  set κ : ℝ := 1 / 2 ^ (J + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  obtain ⟨dB, ε₁, hε₁, ω, hω, hB⟩ := hB k hKOk κ hκ0 1 one_pos J
  obtain ⟨dR, hrec⟩ := hrec k hKOk κ hκ0 ε₁ hε₁
  obtain ⟨sf, hfill⟩ := hfill ω hω
  -- the size of `s`
  have hγ0 : 0 < γp P₀ := by unfold γp; linarith
  have hγ1 : γp P₀ ≤ 1 := by unfold γp; linarith
  have hρ : 0 < 20 * P₀.σ := by linarith
  have ev : ∀ᶠ s : ℝ in atTop, 1 ≤ s ∧ sf ≤ s ∧ (2 : ℝ) ^ (J + 1) * (|dB| + |dR| + |w₀| + P₀.B + 4 * c.cP + 1) ≤ s ∧
      C₇ * Hb * s ^ (-(γp P₀)) ≤ cA ∧ 32 * (N * (CA * C'')) * s ^ 2 ≤ s ^ (2 + 20 * P₀.σ) ∧
      (N * O) * (s ^ 2 * (1 + Real.log s) ^ 2) ≤ s ^ (2 + 20 * P₀.σ) ∧ Eg * (s ^ 2 * (1 + Real.log s) ^ 2) ≤ s ^ (2 + 20 * P₀.σ) := by
    have h1 := (tendsto_rpow_neg_atTop hγ0).const_mul (C₇ * Hb)
    rw [mul_zero] at h1
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop sf, eventually_ge_atTop _, h1.eventually_le_const hcA,
      ev_small hρ (32 * (N * (CA * C''))), ev_small hρ (N * O), ev_small hρ Eg] with s a1 a2 a3 a4 a5 a6 a7
    exact ⟨a1, a2, a3, a4, a5.2, a6.1, a7.1⟩
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 ev
  refine ⟨k, hKOk, N * (CB + 2) + 2, max s₁ 1, by positivity, le_max_right _ _, ?_⟩
  intro S D hS hprior htori L hL hP5 Q lam v ext hQ hsQ hQD hfit hreg hv
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hs₁ Q.s ((le_max_left _ _).trans hsQ)
  have eσ : S.P.σ = P₀.σ := hS.same.σ
  have eB : S.P.B = P₀.B := hS.same.B
  have eγ : γp S.P = γp P₀ := by unfold γp; rw [eσ]
  set s := Q.s with hs
  have hs0 : 0 < s := by linarith
  set a := s ^ (-(γp P₀)) with ha
  have ha0 : 0 < a := by positivity
  have haT : a ^ 2 * s ^ 3 = s ^ (2 + 20 * S.P.σ) := by
    rw [ha, eσ, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le, ← Real.rpow_add hs0]
    congr 1; unfold γp; push_cast; ring
  have has : 1 ≤ a * s ^ 2 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_add hs0]
    exact Real.one_le_rpow b1 (by push_cast; linarith)
  obtain ⟨hg0, hgb'⟩ := meanNorm_ok hreg ha0 b1 has hv
  -- the mesh side
  obtain ⟨m, hm1, hm2⟩ := near_mult hper (show 0 ≤ s / 2 ^ J by positivity)
  rw [← hcPv] at hm2
  obtain ⟨hm3, hm4⟩ := abs_le.1 hm2
  have hX : |dB| + |dR| + |w₀| + P₀.B + 4 * c.cP + 1 ≤ s / 2 ^ (J + 1) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hdd : s / 2 ^ J = 2 * (s / 2 ^ (J + 1)) := by rw [pow_succ]; field_simp
  have hB0 : (0 : ℝ) ≤ P₀.B := by positivity
  have q1 := abs_nonneg dB
  have q2 := abs_nonneg dR
  have q3 := abs_nonneg w₀
  have hmlow : s / 2 ^ (J + 1) ≤ m := by linarith
  have hmhi : (m : ℝ) ≤ 2 * (s / 2 ^ J) := by linarith
  have hmB : (m : ℝ) ≤ s / 2 ^ J + c.cP / 2 := by linarith
  have hm0' : (0 : ℝ) < m := by linarith
  have hm0 : 0 < m := by exact_mod_cast hm0'
  have hmdB : dB ≤ m := by linarith [le_abs_self dB]
  have hmdR : dR ≤ m := by linarith [le_abs_self dR]
  have hJ4 : (4 : ℝ) ≤ 2 ^ J := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsJ : s / 2 ^ J ≤ s / 4 := by gcongr
  have hset : Set10 A G14 P₀ (c.kk k) S D κ m a := by
    refine ⟨hS, hprior, htori, (dvd_mul_right _ _).trans hm1, hm0, ?_, ?_⟩
    · show (m : ℝ) ≤ (1 - c.cgap) * D
      have h1 : 3 / 4 * D ≤ (1 - c.cgap) * D := by
        have : 0 ≤ D := by linarith
        nlinarith
      linarith
    · rw [eγ]
      have hms : (m : ℝ) ≤ s := by linarith
      constructor
      · have h1 : (m : ℝ) ^ (-(γp P₀)) ≤ (κ * s) ^ (-(γp P₀)) := by
          refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
          rw [hκ]; linarith [show 1 / 2 ^ (J + 1) * s = s / 2 ^ (J + 1) by ring]
        rw [Real.mul_rpow hκ0.le hs0.le] at h1
        have h2 : κ * κ ^ (-(γp P₀)) ≤ 1 := by
          nth_rewrite 1 [← Real.rpow_one κ]
          rw [← Real.rpow_add hκ0]
          exact Real.rpow_le_one hκ0.le hκ1 (by linarith)
        calc κ * (m : ℝ) ^ (-(γp P₀)) ≤ κ * (κ ^ (-(γp P₀)) * a) := by gcongr
          _ = (κ * κ ^ (-(γp P₀))) * a := by ring
          _ ≤ 1 * a := by gcongr
          _ = a := one_mul a
      · have h1 : a ≤ (m : ℝ) ^ (-(γp P₀)) := Real.rpow_le_rpow_of_nonpos hm0' hms (by linarith)
        have h2 : 1 ≤ κ⁻¹ := (one_le_inv₀ hκ0).2 hκ1
        have : 0 ≤ (m : ℝ) ^ (-(γp P₀)) := by positivity
        nlinarith
  -- records at a common phase, outside the excluded phases
  obtain ⟨Θ, hΘ1, hΘ2, hΘ3, hrec⟩ := hrec S D m a hset hmdR qP hqP hm1 Q.ph.o
  obtain ⟨Θb, hΘb, hfill⟩ := hfill S hS Q lam v ext hQ b2 hfit hreg (by rw [eγ]; exact hgb') qP hqP m hm1 hm2
  obtain ⟨θ, hθ, hθb⟩ : ∃ θ ∈ Θ, θ ∉ Θb := by
    by_contra hcon
    push_neg at hcon
    have h1 := (hΘ3.trans (measure_mono hcon)).trans hΘb
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    linarith
  obtain ⟨vv, r, hr⟩ := hrec θ hθ
  have hvv : ∀ i, Real.sqrt (V3_D.sq (vv i)) ≤ Mv := fun i => (hr i).1.2.trans (by rw [hMv]; gcongr; exact le_abs_self _)
  -- the field, after the velocities
  obtain ⟨U, pure, exc, κf, hF, hcard, hηs, hq1⟩ := h15 nn vv (hhull vv fun i => (hr i).1) (meanNorm S.P a Q lam) hgb' hg0 Mv hvv Hb
    (le_max_left _ _)
  obtain ⟨n1, Sl, V, rV, hSl, hvol, hVs, hpure, hexc, hglue⟩ := hfill θ ⟨hΘ2 hθ, hθb⟩ nn vv U pure exc κf
    (fun i => (hvv i).trans (le_max_right _ _)) (by rw [eγ]; exact hF) hq1
  have hqJ : ∀ q ∈ pure ∪ exc, 1 ≤ q.1 ∧ q.1 ≤ J ∧ q.1 + 2 ≤ J := fun q h => ⟨hq1 q h, by have := (hF.idx q h).1; omega, by
    have := (hF.idx q h).1; omega⟩
  have h2m : 2 ^ J * (m : ℝ) ≤ 2 * s := by
    rw [← le_div_iff₀' (by positivity)]; calc (m : ℝ) ≤ 2 * (s / 2 ^ J) := hmhi
      _ = _ := by ring
  have hVle : ∀ q ∈ pure ∪ exc, (V q).s ≤ s ∧ (m : ℝ) ≤ (V q).s := by
    intro q h
    obtain ⟨h1, h2, -⟩ := hqJ q h
    rw [hVs q h]
    constructor
    · have e1 : (2 : ℝ) ^ J = 2 ^ (J - q.1) * 2 ^ q.1 := by rw [← pow_add]; congr 1; omega
      have e2 : (2 : ℝ) ≤ 2 ^ q.1 := by simpa using pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) h1
      have : (0 : ℝ) ≤ 2 ^ (J - q.1) * m := by positivity
      nlinarith
    · exact le_mul_of_one_le_left hm0'.le (one_le_pow₀ (by norm_num))
  have hrat : ∀ q ∈ pure ∪ exc, DR.RatioBelowv (c.kk k) Pal S L (V q).s := fun q h Q' lam' v' J' e h1 h2 h3 h4 h5 h6 h7 =>
    hP5 Q' lam' v' J' e h1 h2 (by linarith [(hVle q h).1]) h4 h5 h6 h7
  have key := hglue (fun q => S.P.p * (V q).vol - if q ∈ exc then errA S.P CA C'' O L (C₇ * Hb * a) (2 ^ (J - q.1) * m)
        else errB S.P CB L a 1 (2 ^ (J - q.1)) m) fun t ht q hq e he => by
    beta_reduce
    by_cases hqe : q ∈ exc
    · rw [if_pos hqe, ← hVs q hq]
      have hmV := (hVle q hq).2
      exact hA S hS.toMOk (V q) (rV q t) (C₇ * Hb * a) L e (hexc q hqe).1 (by rw [eB]; linarith) (by linarith [le_abs_self w₀]) he
        ((by have := (hexc q hqe).2 t ht; rwa [eγ] at this)) (by positivity) b4 hL (hrat q hq)
    · rw [if_neg hqe]
      have hqp : q ∈ pure := (Finset.mem_union.1 hq).resolve_right hqe
      obtain ⟨g0, g1, g2, g3, g4, g5, g6, ⟨i, g7⟩, g8⟩ := hpure q hqp
      obtain ⟨-, r1, r2, ⟨j, r3⟩, r4⟩ := hr (κf q)
      refine hB (J - q.1) (by have := hqJ q hq; omega) (by omega) S D m a hset hmdB qP hqP hm1 (vv (κf q)) (r (κf q)) r4
        (fun f => (abs_dot_le f _).trans (hvv _)) (V q) (rV q t) L e g0 he g1 g2 g3 g4 (hVs q hq) ?_ ?_ ⟨i - j, ?_⟩ ?_ hL (hrat q hq)
      · have := dvd_sub g5 r1; simpa using this
      · have := dvd_sub g6 r2; simpa using this
      · rw [g7]
        show θ + i * c.cP = (r (κf q)).y.2 + ((i - j : ℤ) : ℝ) * c.cP
        rw [r3]; push_cast; ring
      · have := g8 t ht; rwa [eγ] at this
  refine le_trans ?_ key
  rw [EReal.coe_le_coe_iff, ← eσ]
  exact sum_fill (by rw [eσ]; exact hσ) (by rw [eσ]; linarith) hCA.le hCB.le hC'' hO (by linarith) b1 hm0 hmhi h2m haT pure exc hF.disj
    hcard (fun q h => ⟨(hqJ q h).1, (hqJ q h).2.1⟩) (by rw [eσ]; exact hηs.le) (fun q => (V q).vol) hvol S.P.p hη1 (by rw [eσ]; exact hJ2)
    (by rw [eσ]; exact b5) (by rw [eσ]; exact b6) (by rw [eσ]; exact b7)

set_option maxHeartbeats 1000000 in
/-- **The contraction** (lines 3368-3388). -/
theorem contract14 (hσ : 0 < P₀.σ) (hσ1 : 40 * P₀.σ ≤ 1) (hcP : ∃ qP, CPis c qP) (hgap : c.cgap ≤ 1 / 4)
    (h7 : D7c P₀ c Pal) (hloc : Core_loc P₀ c Pal)
    (hA : OpA_19 P₀ c Pal) (hB : OpB A G14 P₀ c Pal) (hrec : D_10_13 A G14 P₀ c) (h15 : D_15 (20 * P₀.σ))
    (hfill : Core_fill14 P₀ c Pal) :
    ∃ k, KOk P₀ c k ∧ ∃ L₀ ≥ 1, ∃ CB ≥ 0, ∀ (S : State) (D : ℝ), SOk P₀ (c.kk k) S → SPrior_D A (c.kk k) S D →
      Tori G14 (c.kk k) S D → (∀ L ≥ L₀, P5At (c.kk k) Pal L S D → P5At (c.kk k) Pal (L / 2) S D) ∧
      P5At (c.kk k) Pal (CB * max D 1) S D := by
  obtain ⟨C₆, hC₆, hloc⟩ := hloc
  obtain ⟨k, hk, K₁, s₁, hK₁, hs₁, hbox⟩ := box14 hσ hσ1 hcP hgap hA hB hrec h15 hfill (1 + C₆) (by linarith)
  obtain ⟨CB', h7⟩ := h7 k hk
  obtain ⟨CL, hCL, hloc⟩ := hloc k hk
  set CB := |CB'| + 2 * |c.Mp| with hCB
  have hCB0 : 0 ≤ CB := by positivity
  set w₁ := max s₁ P₀.B with hw₁
  have hw1 : 1 ≤ w₁ := hs₁.trans (le_max_left _ _)
  refine ⟨k, hk, max 1 (max (8 * (K₁ + CL)) (4 * w₁ * CB)), le_max_left _ _, CB, hCB0, fun S D hS hprior htori => ?_⟩
  have eσ : S.P.σ = P₀.σ := hS.same.σ
  have eB : S.P.B = P₀.B := hS.same.B
  have hBpos : 0 < S.P.B := by
    obtain ⟨i, hi⟩ := hS.d1.Bdy; rw [hi]; exact Nat.mul_pos (by norm_num [b₀]) (by positivity)
  have hB1 : (1 : ℝ) ≤ S.P.B := by exact_mod_cast hBpos
  -- the coarse bound, as a bound of the deficit
  have coarse : ∀ (Q : Box) (lam : Record) (v : Face → ℝ) (J : ℝ) (ext : Ext), Near (c.kk k) Q → ext.ok Q lam →
      Regular Pal S.P Q lam v → (∀ f, |v f| ≤ J) → (S.P.B : ℝ) ≤ Q.s → J ≤ c.hstar → ∀ X, CB * Q.s ^ 3 ≤ X →
      lower (S.P.p * Q.vol - X) (Zfree S 0 ext Q lam) := by
    intro Q lam v J ext a1 a2 a3 a4 a5 a6 X hX
    refine le_trans ?_ (h7 S hS Q lam v J ext a1 a2 a3 a4 a5 a6)
    rw [EReal.coe_le_coe_iff]
    obtain ⟨v1, v2⟩ := near_vol hS.d1 a1 a5
    have hs3 : 0 ≤ Q.s ^ 3 := by have : 0 ≤ Q.s := by linarith
                                 positivity
    have hp : S.P.p ≤ |c.Mp| := (le_abs_self _).trans (hS.pr.trans (le_abs_self _))
    have h1 : S.P.p * Q.vol ≤ |c.Mp| * (2 * Q.s ^ 3) := by
      calc _ ≤ |c.Mp| * Q.vol := by gcongr
        _ ≤ _ := by gcongr
    have h2 : CB' * Q.s ^ 3 ≤ |CB'| * Q.s ^ 3 := by gcongr; exact le_abs_self _
    have h3 : CB * Q.s ^ 3 = |CB'| * Q.s ^ 3 + |c.Mp| * (2 * Q.s ^ 3) := by rw [hCB]; ring
    linarith
  have hW : ∀ s J : ℝ, Wc S.P s J = J ^ 2 * s ^ 3 + s ^ (2 + 20 * P₀.σ) := fun s J => by unfold Wc; rw [eσ]
  have hγ0 : 0 < γp P₀ := by unfold γp; linarith
  have hγ1 : γp P₀ ≤ 1 / 2 := by unfold γp; linarith
  refine ⟨fun L hL hP5 => ?_, ?_⟩
  swap
  · -- start of the iteration
    intro Q lam v J ext h1 h2 h3 h4 h5 h6 h7'
    refine coarse Q lam v J ext h1 h4 h5 h6 h2 h7' _ ?_
    have hs1 : 1 ≤ Q.s := hB1.trans h2
    have hs0 : 0 < Q.s := by linarith
    have e1 : Q.s ^ 3 ≤ max D 1 * Q.s ^ (2 + 20 * P₀.σ) := by
      have e2 : Q.s ^ 2 ≤ Q.s ^ (2 + 20 * P₀.σ) := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hs1 (by push_cast; linarith)
      calc Q.s ^ 3 = Q.s * Q.s ^ 2 := by ring
        _ ≤ _ := by gcongr; exact h3.trans (le_max_left _ _)
    rw [hW]
    have : 0 ≤ CB * max D 1 * (J ^ 2 * Q.s ^ 3) := by
      have : 0 ≤ max D 1 := le_trans zero_le_one (le_max_right _ _)
      positivity
    calc _ ≤ CB * (max D 1 * Q.s ^ (2 + 20 * P₀.σ)) := by gcongr
      _ ≤ _ := by linarith
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL2 : 8 * (K₁ + CL) ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL3 : 4 * w₁ * CB ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  intro Q lam v J ext h1 h2 h3 h4 h5 h6 h7'
  have hs1 : 1 ≤ Q.s := hB1.trans h2
  set s := Q.s with hs
  have hs0 : 0 < s := by linarith
  have hJ0 : 0 ≤ J := (abs_nonneg _).trans (h6 .tlo)
  have hT0 : 0 ≤ s ^ (2 + 20 * P₀.σ) := by positivity
  have hJs : 0 ≤ J ^ 2 * s ^ 3 := by positivity
  rw [hW]
  by_cases hJ : J ≤ s ^ (-(γp P₀))
  · by_cases hss : s₁ ≤ s
    · -- already localised
      refine le_trans ?_ (hbox S D hS hprior htori L hL1 hP5 Q lam v ext h1 hss h3 h4 h5 fun f => (h6 f).trans ?_)
      · rw [EReal.coe_le_coe_iff]
        have : (L / 8 + K₁) * s ^ (2 + 20 * P₀.σ) ≤ L / 2 * s ^ (2 + 20 * P₀.σ) := by gcongr; linarith
        have : 0 ≤ L / 2 * (J ^ 2 * s ^ 3) := by positivity
        linarith
      · have : 0 ≤ s ^ (-(γp P₀)) := by positivity
        nlinarith
    · refine coarse Q lam v J ext h1 h4 h5 h6 h2 h7' _ ?_
      have e2 : s ^ 2 ≤ s ^ (2 + 20 * P₀.σ) := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hs1 (by push_cast; linarith)
      have hsw : s ≤ w₁ := (not_le.1 hss).le.trans (le_max_left _ _)
      have : 0 ≤ L / 2 * (J ^ 2 * s ^ 3) := by positivity
      calc CB * s ^ 3 = CB * (s * s ^ 2) := by ring
        _ ≤ CB * (w₁ * s ^ (2 + 20 * P₀.σ)) := by gcongr
        _ = (w₁ * CB) * s ^ (2 + 20 * P₀.σ) := by ring
        _ ≤ (L / 2) * s ^ (2 + 20 * P₀.σ) := by
            gcongr
            have : 0 ≤ w₁ * CB := by positivity
            linarith
        _ ≤ _ := by linarith
  · -- localisation
    push_neg at hJ
    have hJp : 0 < J := lt_of_le_of_lt (by positivity) hJ
    have hex : ∃ j : ℕ, J ≤ (s / 2 ^ j) ^ (-(γp P₀)) := by
      have h8 : Tendsto (fun j : ℕ => ((2 : ℝ) ^ (γp P₀)) ^ j) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num) hγ0)
      obtain ⟨j, hj⟩ := (h8.eventually_ge_atTop (J / s ^ (-(γp P₀)))).exists
      refine ⟨j, ?_⟩
      rw [div_le_iff₀ (by positivity)] at hj
      refine hj.trans (le_of_eq ?_)
      rw [Real.div_rpow hs0.le (by positivity), Real.rpow_neg (by positivity : (0:ℝ) ≤ 2 ^ j), div_inv_eq_mul, ← Real.rpow_natCast,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (γp P₀)]; ring
    set j := Nat.find hex with hj
    have hj1 : J ≤ (s / 2 ^ j) ^ (-(γp P₀)) := Nat.find_spec hex
    have hj0 : j ≠ 0 := by
      intro h0; rw [h0, pow_zero, div_one] at hj1; linarith
    have hj2 : (s / 2 ^ (j - 1)) ^ (-(γp P₀)) < J := not_le.1 (Nat.find_min hex (show j - 1 < Nat.find hex by omega))
    set w := s / 2 ^ j with hw
    have hw0 : 0 < w := by positivity
    have e2w : s / 2 ^ (j - 1) = 2 * w := by
      rw [hw]; obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      rw [hi]; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ]; field_simp
    rw [e2w] at hj2
    -- `w^{-2γ'} ≤ 2J²`
    have hwJ : w ^ (-(2 * γp P₀)) ≤ 2 * J ^ 2 := by
      have a1 : ((2 * w) ^ (-(γp P₀))) ^ 2 ≤ J ^ 2 := by gcongr
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) hw0.le] at a1
      have a2 : (2 : ℝ) ^ (-(1 : ℝ)) ≤ 2 ^ (-(γp P₀) * ((2 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      have a3 : -(γp P₀) * ((2 : ℕ) : ℝ) = -(2 * γp P₀) := by push_cast; ring
      rw [a3] at a1 a2
      rw [Real.rpow_neg_one] at a2
      have : 0 ≤ w ^ (-(2 * γp P₀)) := by positivity
      nlinarith
    by_cases hww : w₁ ≤ w
    · have hw1' : 1 ≤ w := hw1.trans hww
      have hws : w ≤ s := div_le_self hs0.le (one_le_pow₀ (by norm_num))
      obtain ⟨N, m, Sl, W, rW, u, hSl, hN, hvol, hWi, hglue⟩ := hloc S hS Q lam v J ext h1 h4 h5 h6 h7' j
        (by rw [eB]; exact (le_max_right _ _).trans hww)
      have key := hglue (fun i => S.P.p * (W i).vol - (L / 8 + K₁) * w ^ (2 + 20 * P₀.σ)) fun t ht i e he => by
        obtain ⟨g1, g2, g3, g4⟩ := hWi i
        have := hbox S D hS hprior htori L hL1 hP5 (W i) (rW i t) (u i) e g1 (by rw [g2]; exact (le_max_left _ _).trans hww)
          (by rw [g2]; linarith) he (g4 t ht) fun f => (g3 f).trans ?_
        · rwa [g2] at this
        · rw [g2]
          have : C₆ / w ^ 2 ≤ C₆ * w ^ (-(γp P₀)) := by
            rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg hw0.le]
            gcongr
            · exact hw1'
            · push_cast; linarith
          calc _ ≤ w ^ (-(γp P₀)) + C₆ * w ^ (-(γp P₀)) := add_le_add hj1 this
            _ = _ := by ring
      refine le_trans ?_ key
      rw [EReal.coe_le_coe_iff, Finset.sum_sub_distrib, ← Finset.mul_sum, hvol, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hN' : (N : ℝ) ≤ 8 ^ j := by exact_mod_cast hN
      have e8 : (8 : ℝ) ^ j * w ^ 3 = s ^ 3 := by
        rw [hw, div_pow, ← pow_mul, mul_comm j 3, pow_mul]; norm_num
        field_simp
      have ew : w ^ (2 + 20 * P₀.σ) = w ^ 3 * w ^ (-(2 * γp P₀)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hw0]; congr 1; unfold γp; push_cast; ring
      have f1 : (N : ℝ) * ((L / 8 + K₁) * w ^ (2 + 20 * P₀.σ)) ≤ (L / 8 + K₁) * (2 * (J ^ 2 * s ^ 3)) := by
        have : 0 ≤ L / 8 + K₁ := by linarith
        calc _ ≤ 8 ^ j * ((L / 8 + K₁) * w ^ (2 + 20 * P₀.σ)) := by gcongr
          _ = (L / 8 + K₁) * ((8 ^ j * w ^ 3) * w ^ (-(2 * γp P₀))) := by rw [ew]; ring
          _ ≤ (L / 8 + K₁) * (s ^ 3 * (2 * J ^ 2)) := by rw [e8]; gcongr
          _ = _ := by ring
      have f2 : CL * (s ^ 2 * 2 ^ j) ≤ CL * (2 * (J ^ 2 * s ^ 3)) := by
        have a1 : s ^ 2 * 2 ^ j = s ^ 3 * w⁻¹ := by rw [hw]; field_simp
        have a2 : w⁻¹ ≤ w ^ (-(2 * γp P₀)) := by
          rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hw1' (by linarith)
        rw [a1]
        calc _ ≤ CL * (s ^ 3 * (2 * J ^ 2)) := by gcongr; exact a2.trans hwJ
          _ = _ := by ring
      have f3 : (L / 8 + K₁) * (2 * (J ^ 2 * s ^ 3)) + CL * (2 * (J ^ 2 * s ^ 3)) ≤ L / 2 * (J ^ 2 * s ^ 3) := by
        have : (L / 8 + K₁) * 2 + CL * 2 ≤ L / 2 := by linarith
        nlinarith
      have f4 : 0 ≤ L / 2 * s ^ (2 + 20 * P₀.σ) := by positivity
      linarith
    · -- `w` bounded: `J` is bounded below
      push_neg at hww
      refine coarse Q lam v J ext h1 h4 h5 h6 h2 h7' _ ?_
      have a1 : 1 ≤ w₁ * w ^ (-(2 * γp P₀)) := by
        have b1 : w₁ ^ (-(2 * γp P₀)) ≤ w ^ (-(2 * γp P₀)) := Real.rpow_le_rpow_of_nonpos hw0 hww.le (by linarith)
        have b2 : w₁ ^ (-(1 : ℝ)) ≤ w₁ ^ (-(2 * γp P₀)) := Real.rpow_le_rpow_of_exponent_le hw1 (by linarith)
        rw [Real.rpow_neg_one] at b2
        calc 1 = w₁ * w₁⁻¹ := by field_simp
          _ ≤ _ := by gcongr; exact b2.trans b1
      have a2 : 1 ≤ 2 * w₁ * J ^ 2 := by
        calc 1 ≤ w₁ * w ^ (-(2 * γp P₀)) := a1
          _ ≤ w₁ * (2 * J ^ 2) := by gcongr
          _ = _ := by ring
      have hs3 : 0 ≤ s ^ 3 := by positivity
      calc CB * s ^ 3 = CB * (1 * s ^ 3) := by ring
        _ ≤ CB * (2 * w₁ * J ^ 2 * s ^ 3) := by gcongr
        _ = (4 * w₁ * CB) / 2 * (J ^ 2 * s ^ 3) := by ring
        _ ≤ L / 2 * (J ^ 2 * s ^ 3) := by gcongr
        _ ≤ _ := by have : 0 ≤ L / 2 * s ^ (2 + 20 * P₀.σ) := by positivity
                    linarith

/-- **Theorem D.14** from D.7(2), Operations A and B, D.10.2 with D.11/D.13.3, D.15 and the cores `Core_loc`, `Core_fill14`.
`hcP`: the period `c_P` is a multiple of `b₀`. -/
theorem D_14_of_citations (hcP : ∃ qP, CPis c qP) (h7 : D7c P₀ c Pal) (hloc : Core_loc P₀ c Pal)
    (hA : OpA_19 P₀ c Pal) (hB : OpB A G14 P₀ c Pal) (hrec : D_10_13 A G14 P₀ c) (h15 : D_15 (20 * P₀.σ))
    (hfill : Core_fill14 P₀ c Pal) : D_14_19 A G14 P₀ c Pal := by
  by_cases hex : ∃ k S, SOk P₀ (c.kk k) S
  swap
  · exact ⟨4 * P₀.B + 4 * c.cP, le_rfl, 1, one_pos, 0, fun S D hS => absurd ⟨_, S, hS⟩ hex⟩
  obtain ⟨k', S', hS'⟩ := hex
  have hσ : 0 < P₀.σ := by rw [← hS'.same.σ]; exact hS'.exp.σpos
  have hσ1 : 40 * P₀.σ ≤ 1 := by
    rw [← hS'.same.σ]; linarith [hS'.exp.s1, hS'.exp.θγ, hS'.exp.θpos, hS'.exp.σpos]
  obtain ⟨k, hk, L₀, hL₀, CB, hCB, h⟩ := contract14 hσ hσ1 hcP hS'.d1.gap.2 h7 hloc hA hB hrec h15 hfill
  refine ⟨k, hk, L₀, by linarith, 0, fun S D hS hprior _ htori => ?_⟩
  obtain ⟨h1, h2⟩ := h S D hS hprior htori
  set L := CB * max D 1 with hL
  have hL0 : 0 ≤ L := mul_nonneg hCB (le_trans zero_le_one (le_max_right _ _))
  have iter : ∀ n : ℕ, P5At (c.kk k) Pal (max (L / 2 ^ n) L₀) S D := by
    intro n
    induction n with
    | zero => exact h2.mono (by simp)
    | succ n ih =>
      by_cases hn : L₀ ≤ L / 2 ^ n
      · rw [max_eq_left hn] at ih
        refine (h1 _ hn ih).mono ?_
        rw [pow_succ, ← div_div]; exact le_max_left _ _
      · rw [max_eq_right (not_le.1 hn).le] at ih
        exact ih.mono (le_max_right _ _)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt L (one_lt_two : (1 : ℝ) < 2)
  have := iter n
  rwa [max_eq_right] at this
  rw [div_le_iff₀ (by positivity)]
  nlinarith

#print axioms D_14_of_citations
end FH.X
