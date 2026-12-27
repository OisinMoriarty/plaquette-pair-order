/-
FH.DX_D14c: Theorem D.14 (v19) from D.7(2), Operations A and B, D.10 with D.13.3 (records), D.15 and two named cores. The
contraction: for `L ≥ L₀`, if `L` bounds the ratio at all sides `≤ D` then so does `L/2`. The supremum `L_S` of the text is not
needed; `L_S < ∞` is the start of the iteration (D.7(2)). Localisation (line 3371) is proved here except for the subdivision.
-/
import FH.DX_D14b
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Pal : Palette}

/-- D.7(2) for the class with `k₀ = k` -/
def D7c (P₀ : Params) (c : DConst) (Pal : Palette) : Prop := ∀ k, KOk P₀ c k → ∃ CB : ℝ, ∀ (S : State), SOk P₀ (c.kk k) S →
  ∀ (Q : Box) (lam : Record) (v : Face → ℝ) (J : ℝ) (ext : Ext), Near (c.kk k) Q → ext.ok Q lam → Regular Pal S.P Q lam v →
    (∀ f, |v f| ≤ J) → (S.P.B : ℝ) ≤ Q.s → J ≤ c.hstar → lower (-CB * Q.s ^ 3) (Zfree S 0 ext Q lam)

/-- it follows from Lemma D.7 if `h_* ≤ h_*(D.7)`, `𝖡 ≥ 𝖡₀` and the palette fits -/
theorem D7c_of (h : D_7) : ∃ hs > 0, ∃ B₀ : ℕ, ∀ (P₀ : Params) (c : DConst) (Pal : Palette), B₀ ≤ P₀.B → c.hstar ≤ hs →
    Pal.Fits P₀.B → D7c P₀ c Pal := by
  obtain ⟨hs, h1, B₀, h⟩ := h
  refine ⟨hs, h1, B₀, fun P₀ c Pal hB hc hP k _ => ?_⟩
  obtain ⟨CB, h⟩ := h P₀ (c.kk k) Pal hB hc hP
  exact ⟨CB, fun S hS Q lam v J ext a1 a2 a3 a4 a5 a6 => (h S hS.toStateOk Q lam v J ext a1 a2.fits a3 a4 a5).2 a6⟩

/-- **Core_loc**: "Subdivide into cubes of side `w` by the balanced procedure of Lemma D.7(2): anchors increase to at most
`J + C/w²`. The interface price is `C_𝖡 s³/w`" (line 3371). `C₆` before `k₀` ("do not, by D.0", line 3376). -/
def Core_loc (P₀ : Params) (c : DConst) (Pal : Palette) : Prop := ∃ C₆ ≥ 0, ∀ k, KOk P₀ c k → ∃ CL ≥ 0,
  ∀ (S : State), SOk P₀ (c.kk k) S → ∀ (Q : Box) (lam : Record) (v : Face → ℝ) (J : ℝ) (ext : Ext), Near (c.kk k) Q →
  ext.ok Q lam → Regular Pal S.P Q lam v → (∀ f, |v f| ≤ J) → J ≤ c.hstar → ∀ j : ℕ, (S.P.B : ℝ) ≤ Q.s / 2 ^ j →
  ∃ (N m : ℕ) (Sl : Set (Fin m → ℝ)) (W : Fin N → Box) (rW : Fin N → (Fin m → ℝ) → Record) (u : Fin N → Face → ℝ),
    Sl.Nonempty ∧ N ≤ 8 ^ j ∧ ∑ i, (W i).vol = Q.vol ∧ (∀ i, Near (c.kk k) (W i) ∧ (W i).s = Q.s / 2 ^ j ∧
      (∀ f, |u i f| ≤ J + C₆ / (Q.s / 2 ^ j) ^ 2) ∧ ∀ t ∈ Sl, Regular Pal S.P (W i) (rW i t) (u i)) ∧
    ∀ x : Fin N → ℝ, (∀ t ∈ Sl, ∀ i e, Ext.ok (W i) (rW i t) e → lower (x i) (Zfree S 0 e (W i) (rW i t))) →
      lower (∑ i, x i - CL * (Q.s ^ 2 * 2 ^ j)) (Zfree S 0 ext Q lam)

theorem Wc_nonneg {P : Params} {s J : ℝ} (hs : 0 ≤ s) : 0 ≤ Wc P s J := by unfold Wc; positivity

theorem P5At.mono {S : State} {D L L' : ℝ} (h : P5At c Pal L S D) (hL : L ≤ L') : P5At c Pal L' S D := by
  intro Q lam v J ext h1 h2 h3 h4 h5 h6 h7
  refine le_trans ?_ (h Q lam v J ext h1 h2 h3 h4 h5 h6 h7)
  rw [EReal.coe_le_coe_iff]
  have := Wc_nonneg (P := S.P) (J := J) (show 0 ≤ Q.s by have : (0 : ℝ) ≤ S.P.B := by positivity
                                                         linarith)
  nlinarith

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

#print axioms D7c_of
#print axioms contract14
#print axioms D_14_of_citations
end FH
