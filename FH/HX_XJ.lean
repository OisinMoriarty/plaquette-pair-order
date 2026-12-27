/-
FH.HX_XJ: Step 2 of Proposition H.15: `boot`: four consecutive filters whose weights differ by at most `N^{1/8}` give `Cut`, `Let` for the first two, uniformly in `ε`; `boot1`: the same without filter.
-/
import FH.HX_XI

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX
open FH.HX.Pm (Pr)

section M
variable {D : Local} (hD : D.Good)
/-- `Cut` and `Let` for a pair of filters in the Gibbs state -/
def CL (D : Local) (c ε : ℝ) (L : ℕ) [NeZero L] (β μ : ℝ) (φ φ' : ℝ → ℝ) : Prop :=
  Cut c (Nn L)⁻¹ (c * (Nn L)⁻¹^5) (rG β (Hmu D L ε μ)) (Hmu D L ε μ) (fnP (bp D.bF 0) φ) (fnP (bp D.bF 0) φ') ∧
    ∀ q, Let c (Nn L)⁻¹ (c * (Nn L)⁻¹^5) (rG β (Hmu D L ε μ)) (Hmu D L ε μ) (fnP (bp D.bF 0) φ) (fnP (bp D.bF 0) φ') (bp D.bF q) ∧
      Let c (Nn L)⁻¹ (c * (Nn L)⁻¹^5) (rG β (Hmu D L ε μ)) (Hmu D L ε μ) (fnP (bp D.bF 0) φ) (fnP (bp D.bF 0) φ') (bp D.bF q)ᴴ
include hD
/-- one step of (H26) -/
lemma stepF {φ φ' : ℝ → ℝ} {w : ℝ} (h : Pr φ φ' w) : ∃ C A c ε1 : ℝ, 1 ≤ C ∧ 1 ≤ A ∧ 1 ≤ c ∧ 0 < ε1 ∧ ε1 ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L → ∀ μ, |μ| ≤ 1 → ∀ β, Nn L ≤ β → ∀ M, 1 ≤ M →
    let ρ := rG β (Hmu D L ε μ); let g : FOp L := fnP (bp D.bF 0) φ; let g' : FOp L := fnP (bp D.bF 0) φ'
    XV D ε ρ 1 ≤ 13 * C ∧ (∀ B, 0 ≤ B → ((Nn L)⁻¹)^4 ≤ sn ρ g ^ 2 → sn ρ g' ^ 2 ≤ M * sn ρ g ^ 2 → XV D ε ρ g' ≤ B * sn ρ g' → XV D ε ρ g ^ 2 ≤ A * (1 + (Nn L)⁻¹^2 * M * (1 + B)) * sn ρ g ^ 2) ∧
      ∀ B, 0 ≤ B → XV D ε ρ g' ≤ B * sn ρ g' → XV D ε ρ g ≤ B * sn ρ g → CL D (c * (1 + B)) ε L β μ φ φ' := by
  obtain ⟨c, e1, hc, he1, he1', H1⟩ := brF hD h
  obtain ⟨C, e2, hC, he2, he2', H2⟩ := fS_E hD
  have C0 : 0 < C := by linarith
  refine ⟨C, C * (13 + c * (1 + 13 * C)) + C * c, c * (1 + 13 * C), min e1 e2, hC, by nlinarith [mul_pos C0 C0, mul_pos C0 (show 0 < c by linarith)], by nlinarith, lt_min he1 he2, (min_le_left _ _).trans he1', fun ε e0 el L nz hev hL4 μ hμ β hβ M M1 => ?_⟩
  intro ρ g g'
  have hN := Nn_pos (L := L)
  have k0 : 0 < (Nn L)⁻¹ := inv_pos.mpr hN
  have hN1 : 1 ≤ Nn L := by
    have : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
    unfold Nn; exact one_le_pow₀ this
  have k1 : (Nn L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
  have kn : (Nn L)⁻¹ * Nn L = 1 := inv_mul_cancel₀ hN.ne'
  have β0 : 0 < β := hN.trans_le hβ
  have hH := Hmu_herm D L ε μ
  have st : IsState ρ := rG_state hH β
  have ds : ∀ X : FOp L, dG β (Hmu D L ε μ) X = sn ρ X ^ 2 := fun X => by rw [sn_sq st]; unfold dG; rw [gib_rG]
  have b := H1 ε e0 (el.trans (min_le_left _ _)) L nz hev hL4 μ hμ ρ st
  have f := H2 ε e0 (el.trans (min_le_right _ _)) L nz hev hL4 μ hμ β hβ
  have xE : ∀ G : FOp L, opN G ≤ 1 → ((Nn L)⁻¹)^4 ≤ sn ρ G ^ 2 → XV D ε ρ G ^ 2 ≤ C * (13 * sn ρ G ^ 2 + (Nn L)⁻¹ * EG β (Hmu D L ε μ) G) := fun G g1 hp => by
    have := f G g1 (by rw [ds]; exact hp)
    rw [XV_sq e0, ds] at *
    have t := mul_le_mul_of_nonneg_left this (show 0 ≤ (Nn L)⁻¹ / ε^2 by positivity)
    refine t.trans (le_of_eq ?_)
    calc _ = C * (13 * ((Nn L)⁻¹ * Nn L) * sn ρ G ^ 2 + (Nn L)⁻¹ * EG β (Hmu D L ε μ) G) := by field_simp
      _ = _ := by rw [kn, mul_one]
  have x1 : XV D ε ρ 1 ≤ 13 * C := by
    have s1 : sn ρ (1 : FOp L) = 1 := sn_one st
    have := xE 1 opN_one (by rw [s1, one_pow]; exact pow_le_one₀ k0.le k1)
    have E1 : EG β (Hmu D L ε μ) (1 : FOp L) = 0 := by
      unfold EG; rw [mul_one, one_mul, sub_self, mul_zero, gib_rG]; unfold ex; simp
    rw [s1, E1, mul_zero, add_zero] at this
    refine le_of_sq_le_sq (this.trans ?_) (by linarith)
    nlinarith
  have B1 := (inst hD (L := L)).le _ (inst hD (L := L)).b
  have g1 : opN g ≤ 1 := fnP_le B1 zero_le_one fun t _ _ => by rw [abs_of_nonneg (h.b t).1]; exact (h.b t).2
  have x10 := XV_nn (D := D) e0 ρ (1 : FOp L)
  refine ⟨x1, fun B B0 hp hpp hx => ?_, fun B B0 hx hx' => ?_⟩
  · have xg : XV D ε ρ g ≤ XV D ε ρ 1 := by have := XV_le hD e0 st (cm_g hD φ) g1 (1 : FOp L); rwa [mul_one, one_mul] at this
    have z : Zs D ε ρ g ≤ 1 + XV D ε ρ 1 := by
      have := (sn_le st g).trans g1; show sn ρ _ + XV D ε ρ _ ≤ _; linarith
    have K := cutOf hD h hc e0 st (fun V => ⟨(b V).1, (b V).2.1, (b V).2.2.1⟩) B0 hx z
    have h3 := (cut_E st hH K).trans (add_le_add_right (mul_le_mul_of_nonneg_left K.gC (sn_nn _)) _)
    have hE : EG β (Hmu D L ε μ) g ≤ 1/2 * (sn ρ g' * (c * (1 + B) * (Nn L)⁻¹ * sn ρ g') + 2 * (c * (Nn L)⁻¹^5 * (1 + XV D ε ρ 1))) := by
      have h2 := congrArg Complex.re (H_2_2_proof _ (Hmu D L ε μ) g β hH β0).2
      rw [Complex.ofReal_re, K.gh, gib_rG] at h2; linarith
    exact step_num hC hc k0 k1 M1 hp (sn_nn _) hpp B0 hx x1 hE (xE g g1 hp)
  · obtain ⟨K, Le⟩ := cutLet hD h hc e0 st b B0 (by linarith : (0:ℝ) ≤ 13 * C) x1 hx hx'
    have cc : c * (1 + B + 13 * C) ≤ c * (1 + 13 * C) * (1 + B) := by
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by linarith); nlinarith [mul_nonneg C0.le B0]
    have ee : c * (1 + B + 13 * C) * (Nn L)⁻¹^5 ≤ c * (1 + 13 * C) * (1 + B) * (Nn L)⁻¹^5 := mul_le_mul_of_nonneg_right cc (by positivity)
    have lm : ∀ {A : FOp L}, Let (c * (1 + B + 13 * C)) (Nn L)⁻¹ (c * (1 + B + 13 * C) * (Nn L)⁻¹^5) ρ (Hmu D L ε μ) g g' A → Let (c * (1 + 13 * C) * (1 + B)) (Nn L)⁻¹ (c * (1 + 13 * C) * (1 + B) * (Nn L)⁻¹^5) ρ (Hmu D L ε μ) g g' A := fun h =>
      ⟨h.a1, h.b1.trans (mul_le_mul_of_nonneg_right cc k0.le), h.b2.trans (mul_le_mul_of_nonneg_right cc (by positivity)), h.b3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cc k0.le) (sn_nn _)),
        h.b3g.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cc k0.le) (sn_nn _)), h.b4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cc k0.le) (sn_nn _)), h.s.trans ee, h.sD.trans (mul_le_mul_of_nonneg_left ee (by norm_num))⟩
    exact ⟨K.mono cc ee, fun q => ⟨lm (Le q).1, lm (Le q).2⟩⟩
/-- weights increase along the filters -/
lemma sn_pr {φ φ' : ℝ → ℝ} {w : ℝ} (h : Pr φ φ' w) {L : ℕ} [NeZero L] {ρ : FOp L} (st : IsState ρ) : sn ρ (fnP (bp D.bF 0) φ : FOp L) ^ 2 ≤ sn ρ (fnP (bp D.bF 0) φ' : FOp L) ^ 2 := by
  have B1 := (inst hD (L := L)).le _ (inst hD (L := L)).b
  refine pow_le_pow_left₀ (sn_nn _) ?_ 2
  have e : (fnP (bp D.bF 0) φ : FOp L) = fnP (bp D.bF 0) φ * fnP (bp D.bF 0) φ' := by
    rw [fnP_mul]; congr 1; funext t; by_cases y : φ t = 0
    · rw [y, zero_mul]
    · rw [h.one t y, mul_one]
  rw [e]; exact (sn_mul st _ _).trans (mul_le_of_le_one_left (sn_nn _) (fnP_le B1 zero_le_one fun t _ _ => by rw [abs_of_nonneg (h.b t).1]; exact (h.b t).2))
lemma boot1 : ∃ c ε1 : ℝ, 1 ≤ c ∧ 0 < ε1 ∧ ε1 ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L → ∀ μ, |μ| ≤ 1 → ∀ β, Nn L ≤ β → CL D c ε L β μ (fun _ => 1) (fun _ => 1) := by
  have P1 : Pr (fun _ => (1:ℝ)) (fun _ => 1) 1 := ⟨one_pos, contDiff_const, fun _ => ⟨zero_le_one, le_rfl⟩, fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ => rfl, fun _ _ _ h => absurd rfl h⟩
  obtain ⟨C, A, c, ε1, hC, hA, hc, h1, h1', H⟩ := stepF hD P1
  refine ⟨c * (1 + 13 * C), ε1, by nlinarith, h1, h1', fun ε e0 el L nz hev hL4 μ hμ β hβ => ?_⟩
  obtain ⟨a, -, k⟩ := H ε e0 el L nz hev hL4 μ hμ β hβ 1 le_rfl
  have st : IsState (rG β (Hmu D L ε μ)) := rG_state (Hmu_herm D L ε μ) β
  have e : XV D ε (rG β (Hmu D L ε μ)) (fnP (bp D.bF 0) fun _ => 1) ≤ 13 * C * sn (rG β (Hmu D L ε μ)) (fnP (bp D.bF 0) fun _ => 1) := by rw [fnP_one, sn_one st, mul_one]; exact a
  exact k _ (by linarith) e e
set_option maxHeartbeats 4000000 in
theorem boot {φ0 φ1 φ2 φ3 : ℝ → ℝ} {w : ℝ} (p01 : Pr φ0 φ1 w) (p12 : Pr φ1 φ2 w) (p23 : Pr φ2 φ3 w) : ∃ c ε1 : ℝ, 1 ≤ c ∧ 0 < ε1 ∧ ε1 ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L → ∀ μ, |μ| ≤ 1 → ∀ β, Nn L ≤ β →
    ∀ M, 1 ≤ M → M^8 = Nn L → ((Nn L)⁻¹)^4 ≤ dG β (Hmu D L ε μ) (fnP (bp D.bF 0) φ0) → dG β (Hmu D L ε μ) (fnP (bp D.bF 0) φ3) ≤ M * dG β (Hmu D L ε μ) (fnP (bp D.bF 0) φ0) → CL D c ε L β μ φ0 φ1 := by
  obtain ⟨C, A, c, e1, hC, hA, hc, h1, h1', H1⟩ := stepF hD p01
  obtain ⟨C', A', c', e2, hC', hA', hc', h2, h2', H2⟩ := stepF hD p12
  obtain ⟨C'', A'', c'', e3, hC'', hA'', hc'', h3, h3', H3⟩ := stepF hD p23
  -- common constants
  obtain ⟨Cm, hCm⟩ : ∃ Cm, Cm = C + C' + C'' := ⟨_, rfl⟩
  obtain ⟨Am, hAm⟩ : ∃ Am, Am = A + A' + A'' := ⟨_, rfl⟩
  have Cm1 : 1 ≤ Cm := by linarith
  have Am1 : 1 ≤ Am := by linarith
  obtain ⟨R1, hR1⟩ : ∃ R1, R1 = Am * (2 + Am * (2 + 13 * Cm)) := ⟨_, rfl⟩
  have R10 : 1 ≤ R1 := by
    have : 0 ≤ Am * (2 + 13 * Cm) := by positivity
    rw [hR1]; nlinarith
  obtain ⟨R, hR⟩ : ∃ R, R = Am * (2 + R1) := ⟨_, rfl⟩
  have R0 : 1 ≤ R := by rw [hR]; nlinarith
  have RR : R1 ≤ R := by rw [hR]; nlinarith
  refine ⟨c * (1 + R), min e1 (min e2 e3), by nlinarith, lt_min h1 (lt_min h2 h3), (min_le_left _ _).trans h1', fun ε e0 el L nz hev hL4 μ hμ β hβ M M1 hM hp0 hp3 => ?_⟩
  obtain ⟨x1, s1, k⟩ := H1 ε e0 (el.trans (min_le_left _ _)) L nz hev hL4 μ hμ β hβ M M1
  obtain ⟨-, s2, -⟩ := H2 ε e0 (el.trans ((min_le_right _ _).trans (min_le_left _ _))) L nz hev hL4 μ hμ β hβ M M1
  obtain ⟨-, s3, -⟩ := H3 ε e0 (el.trans ((min_le_right _ _).trans (min_le_right _ _))) L nz hev hL4 μ hμ β hβ M M1
  have hN := Nn_pos (L := L)
  have st : IsState (rG β (Hmu D L ε μ)) := rG_state (Hmu_herm D L ε μ) β
  have ds : ∀ X : FOp L, dG β (Hmu D L ε μ) X = sn (rG β (Hmu D L ε μ)) X ^ 2 := fun X => by rw [sn_sq st]; unfold dG; rw [gib_rG]
  rw [ds] at hp0 hp3; rw [ds] at hp3
  have m01 := sn_pr hD p01 st; have m12 := sn_pr hD p12 st; have m23 := sn_pr hD p23 st
  set ρ := rG β (Hmu D L ε μ)
  set g0 : FOp L := fnP (bp D.bF 0) φ0
  set g1 : FOp L := fnP (bp D.bF 0) φ1
  set g2 : FOp L := fnP (bp D.bF 0) φ2
  set g3 : FOp L := fnP (bp D.bF 0) φ3
  have M0 : 0 < M := by linarith
  have k0 : 0 < (Nn L)⁻¹ := inv_pos.mpr hN
  have kM : (Nn L)⁻¹ * M^8 = 1 := by rw [hM]; exact inv_mul_cancel₀ hN.ne'
  have B1 := (inst hD (L := L)).le _ (inst hD (L := L)).b
  have r1 : sn ρ g1 ^ 2 ≤ M * sn ρ g0 ^ 2 := by linarith
  have r2 : sn ρ g2 ^ 2 ≤ M * sn ρ g1 ^ 2 := by have := mul_le_mul_of_nonneg_left m01 M0.le; linarith
  have r3 : sn ρ g3 ^ 2 ≤ M * sn ρ g2 ^ 2 := by have := mul_le_mul_of_nonneg_left (m01.trans m12) M0.le; linarith
  have x3 : XV D ε ρ g3 ≤ 13 * Cm * M^16 * sn ρ g3 := by
    have g1' : opN g3 ≤ 1 := fnP_le B1 zero_le_one fun t _ _ => by rw [abs_of_nonneg (p23.b' t).1]; exact (p23.b' t).2
    have a := XV_le hD e0 st (cm_g hD φ3) g1' (1 : FOp L); rw [mul_one, one_mul] at a
    have b : 1 ≤ M^16 * sn ρ g3 := by
      refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (sn_nn _))
      have q : ((Nn L)⁻¹)^4 ≤ sn ρ g3 ^ 2 := hp0.trans (m01.trans (m12.trans m23))
      calc (1:ℝ)^2 = ((Nn L)⁻¹ * M^8)^4 := by rw [kM]; norm_num
        _ = M^32 * ((Nn L)⁻¹)^4 := by ring
        _ ≤ M^32 * sn ρ g3 ^ 2 := mul_le_mul_of_nonneg_left q (by positivity)
        _ = _ := by ring
    have c1 : 13 * C ≤ 13 * Cm := by rw [hCm]; linarith
    calc _ ≤ 13 * Cm * 1 := by rw [mul_one]; exact a.trans (x1.trans c1)
      _ ≤ 13 * Cm * (M^16 * sn ρ g3) := mul_le_mul_of_nonneg_left b (by linarith)
      _ = _ := by ring
  have p : ∀ {g : FOp L}, sn ρ g0 ^ 2 ≤ sn ρ g ^ 2 → 0 < sn ρ g := fun {g} h => by
    have : 0 < sn ρ g ^ 2 := lt_of_lt_of_le (by positivity) (hp0.trans h)
    have h0 := sn_nn (ρ := ρ) g; by_contra hh; have : sn ρ g = 0 := by linarith
    simp [this] at *
  -- `X = b s` with `b² ≤ ...`
  have div : ∀ {g : FOp L} {Y : ℝ}, sn ρ g0 ^ 2 ≤ sn ρ g ^ 2 → XV D ε ρ g ^ 2 ≤ Y * sn ρ g ^ 2 → XV D ε ρ g = XV D ε ρ g / sn ρ g * sn ρ g ∧ 0 ≤ XV D ε ρ g / sn ρ g ∧ (XV D ε ρ g / sn ρ g)^2 ≤ Y := fun {g Y} h h' => by
    have := p h
    exact ⟨by field_simp, div_nonneg (XV_nn e0 _ _) this.le, by rw [div_pow, div_le_iff₀ (by positivity)]; exact h'⟩
  have up : ∀ {a B : ℝ}, 0 ≤ B → a ≤ Am → a * (1 + (Nn L)⁻¹^2 * M * (1 + B)) ≤ Am * (1 + (Nn L)⁻¹^2 * M * (1 + B)) := fun hB h => mul_le_mul_of_nonneg_right h (by positivity)
  obtain ⟨u2, v2, w2⟩ := div (m01.trans m12) (s3 _ (by positivity) (hp0.trans (m01.trans m12)) r3 x3)
  have w2' := two_num Cm1 Am1 M1 kM k0 v2 (w2.trans (up (by positivity) (by rw [hAm]; linarith)))
  obtain ⟨u1, v1, w1⟩ := div m01 (s2 (Am * (2 + 13 * Cm) * M) (by positivity) (hp0.trans m01) r2 (by rw [u2]; exact mul_le_mul_of_nonneg_right w2'.1 (sn_nn _)))
  have w1' : (XV D ε ρ g1 / sn ρ g1)^2 ≤ R1 := (w1.trans (up (by positivity) (by rw [hAm]; linarith))).trans (w2'.2.trans hR1.ge)
  have le_sq : ∀ {x y : ℝ}, 0 ≤ x → 1 ≤ y → x^2 ≤ y → x ≤ y := fun hx hy h => le_of_sq_le_sq (h.trans (by nlinarith)) (by linarith)
  have f1 : XV D ε ρ g1 ≤ R1 * sn ρ g1 := by rw [u1]; exact mul_le_mul_of_nonneg_right (le_sq v1 R10 w1') (sn_nn _)
  obtain ⟨u0, v0, w0⟩ := div le_rfl (s1 R1 (by linarith) hp0 r1 f1)
  have k2 : (Nn L)⁻¹^2 * M ≤ 1 := by
    calc _ ≤ (Nn L)⁻¹^2 * M^16 := mul_le_mul_of_nonneg_left (le_self_pow₀ M1 (by norm_num)) (by positivity)
      _ = ((Nn L)⁻¹ * M^8)^2 := by ring
      _ = 1 := by rw [kM, one_pow]
  have w0' : (XV D ε ρ g0 / sn ρ g0)^2 ≤ R := (w0.trans (up (by linarith) (by rw [hAm]; linarith))).trans (by
    rw [hR]; refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have := mul_le_mul_of_nonneg_right k2 (show 0 ≤ 1 + R1 by linarith); linarith)
  have f0 : XV D ε ρ g0 ≤ R * sn ρ g0 := by rw [u0]; exact mul_le_mul_of_nonneg_right (le_sq v0 R0 w0') (sn_nn _)
  exact k R (by linarith) (f1.trans (mul_le_mul_of_nonneg_right RR (sn_nn _))) f0
end M
end FH.HX.Pe
#print axioms FH.HX.Pe.boot1
#print axioms FH.HX.Pe.boot
