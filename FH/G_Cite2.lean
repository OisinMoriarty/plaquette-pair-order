/-
FH.G_Cite2: Theorem G.14 derived from G.5, G.6, G.9, G.12, G.13 and the named facts `Facts14`. No axioms, no `sorry`.
The derivation shows that `d₀` depends on `F` (items 1–3), `a₀`, `z`, `η`, `s₀` only, provided the thresholds of the cited results do.
-/
import FH.G_Cite1
open Filter Topology
noncomputable section
namespace FHG
open FH
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}

/-- NAMED facts about the true trace and `Z_d^+` on one torus: `g19` is (G19) with `sinh b_j ≥ b_j ≥ b/√2`; `dif` smoothness in the pin rate;
`pin`: at `b = 0` the pin raises the pressure; `hor`: at `s = 0` the axis of the skew field does not matter; `cvx`, `even`: `log Z_d^+` is
convex in `(b,v)` and even in `b` ("Mixed lower"). -/
structure Facts14 (M : Model) (F : Fix3) (q : Par) (μ m : ℝ) (d J : ℕ) : Prop where
  g19 : ∀ e hor b g, UE e hor → 0 < b → G11 F d g → (4 * Real.sqrt 2 * M.τ)⁻¹ * b * deriv (fun g => Pd M q μ m d J (fe e hor b 0) g) g ^ 2 ≤
    deriv (fun s => Pd M q μ m d J (fe e hor b s) g) 0
  dif : ∀ e hor b g, G11 F d g → DifferentiableAt ℝ (fun g => Pd M q μ m d J (fe e hor b 0) g) g
  pin : ∀ v, Pd M q μ m d J { v := v } 0 ≤ Pd M q μ m d J { v := v } (wd F d)
  hor : ∀ (y : Fld) g, y.s = 0 → Pd M q μ m d J y g = Pd M q μ m d J { y with hor := true } g
  cvx : ConvexOn ℝ Set.univ (Pp M F q μ m d J)
  even : ∀ z, Pp M F q μ m d J ![-z 0, -z 1, z 2] = Pp M F q μ m d J z
def Facts (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ (q : Par) s₀ CK μ m (d J : ℕ), 0 < CK → 4 ≤ d →
  Hyp9 rk M F q s₀ CK μ m d J → Facts14 M F q μ m d J

set_option maxHeartbeats 1200000 in
/-- horizontal lower bound on one torus -/
theorem hor14 {μ m : ℝ} {d J : ℕ} (hd : 1 ≤ d) (hf : Facts14 M F q μ m d J) {p u e2 c0 c1 C12 C13 k T E c K r Cy : ℝ} {e : ℝ × ℝ} {hor : Bool}
    (hU : UE e hor) (hu : 0 < u) (hc0 : 0 < c0) (h12 : 0 < C12) (h13 : 0 < C13) (dk : k = (4 * Real.sqrt 2 * M.τ)⁻¹) (hk : 0 < k)
    (dc : c = min c0 1) (dK : K = 1 + (3 * (C12 + C13) + 1) / k) (dr : r = c ^ 2 / (32 * K ^ 2)) (E0 : 0 ≤ E) (E1 : E ≤ 1) (Er : 80 * E ≤ c * r ^ 2)
    (w1 : wd F d < r ^ 2 * u ^ 2) (w2 : (C12 + C13) * wd F d ≤ E * u ^ 2) (T1 : T / d ≤ E / 2 * u ^ 2) (T2 : 1 ≤ T)
    (he2 : C13 * e2 ≤ E / 16) (s1 : 4 * u ≤ c1) (s2 : 3 * u ≤ Cy * (d : ℝ) ^ (-F.γ)) (s3 : r ^ 2 * u ^ 2 ≤ 1) (s4 : r ^ 2 * u ^ 2 ≤ 2 * (d : ℝ) ^ (-F.γ)) (r1 : r ≤ 1)
    (g6 : ∀ g, 0 ≤ g → g ≤ 1 → p + c0 * g - T / d ≤ Pd M q μ m d J Fld.zero g)
    (g12 : ∀ (y : Fld) g, wd F d ≤ g → g ≤ 1 → Real.sqrt (y.b1 ^ 2 + y.b2 ^ 2) ≤ c1 → |y.s| ≤ c1 → y.v = 0 →
      Pd M q μ m d J y g ≤ p + C12 * (y.b1 ^ 2 + y.b2 ^ 2 + y.v ^ 2 + y.s ^ 2 + g) + T / d)
    (g13 : ∀ b g s, Real.sqrt (b ^ 2 + s ^ 2) ≤ Cy * (d : ℝ) ^ (-F.γ) → G11 F d g →
      let P := fun b s => Pd M q μ m d J (fe e hor b s) g
      P 0 0 - C13 * e2 * b ^ 2 - (d : ℝ)⁻¹ ≤ P b 0 ∧
      P b 0 + s * deriv (P b) 0 ≤ (P (2 * b) 0 + P 0 (2 * s)) / 2 + C13 * s ^ 2 + C13 * e2 * (b ^ 2 + s ^ 2) + (d : ℝ)⁻¹) :
    p + c * r ^ 2 / 8 * u ^ 2 < Pd M q μ m d J (fe e hor (2 * u) 0) (wd F d) := by
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have w0 : 0 < wd F d := Real.exp_pos _
  have r0 : 0 < r := by
    have : 0 < c := by rw [dc]; positivity
    have : 0 < K := by rw [dK]; positivity
    rw [dr]; positivity
  have u2 : 0 < u ^ 2 := by positivity
  have T3 : (d : ℝ)⁻¹ ≤ E / 2 * u ^ 2 := by
    refine le_trans ?_ T1; rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right T2 d0.le
  have rng : ∀ g, wd F d ≤ g → g ≤ r ^ 2 * u ^ 2 → G11 F d g := fun g h1 h2 => ⟨h1, h2.trans s4⟩
  have rad : ∀ b s : ℝ, b ^ 2 + s ^ 2 ≤ (3 * u) ^ 2 → Real.sqrt (b ^ 2 + s ^ 2) ≤ Cy * (d : ℝ) ^ (-F.γ) := fun b s h =>
    ((Real.sqrt_le_sqrt h).trans (Real.sqrt_sq (by linarith)).le).trans s2
  have er2 : ∀ X, 0 ≤ X → X ≤ 5 * u ^ 2 → C13 * e2 * X ≤ E / 2 * u ^ 2 := by
    intro X h0 h1
    have a1 := mul_le_mul_of_nonneg_right he2 h0
    have a2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ E / 16 by linarith)
    have a3 := mul_nonneg E0 u2.le
    linarith
  have nb : ∀ b s : ℝ, (fe e hor b s).b1 ^ 2 + (fe e hor b s).b2 ^ 2 = b ^ 2 := by
    intro b s; simp only [fe]; have := hU.1; calc (b * e.1) ^ 2 + (b * e.2) ^ 2 = b ^ 2 * (e.1 ^ 2 + e.2 ^ 2) := by ring
      _ = _ := by rw [this, mul_one]
  have hz : ∀ g, Pd M q μ m d J (fe e hor 0 0) g = Pd M q μ m d J Fld.zero g := by
    intro g; rw [hf.hor _ g rfl]; simp [fe, Fld.zero]
  have mc : ∀ X, 0 ≤ X → C12 * X ≤ (C12 + C13) * X := fun X h => mul_le_mul_of_nonneg_right (by linarith) h
  refine Fin.core14 (P := fun b g s => Pd M q μ m d J (fe e hor b s) g) (Dg := fun b g => deriv (fun g => Pd M q μ m d J (fe e hor b 0) g) g)
    (Ds := fun b g => deriv (fun s => Pd M q μ m d J (fe e hor b s) g) 0) (C := C12 + C13) (k := k) (e := E) (K := K) (c0 := c0)
    hu w0 E0 E1 hc0 (by linarith) hk dc dK dr w1 w2 Er ?_ ?_ ?_ ?_ ?_ ?_
  · intro g h1 h2
    have := g6 g (w0.le.trans h1) (h2.trans s3)
    show _ ≤ Pd M q μ m d J (fe e hor 0 0) g
    rw [hz]; linarith [mul_nonneg E0 u2.le]
  · intro g h1 h2 b hb
    have hb2 : b ^ 2 ≤ 4 * u ^ 2 := by rcases hb with rfl | rfl <;> nlinarith
    have := (g13 b g 0 (rad _ _ (by nlinarith)) (rng g h1 h2)).1
    have := er2 (b ^ 2) (sq_nonneg _) (by linarith)
    show Pd M q μ m d J (fe e hor 0 0) g - _ ≤ Pd M q μ m d J (fe e hor b 0) g
    linarith
  · intro g h1 h2 b s hb
    have ru : (r * u) ^ 2 ≤ u ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_left u2.le (by nlinarith)
    have hb2 : b ^ 2 + s ^ 2 ≤ 5 * u ^ 2 := by rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith
    have a1 := (g13 b g s (rad _ _ (by nlinarith)) (rng g h1 h2)).2
    have a2 := er2 (b ^ 2 + s ^ 2) (by positivity) hb2
    have a3 : C13 * s ^ 2 ≤ (C12 + C13) * s ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)
    linarith
  · intro g h1 h2
    have g0 : 0 ≤ g := w0.le.trans h1
    have c10 : 0 < c1 := by linarith
    refine ⟨?_, fun s hs => ?_⟩
    · have a := g12 (fe e hor (4 * u) 0) g h1 (h2.trans s3) (by rw [nb, Real.sqrt_sq (by linarith)]; exact s1) (by simp [fe, c10.le]) rfl
      rw [nb] at a; simp only [fe] at a ⊢
      have := mc ((4 * u) ^ 2 + g) (by positivity)
      linarith [mul_nonneg E0 u2.le]
    · have hs' : |s| ≤ c1 := by
        have ruu : r * u ≤ u := mul_le_of_le_one_left hu.le r1
        have : 0 < r * u := by positivity
        rcases hs with rfl | rfl | rfl <;> rw [abs_of_nonneg (by linarith)] <;> linarith
      have a := g12 (fe e hor 0 s) g h1 (h2.trans s3) (by rw [nb]; simp [c10.le]) hs' rfl
      rw [nb] at a; simp only [fe] at a ⊢
      have := mc (s ^ 2 + g) (by positivity)
      linarith [mul_nonneg E0 u2.le]
  · intro g h1 h2 b hb
    rw [dk]
    exact hf.g19 e hor b g hU (by rcases hb with rfl | rfl <;> linarith) (rng g h1 h2)
  · intro g h1 h2 b hb
    exact (hf.dif e hor b g (rng g h1 h2)).hasDerivAt

/-- largeness of `d`: depends on `F`, `a₀` and a number `κ` -/
theorem large (hF : F.Ok) {a0 κ : ℝ} (ha : 0 < a0) (hκ : 0 < κ) : ∃ d0 : ℝ, 1 ≤ d0 ∧ ∀ d : ℝ, d0 ≤ d → wd F d ≤ 1 / d ∧
    ∀ a, (a = a0 * d ^ (-F.γ) ∨ a = a0 * d ^ (-F.γ')) → 0 < a ∧ a ≤ κ ∧ a ≤ a0 * d ^ (-F.γ) ∧ 1 / d ≤ κ * a ^ 2 := by
  have g0 := hF.gpos; have g1 := hF.glt
  have s0 : 0 < F.σ := by have := hF.x.g11.1; unfold Fix3.σ; linarith
  have ks : 0 < F.κs := by unfold Fix3.κs; linarith
  have gg : F.γ ≤ F.γ' := by have := hF.x.g11.2.1; have := hF.x.g11.1; unfold Fix3.γ' Fix3.γ Fix3.σ; linarith
  have g1' : F.γ' < 1 / 2 := by unfold Fix3.γ'; linarith
  have e1 : ∀ᶠ d : ℝ in atTop, Real.log d ≤ d ^ F.κs := by
    filter_upwards [(isLittleO_log_rpow_atTop ks).bound one_pos, eventually_ge_atTop 1] with d h h1
    rw [one_mul, Real.norm_of_nonneg (Real.log_nonneg h1), Real.norm_of_nonneg (by positivity)] at h; exact h
  have e2 : ∀ᶠ d : ℝ in atTop, a0 / κ ≤ d ^ F.γ := (tendsto_rpow_atTop g0).eventually_ge_atTop _
  have e3 : ∀ᶠ d : ℝ in atTop, 1 / (κ * a0 ^ 2) ≤ d ^ (1 - 2 * F.γ') := (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _
  obtain ⟨d0, h⟩ := eventually_atTop.1 (e1.and (e2.and e3))
  refine ⟨max d0 1, le_max_right _ _, fun d hd => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h d ((le_max_left _ _).trans hd)
  have d1 : 1 ≤ d := (le_max_right _ _).trans hd
  have dp : 0 < d := by linarith
  refine ⟨?_, fun a hA => ?_⟩
  · unfold wd; rw [Real.exp_neg, one_div]
    exact inv_anti₀ dp (by calc d = Real.exp (Real.log d) := (Real.exp_log dp).symm
                              _ ≤ _ := Real.exp_le_exp.2 h1)
  · have : ∃ α, F.γ ≤ α ∧ α ≤ F.γ' ∧ a = a0 * d ^ (-α) := by
      rcases hA with h | h
      · exact ⟨_, le_rfl, gg, h⟩
      · exact ⟨_, gg, le_rfl, h⟩
    obtain ⟨α, α1, α2, rfl⟩ := this
    have m1 : d ^ (-α) ≤ d ^ (-F.γ) := Real.rpow_le_rpow_of_exponent_le d1 (by linarith)
    refine ⟨by positivity, ?_, mul_le_mul_of_nonneg_left m1 ha.le, ?_⟩
    · refine (mul_le_mul_of_nonneg_left m1 ha.le).trans ?_
      rw [Real.rpow_neg dp.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      rwa [div_le_iff₀ hκ, mul_comm] at h2
    · have m2 : d ^ (1 - 2 * F.γ') ≤ d ^ (1 - 2 * α) := Real.rpow_le_rpow_of_exponent_le d1 (by linarith)
      have m3 := h3.trans m2
      rw [div_le_iff₀ (by positivity)] at m3 ⊢
      have m4 : κ * (a0 * d ^ (-α)) ^ 2 * d = d ^ (1 - 2 * α) * (κ * a0 ^ 2) := by
        have : (d ^ (-α)) ^ 2 * d = d ^ (1 - 2 * α) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul dp.le]; nth_rw 2 [← Real.rpow_one d]; rw [← Real.rpow_add dp]; congr 1; push_cast; ring
        rw [← this]; ring
      rw [m4]; exact m3

theorem sq3_eq (z : Fin 3 → ℝ) : sq3 z = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
  unfold sq3 n3; rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_three]

theorem Hyp9.mono {s₀ C C' μ m : ℝ} {d J : ℕ} (h : C ≤ C') (H : Hyp9 rk M F q s₀ C' μ m d J) : Hyp9 rk M F q s₀ C μ m d J :=
  ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.mono (mul_le_mul_of_nonneg_right h (by positivity))⟩

end FHG
#print axioms FHG.hor14
#print axioms FHG.large
