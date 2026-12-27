/- The density at a single fixed ratio and zero field bounds the pressure
   for an arbitrary run. This also yields a coarse bound on all large boxes. -/
import FH.J8_Scale
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J8
open FH FH.DR FH.T.U FH.R8 FH.R8.Q
variable {P₀ : Params} {c : DConst} {A : PriorPreds}
    {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ}

variable {R : Run A P₀ c}

lemma fixed {S : State} {Φ : MPot} (t : StateOk P₀ c S) (h0 : 0 ≤ c.str)
    (sup : KQ.Sup S Φ) : Fixed S c.str c.cμ Φ := by
  refine ⟨sup, t.mu, ?_, h0⟩
  have ν := abs_le.1 t.d1.nu
  rw [abs_le]
  constructor <;> linarith [ν.1, ν.2]

lemma press (h0 : 0 ≤ c.str) (hsup : ∀ᶠ n in atTop, ∃ Φ, KQ.Sup (R.S n) Φ)
    {j : ℕ} {r : ℝ} (lim : QjLim R j 0 r) :
    ∀ᶠ n in atTop, pressure (R.S n) c.str ≤
    (R.S n).P.p + (|r| + 2) * (aR (R.S n).P (R.D n))^2 := by
  filter_upwards [lim 1 one_pos, hsup,
    side_est R j 0 (6 * (16 + 2112 * P₀.τ)) one_pos] with n hu hsupn hh
  obtain ⟨Φ,sup⟩ := hsupn
  obtain ⟨i, -, he, _⟩ := hh
  have f := fixed (R.ok n) h0 sup
  let D := R.D n
  let w := dIdx D j
  let a := aR (R.S n).P D
  let s := side D j
  have ws : 0 < (w : ℝ) := by exact_mod_cast (show 0 < w from i)
  have b0 : 0 < (b₀ : ℝ) := by norm_num [b₀]
  have p : 0 < s := by change 0 < (b₀ : ℝ) * w; positivity
  have hs : seam (R.S n) / w ≤ a^2 := by
    rw [← (R.ok n).same.τ, one_mul] at he
    change 6 * (16 + 2112 * (R.S n).P.τ) * s ^ 2 ≤ a ^ 2 * s ^ 3 at he
    rw [seam, div_div, div_le_iff₀ (mul_pos b0 ws)]
    change _ ≤ a^2 * s
    exact le_of_mul_le_mul_right (show _ * s ^ 2 ≤ _ * s ^ 2 by linarith only [he]) (by positivity)
  have ht := hu.2
  rw [smul_zero, Qj, ← f.rate_eq, EReal.coe_le_coe_iff] at ht
  have hr : rate (R.S n) c.str w ≤ (R.S n).P.p + a ^ 2 * (r + 1) := by
    apply le_of_mul_le_mul_right _ (cube_pos w)
    change rate (R.S n) c.str w * (cubeBox w).vol ≤ (R.S n).P.p * (cubeBox w).vol +
      a ^ 2 * (cubeBox w).vol * (r + 1) at ht
    linarith only [ht]
  refine (f.press_le i).trans ?_
  change rate (R.S n) c.str w + seam (R.S n) / w ≤ (R.S n).P.p + (|r| + 2) * a ^ 2
  linarith only [hs, hr, mul_le_mul_of_nonneg_right (le_abs_self r) (sq_nonneg a)]

open FH.F8

theorem rect [FHGR.U.Item3] {C₁ C₂ : ℝ}
    (h0 : 0 ≤ c.str) (pos : 0 ≤ c.cμ)
    (p4 : KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (hsup : ∀ᶠ n in atTop, ∃ Φ, KQ.Sup (R.S n) Φ) (lim : Density R g q)
    (z : V3_D) :
    ∃ B ≥ 0, ∀ j, ∀ᶠ n in atTop, ∀ Q : Box, Large Q (side (R.D n) j / 2) →
      openSup (R.S n) 16 Q (aR (R.S n).P (R.D n) • z) ≤
      ((((R.S n).P.p + aR (R.S n).P (R.D n) ^ 2 * B) * Q.vol : ℝ) : EReal) := by
  obtain ⟨Cb, hb, C₀, hc, bare⟩ := bare_price P₀ c pos
  obtain ⟨j₀,hl⟩ := lim.1
  let e := |g j₀ 0| + 2
  let B := max C₁ Cb
  let T := coeff P₀ C₀ C₂
  have hT : 0 ≤ T := coeff_nonneg (exps R).2.2.1 hc _
  have he : 0 ≤ e := by unfold e; positivity
  have hB : 0 < B := hb.trans_le (le_max_right _ _)
  refine ⟨e + B * n3 z ^ 2 + T * (1 + 4 * n3 z ^ 2), by positivity, fun j => ?_⟩
  filter_upwards [scale R z j, hsup, press h0 hsup (hl j₀ le_rfl 0)] with n hn hsupn hp
  intro Q lg
  obtain ⟨i, hw, hs, ha, hu⟩ := hn
  obtain ⟨Φ,sup⟩ := hsupn
  have big : Large Q (mesh i) :=
    ⟨hw.trans lg.1, hw.trans lg.2.1, hw.trans lg.2.2⟩
  have t := R.ok n
  refine (rect_price t (R.prior n) hc sup (bare _ t _ (fixed t h0 sup)) p4 ha B
    (le_max_left _ _) (le_max_right _ _) hs big).trans ?_
  exact EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_right
    (price_num hT he z hp hu) (volume_nn Q))

end FH.J8
#print axioms FH.J8.rect
