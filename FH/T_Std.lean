/-
FH.T_Std: how the parts fit. The bound `|p - p_*| + |ν - 1|² ≤ C ε₀` is used in F.4 (l. 3611) and for (D1) (l. 3080: "The second follows from
`|ν-1|² ≤ Cε₀`"), and it is a hypothesis of every statement of Parts D and F (`SPrior.std`, `StateOk`). The text (v22) gives no proof and no source.
Here it is derived from results the text has: Lemma H.3 (pressure within `Cε` of the pure model), Theorem G.4 (upper bound `v/2 + v²/(2a_X)`), and
half filling of the pure model at `μ = 0`. No axioms, no `sorry`.
-/
import FH.T_F19
open MeasureTheory Filter Topology
noncomputable section
namespace FH.T
open FH

/-- NAMED inputs. `gX` = pressure per site of one pure layer in infinite volume. `near`: Lemma H.3 (`|min H_μ - E_X(μ)| ≤ C ε N`). `up`: (G5) divided by `N`,
`N → ∞`. `half`: `½ ∈ ∂gX(0)` (particle-hole symmetry). `gX(0) > 0`: a product state. -/
structure PureNear (M : FHG.Model) (gX : ℝ → ℝ) (C K em : ℝ) : Prop where
  near : ∀ ε μ, 0 < ε → ε ≤ em → |μ| ≤ 1 → |FHG.pinf M ε μ - gX μ| ≤ C * ε
  up : ∀ v, |v| ≤ 1 → gX v ≤ gX 0 + v / 2 + K * v ^ 2
  half : ∀ v, |v| ≤ 1 → gX 0 + v / 2 ≤ gX v
  pos : 0 < gX 0
  C0 : 0 ≤ C
  K0 : 0 ≤ K

/-- the elementary step: a subgradient of a function near one with these bounds is within `B r` of `½` -/
theorem half_of_sub {f g : ℝ → ℝ} {C K e μ m r A : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hn : ∀ x, |x| ≤ 1 → |f x - g x| ≤ C * e)
    (hu : ∀ v, |v| ≤ 1 → g v ≤ g 0 + v / 2 + K * v ^ 2) (hl : ∀ v, |v| ≤ 1 → g 0 + v / 2 ≤ g v) (hs : ∀ x, |x| ≤ 1 → f μ + m * (x - μ) ≤ f x)
    (r0 : 0 < r) (he : e ≤ r ^ 2) (hμ : |μ| ≤ A * r) (hA : (A + 1) * r ≤ 1) : |m - 1 / 2| ≤ (2 * C + K * (A + 1) ^ 2) * r := by
  have key : ∀ v, |v| = r → (m - 1 / 2) * v ≤ (2 * C + K * (A + 1) ^ 2) * r ^ 2 := by
    intro v hv
    have a1 : |μ + v| ≤ (A + 1) * r := (abs_add_le _ _).trans (by rw [hv]; linarith)
    have a2 : |μ + v| ≤ 1 := a1.trans hA
    have a3 : |μ| ≤ 1 := by have : A * r ≤ (A + 1) * r := by nlinarith
                            linarith
    have b1 := hs _ a2
    have b2 := (abs_le.1 (hn _ a2)).2
    have b3 := (abs_le.1 (hn _ a3)).1
    have b4 := hu _ a2
    have b5 := hl _ a3
    have b6 : (μ + v) ^ 2 ≤ ((A + 1) * r) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a1 2
    have b7 := mul_le_mul_of_nonneg_left b6 hK
    have b8 := mul_le_mul_of_nonneg_left he hC
    nlinarith
  have k1 := key r (abs_of_pos r0)
  have k2 := key (-r) (by rw [abs_neg, abs_of_pos r0])
  rw [abs_le]
  constructor
  · have : -((2 * C + K * (A + 1) ^ 2) * r) * r ≤ (m - 1 / 2) * r := by nlinarith
    exact le_of_mul_le_mul_right this r0
  · have : (m - 1 / 2) * r ≤ (2 * C + K * (A + 1) ^ 2) * r * r := by nlinarith
    exact le_of_mul_le_mul_right this r0

/-- **`|μ|, |ν-1|², |p-p_*| ≤ C ε₀`**, `p_* = 2τ gX(0)` -/
theorem stdN_of {M : FHG.Model} (hM : M.Ok) {gX : ℝ → ℝ} {C K em : ℝ} (hem : 0 < em) (h : PureNear M gX C K em) : StdN M := by
  obtain ⟨τ0, -, -, -, c0⟩ := hM.pos
  have hC := h.C0; have hK := h.K0
  set cm := M.cμ
  set B := 2 * C + K * (2 * cm + 1) ^ 2 with hB
  have B0 : 0 ≤ B := by positivity
  set Cs := 2 * cm + 4 * B ^ 2 + 2 * M.τ * (C + cm + K * (2 * cm) ^ 2) with hCs
  have x1 : 0 ≤ 4 * B ^ 2 := by positivity
  have x2 : 0 ≤ 2 * M.τ * (C + cm + K * (2 * cm) ^ 2) := by positivity
  refine ⟨Cs, by linarith, 2 * M.τ * gX 0, mul_pos (by linarith) h.pos, fun F hF hτ => ?_⟩
  refine ⟨⟨(2 * cm + 1) ^ 2, fun _ _ _ _ => 0, em, hem⟩, fun q hq D μ m hD hμ hm => ?_⟩
  have e0 : 0 < q.ε₀ := hq.e0.1
  have d1 : 1 ≤ q.Df := hq.Df.2
  have small : q.ε₀ * (4 * q.Df) ≤ 1 := by
    have l1 : q.Df ≤ q.Λ := (le_self_pow₀ d1 (by norm_num : (4 : ℕ) ≠ 0)).trans hq.Λ
    have l2 : q.Df ≤ q.Λ ^ 2 := l1.trans (le_self_pow₀ (d1.trans l1) two_ne_zero)
    have l3 : q.ε₀ ≤ Real.exp (-(4 * q.Df)) := hq.e0.2.1.trans (Real.exp_le_exp.2 (by linarith))
    have l4 : 4 * q.Df ≤ Real.exp (4 * q.Df) := by linarith [Real.add_one_le_exp (4 * q.Df)]
    calc q.ε₀ * (4 * q.Df) ≤ Real.exp (-(4 * q.Df)) * Real.exp (4 * q.Df) := mul_le_mul l3 l4 (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have e1 : q.ε₀ ≤ 1 := by nlinarith
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt q.ε₀ := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 e0
  have r2 : r ^ 2 = q.ε₀ := by rw [hr]; exact Real.sq_sqrt e0.le
  have r1 : r ≤ 1 := by nlinarith
  have hA : (2 * cm + 1) * r ≤ 1 := by
    have s1 : (2 * cm + 1) ^ 2 ≤ q.Df := hq.Df.1
    have : ((2 * cm + 1) * r) ^ 2 ≤ 1 := by rw [mul_pow, r2]; nlinarith
    have p : 0 ≤ (2 * cm + 1) * r := by positivity
    nlinarith
  have m1 : |μ| ≤ 2 * cm * q.ε₀ := by
    have : D ^ (-F.δμ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD (by have := hF.gpos; unfold FHG.Fix3.δμ; linarith)
    have := mul_le_mul_of_nonneg_left this (mul_pos c0 e0).le
    have k : |μ| ≤ cm * q.ε₀ + cm * q.ε₀ * D ^ (-F.δμ) := hμ
    linarith
  have m2 : |μ| ≤ 2 * cm * r := m1.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith))
  have ee : q.ε ≤ r ^ 2 := by
    rw [r2]
    refine hq.e.2.1.trans ?_
    have g0 := hF.gpos; have g1 := hF.glt
    have : 1 ≤ 4 * F.A := by
      unfold FHG.Fix3.A
      rw [← mul_div_assoc, le_div_iff₀ g0]; linarith
    calc q.ε₀ ^ (4 * F.A) ≤ q.ε₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge e0 e1 this
      _ = q.ε₀ := Real.rpow_one _
  have m3 : |μ| ≤ 1 := m2.trans (by nlinarith)
  refine ⟨m1.trans (mul_le_mul_of_nonneg_right (by linarith) e0.le), ?_, ?_⟩
  · have key := half_of_sub hC hK (fun x hx => h.near q.ε x hq.e.1 hq.e.2.2.2 hx) h.up h.half hm.1 r0 ee m2 hA
    show |2 * m - 1| ^ 2 ≤ _
    have e : |2 * m - 1| = 2 * |m - 1 / 2| := by rw [show 2 * m - 1 = 2 * (m - 1 / 2) by ring, abs_mul, abs_two]
    rw [e]
    have : (2 * |m - 1 / 2|) ^ 2 ≤ (2 * (B * r)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    refine this.trans ?_
    calc (2 * (B * r)) ^ 2 = 4 * B ^ 2 * q.ε₀ := by rw [← r2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) e0.le
  · show |2 * F.X.P₀.τ * FHG.pinf M q.ε μ - 2 * M.τ * gX 0| ≤ _
    rw [hτ, ← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < 2 * M.τ)]
    have n := abs_le.1 (h.near q.ε μ hq.e.1 hq.e.2.2.2 m3)
    have u := h.up μ m3
    have l := h.half μ m3
    have s : μ ^ 2 ≤ (2 * cm) ^ 2 * q.ε₀ := by
      calc μ ^ 2 = |μ| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * cm * r) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) m2 2
        _ = _ := by rw [mul_pow, r2]
    have s' := mul_le_mul_of_nonneg_left s hK
    have c' : C * q.ε ≤ C * q.ε₀ := mul_le_mul_of_nonneg_left (ee.trans_eq r2) hC
    have fin : |FHG.pinf M q.ε μ - gX 0| ≤ (C + cm + K * (2 * cm) ^ 2) * q.ε₀ := by
      have w : 0 ≤ K * ((2 * cm) ^ 2 * q.ε₀) := by positivity
      have ex : (C + cm + K * (2 * cm) ^ 2) * q.ε₀ = C * q.ε₀ + cm * q.ε₀ + K * ((2 * cm) ^ 2 * q.ε₀) := by ring
      have cp : 0 ≤ C * q.ε₀ := mul_nonneg hC e0.le
      have a' : |μ| ≤ 2 * (cm * q.ε₀) := by rw [← mul_assoc]; exact m1
      have a := abs_le.1 a'
      rw [ex, abs_le]; constructor <;> linarith only [n.1, n.2, u, l, a.1, a.2, s', c', w, cp]
    calc 2 * M.τ * |FHG.pinf M q.ε μ - gX 0| ≤ 2 * M.τ * ((C + cm + K * (2 * cm) ^ 2) * q.ε₀) := mul_le_mul_of_nonneg_left fin (by linarith)
      _ = 2 * M.τ * (C + cm + K * (2 * cm) ^ 2) * q.ε₀ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) e0.le
end FH.T
#print axioms FH.T.half_of_sub
#print axioms FH.T.stdN_of
