/-
FH.W_B13: the field `b13` (`FH.U.Need_B_13`: no failure of F at `D` in the range `H < c_* D^{ξ₁}`, Range I of Theorem F.22) from the POINTWISE Theorem B.13 `B13F`.
Checked: the hypotheses of B.13 can be supplied there. `H < c_*D^{ξ₁} = (D/(4K²+8))^{ξ₁}` and `r ≥ D/(2K²)` give `H ≤ r^{ξ₁}`; `|b| ≤ D^{-γ} ≤ 1`; the depth `dD ≥ 1.3r + 17`
because `Kr ≤ D`, `K ≥ 8/d`; `Λ ≥ D_f⁴ ≥ Λ₀`.
`B13F` is Theorem B.13, last inequality of its conclusion, in the types of Part F. It is NOT an instance of `FH.BR.B_13R`: the graphs of Part F (`FH.U.GraphOk`) form a wider class
(ends within `1+η/2` of the original ones, no record which ends are stations), and the kernel `Zo` of Part F shows no cap markers to `Φ`. No axioms, no `sorry`.
-/
import FH.U_F22
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.U.W
open FH

/-- RESULT: Theorem B.13 (l. 879), admitted walls with the caps of `G`. Non-vacuity: `Admitted` fixes distinct clock times (test 3), `added = []` and the feet; `GraphOk.dist` separates the nodes -/
def B13F (rk : RankRule) (X : Fixd) : Prop := ∃ Λ₀ D₀ : ℝ, ∀ P : Params, SameP X.P₀ P → 0 ≤ P.ε₀ → P.ε₀ ≤ 1 → |P.μ| ≤ X.Cst * P.ε₀ →
  ∀ (Q : Box) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ) (Φ : MPot) (lam : Record) (ext : ExtM) (G : Graph) (Fl : List Flag) (Λ r₀ : ℝ) (e : Flag),
    PotOkM P.ε₀ Φ → Q.IsCube → D₀ ≤ Q.s → H ≠ 0 → Q.s / (2 * P.K ^ 2) ≤ e.r → H ≤ er (e.r ^ P.ξ₁) → B9 P Q.s H Hact → n3 b ≤ 1 →
    Admitted P H Q lam → lam.caps.Perm (capsOf rk Q G) → ExtOk ext Q lam → GraphOk Q G → CapBase G → Λ₀ ≤ Λ → 1 ≤ r₀ → (∀ i, Λ - Q.s ^ (-P.δ) ≤ (G.edge i).charge) →
    FlagsOk P r₀ Q.s Q Fl → ∑' ph, e.law ph = 1 → Q.deep e.x (1.3 * e.r + 17) →
    Zw rk P (gOf Hact) b Φ ext Q lam G H Fl (fun fl => e.prob rk P H ⟨Q, lam, G, fl, false⟩) ≤
      er (Real.exp (-(Q.s ^ (-P.δ) * TT P H Q.s))) * Zo P (gOf Hact) b Φ ext Q lam

theorem deep_mono {Q : Box} {x : V3} {a a' : ℝ} (h : a ≤ a') (hd : Q.deep x a') : Q.deep x a :=
  fun y hy => hd ⟨hy.1.trans h, hy.2.1.trans h, hy.2.2.trans h⟩

theorem need_B13 {rk : RankRule} {X : Fixd} (hX : FixOk X) (h : B13F rk X) : Need_B_13 rk X := by
  obtain ⟨Λ₀, D₀, h⟩ := h
  refine ⟨max 1 Λ₀, fun c hc hr => ?_⟩
  have d0 := hX.dd.1
  have K0 : (256 : ℝ) ≤ X.P₀.K := by exact_mod_cast hX.kk.2.1
  filter_upwards [hc.old.top.eventually_ge_atTop (max (max D₀ 1) (17 * 2 / X.d))] with n hD w e hf
  simp only [max_le_iff] at hD
  obtain ⟨⟨D1, D2⟩, D3⟩ := hD
  have p := (hc.pri n).old
  have sm := p.same
  have Kk : (c n).P.K = X.P₀.K := sm.2.2.2.2.2.2.2.2.2
  have ε1 : (c n).P.ε₀ ≤ 1 := p.par.2.2.2.2.1.trans (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (c n).Λ]))
  have Dp : 0 < (c n).D := by linarith
  have hs := hf.cube.2
  have hx := hf.extra
  have KR : (256 : ℝ) ≤ (c n).P.K := by rw [Kk]; exact K0
  obtain ⟨x1, x2, x3, x4, x5⟩ := hx
  have r2 : (c n).D / (2 * (c n).P.K ^ 2) ≤ e.r := by rw [div_le_iff₀ (by positivity)]; linarith
  have rp : 0 < e.r := lt_of_lt_of_le (by positivity) r2
  have ξe : (c n).P.ξ₁ = X.P₀.ξ₁ := by unfold Params.ξ₁; simp only [sm.2.1, sm.2.2.1, sm.2.2.2.1, sm.2.2.2.2.1, sm.2.2.2.2.2.1]
  have ξ0 : 0 < (c n).P.ξ₁ := by rw [ξe]; exact FH.ξ_pos hX
  have γ0 : 0 < (c n).P.γ := by rw [sm.2.1]; linarith [hX.g12.2.2, hX.g11.1, hX.g11.2.2.2.2.1]
  have Hr : (c n).H ≤ er (e.r ^ (c n).P.ξ₁) := by
    refine (not_le.1 (hr n)).le.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold cstar
    rw [Real.rpow_neg (by positivity), inv_mul_eq_div, ← Real.div_rpow Dp.le (by positivity)]
    refine Real.rpow_le_rpow (by positivity) (le_trans ?_ r2) ξ0.le
    exact div_le_div_of_nonneg_left Dp.le (by positivity) (by nlinarith)
  have dp : 1.3 * e.r + 17 ≤ X.d * (c n).D := by
    have k8 : 8 / X.d ≤ (c n).P.K := by rw [Kk]; exact hX.kk.2.2
    rw [div_le_iff₀ d0] at k8
    have a : 8 * e.r ≤ X.d * (c n).D := by
      calc 8 * e.r ≤ ((c n).P.K * X.d) * e.r := mul_le_mul_of_nonneg_right k8 rp.le
        _ = X.d * ((c n).P.K * e.r) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left x4 d0.le
    rw [div_le_iff₀ d0] at D3
    linarith
  have bb : n3 w.b ≤ 1 := (hf.fld.trans (min_le_left _ _)).trans (Real.rpow_le_one_of_one_le_of_nonpos D2 (by linarith))
  have Λ1 : max 1 Λ₀ ≤ (c n).Λ := by
    have a := (hc.pri n).df
    have b := p.par.2.1
    have c1 := p.par.1
    have : (c n).Df ≤ (c n).Df ^ 4 := by
      calc (c n).Df = (c n).Df ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ c1 (by norm_num)
    linarith
  have r1 : 1 ≤ (c n).r₀ := (Real.one_le_exp (by positivity)).trans p.par.2.2.1
  have key := h (c n).P sm p.par.2.2.2.1 ε1 p.std.1 w.Q (c n).H (c n).Hact w.b (c n).Φ w.wall w.ext w.G w.Fl (c n).Λ (c n).r₀ e p.c11 hf.cube.1 (by rw [hs]; exact D1) (hc.old.pos n)
    (by rw [hs]; exact r2) Hr (by rw [hs]; exact hc.old.rate n) bb hf.adm.2.1 hf.adm.2.2 hf.ext hf.graph.1 hf.graph.2 ((le_max_right _ _).trans Λ1) r1 (by rw [hs]; exact hf.ch) (by rw [hs]; exact hf.flags)
    x1 (deep_mono dp x2)
  rw [hs] at key
  refine absurd hf.big (not_lt.2 (le_trans (le_of_eq ?_) key))
  unfold Wit.mass
  congr 1
  funext fl
  rw [mul_one, hf.ev fl]; rfl
#print axioms need_B13
end FH.U.W
