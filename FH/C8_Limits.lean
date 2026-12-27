/-
Uniformity in a run. A fixed shell mesh is eventually wide enough, every elementary flux request is small, and the exceptional set is arbitrarily small.
-/
import FH.C8_Apply
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
variable {Pal : Palette} {P₀ : Params} {A : PriorPreds} {ok : State → ℝ → Prop} {R : Run A P₀ c}
  {j : ℕ} {hk : 5 ≤ k} {v : V3_D} {M c₁ ε ω a C₅ Cξ : ℝ}


def tempo (R : Run A P₀ c) (n : ℕ) := aR (R.S n).P (R.D n)
def sideR (R : Run A P₀ c) (j n : ℕ) := dj (R.D n) j

theorem side_top (R : Run A P₀ c) (j : ℕ) : Tendsto (sideR R j) atTop atTop := by
  have divT : Tendsto (fun n => R.D n / 2 ^ j) atTop atTop :=
    R.top.atTop_div_const (by positivity)
  exact tendsto_atTop_mono (fun n => dj_lower (R.D n) j)
    (tendsto_atTop_add_const_right _ _ divT)

theorem tempo_pos (R : Run A P₀ c) (n : ℕ) : 0 < tempo R n := by
  have : 0 < R.D n := by linarith [R.one n]
  unfold tempo aR;positivity

theorem tempo_small (R : Run A P₀ c) : Tendsto (tempo R) atTop (𝓝 0) := by
  have hγ : 0 < P₀.γ := by
    rw [← (R.ok 0).same.γ];linarith [(R.ok 0).exp.θpos,(R.ok 0).exp.θγ]
  have e : tempo R = fun n => R.D n ^ (-P₀.γ) := by
    funext n;rw [tempo,aR,(R.ok n).same.γ]
  rw [e]
  exact R.Dneg hγ

theorem slew {f : Face → ℝ} (ha : 0 < a) (hv : Real.sqrt (V3_D.sq v) ≤ M) (he : ε ≤ 1)
    (hf : ∀ b, |f b - a * b.dot v| ≤ ε * a) (b : Face) : |f b| ≤ (M+1)*a := by
  have t := abs_add_le (f b - a * b.dot v) (a * b.dot v)
  rw [sub_add_cancel,abs_mul,abs_of_pos ha] at t
  nlinarith [hf b,(FH.abs_dot_le b v).trans hv]

structure Large (P : Params) (c : DConst) (Pal : Palette) (k : ℕ) (M c₁ a s : ℝ) : Prop where
  fine : 2 * P.B * (c.k₀ + 1) ≤ s / 2^k
  act : (M+1)*a * (2 * P.B)^2 ≤ 1
  exc : 112 * ((2:ℝ)^k + 1)^2 < c₁ * s^2
  dg : delta s ≤ Pal.gap

theorem large (R : Run A P₀ c) (j k : ℕ) (M : ℝ) (Pal : Palette) (hc : 0 < c₁) :
    ∀ᶠ n in atTop, Large (R.S n).P c Pal k M c₁ (tempo R n) (sideR R j n) := by
  have ds := side_top R j
  have df := ds.atTop_div_const (by positivity : 0 < (2:ℝ)^k)
  have ds2 := ds.atTop_mul_const hc
  have da := ((tempo_small R).const_mul (M+1)).mul_const ((2*(P₀.B:ℝ))^2)
  rw [mul_zero,zero_mul] at da
  filter_upwards [df.eventually_ge_atTop (2 * P₀.B * (c.k₀ + 1)),
    da.eventually_le_const one_pos, ds2.eventually_gt_atTop (112 * ((2:ℝ)^k + 1)^2),
    ds.eventually_ge_atTop 1,ds.eventually_ge_atTop (Pal.gap⁻¹)] with n h1 h2 h3 h4 h5
  constructor
  · rw [(R.ok n).same.B];exact h1
  · rw [(R.ok n).same.B];exact h2
  · refine h3.trans_le ?_
    nlinarith [mul_nonneg hc.le (show 0 ≤ sideR R j n ^ 2 - sideR R j n by nlinarith)]
  · have hs : 0 < sideR R j n := by linarith
    rw [delta,inv_le_comm₀ (by positivity) Pal.hgap]
    exact h5.trans (le_self_pow₀ h4 (by decide))

end FH.C8
#print axioms FH.C8.large
