/-
Uniform along a run at every fixed macroscopic level. The logarithmic discrepancy is absorbed by any prescribed positive tolerance.
-/
import FH.C8_Envelope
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
  {j : ℕ} {hk : 5 ≤ k} {v : V3_D} {M c₁ ε ω a C₅ Cξ κ B r s D : ℝ}


theorem scale_compare (hs : (b₀:ℝ) ≤ dj D j) (hd : 0 < D) (hb : (b₀:ℝ) ≤ D / 2^j) (k : ℕ) :
    dj D j ≤ D ∧ D ≤ ((2:ℝ)*2^j*2^k) * (dj D j/2^k) := by
  refine ⟨(dj_le hb).1.trans (div_le_self hd.le (one_le_pow₀ (by norm_num))),?_⟩
  have ht : D / 2^j ≤ 2 * dj D j := by linarith [dj_lower D j]
  rw [div_le_iff₀ (by positivity)] at ht
  exact ht.trans_eq (by field_simp)

theorem envelope (R : Run A P₀ c) (j k : ℕ) (he : 0 < ε) (κ B : ℝ) :
    ∀ᶠ n in atTop, ∀ J : ℕ, (2:ℝ)^J ≤ sideR R j n →
        shellErr J κ B ≤ ε * tempo R n * (sideR R j n / 2^k) / 8 := by
  have hγ : P₀.γ < 1 := by
    rw [← (R.ok 0).same.γ];linarith [(R.ok 0).exp.γhalf]
  let T : ℝ := 2 * 2^j * 2^k
  have hp : 0 < T := by unfold T;positivity
  have h := FH.log_small hγ R (256/Real.log 2) (over κ B)
    (show 0 < ε/(8*T) by positivity)
  have ds := R.top.atTop_div_const (by positivity : 0 < (2:ℝ)^j)
  filter_upwards [h,ds.eventually_ge_atTop b₀,(side_top R j).eventually_ge_atTop b₀]
    with n h1 h2 h3
  intro J hJ
  have r0 : 0 < R.D n := by linarith [R.one n]
  have hr := scale_compare (j:=j) (D:=R.D n) h3 r0 h2 k
  have h4 : tempo R n = R.D n ^ (-P₀.γ) := by rw [tempo,aR,(R.ok n).same.γ]
  rw [← h4] at h1
  refine ((count_log (κ:=κ) (B:=B) (hJ.trans hr.1)).trans h1).trans ?_
  have hp' := tempo_pos R n
  calc
    _ ≤ ε/(8*T) * (tempo R n * (T * (sideR R j n / 2^k))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr.2 hp'.le) (by positivity)
    _ = _ := by field_simp

theorem deep (R : Run A P₀ c) (j k : ℕ) :
    ∀ᶠ n in atTop, 3 * sideR R j n ^ (R.S n).P.ζ ≤ sideR R j n / 2^k := by
  have hz : 0 < 1 - P₀.ζ := by
    rw [← (R.ok 0).same.ζ]
    exact sub_pos.mpr (R.ok 0).exp.ζlt
  have hs := side_top R j
  have h := (tendsto_rpow_atTop hz).comp hs
  filter_upwards [hs.eventually_gt_atTop 0,h.eventually_ge_atTop (3*2^k)] with n h0 h1
  change 3*2^k ≤ sideR R j n ^ (1-P₀.ζ) at h1
  rw [Real.rpow_sub h0,Real.rpow_one,le_div_iff₀ (by positivity)] at h1
  rw [(R.ok n).same.ζ,le_div_iff₀ (by positivity)]
  linarith
end FH.C8
#print axioms FH.C8.envelope
#print axioms FH.C8.deep

