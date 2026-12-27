/- Surface and exponent controls for arbitrary S-prior runs. -/
import FH.R8_QRect
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J8
open FH FH.DR FH.T.U FH.R8 FH.R8.Q
variable {P₀ : Params} {c : DConst} {A : PriorPreds}
    {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ}

lemma dom0 (s0 : 0 < P₀.σ) (g1 : 50 * P₀.σ < 1 - 2 * P₀.γ)
    (K : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ R : ℝ in atTop,
    K * R ^ (2 + P₀.σ) ≤ b * ((R ^ (-P₀.γ)) ^ 2 * R ^ 3) := by
  filter_upwards [(tendsto_rpow_atTop (show 0 < 1 - 2 * P₀.γ - P₀.σ by linarith)).eventually_ge_atTop (K / b), eventually_gt_atTop 0] with R h1 h2
  rw [div_le_iff₀ hb] at h1
  have e : (R ^ (-P₀.γ)) ^ 2 * R ^ 3 = R ^ (1 - 2 * P₀.γ - P₀.σ) * R ^ (2 + P₀.σ) := by
    rw [← Real.rpow_natCast (R ^ (-P₀.γ)), ← Real.rpow_natCast R, ← Real.rpow_mul h2.le, ← Real.rpow_add h2, ← Real.rpow_add h2]; congr 1; push_cast; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ R ^ (2 + P₀.σ) by positivity)]

lemma dom (s0 : 0 < P₀.σ) (g1 : 50 * P₀.σ < 1 - 2 * P₀.γ)
    (j : ℕ) (K : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ R : ℝ in atTop,
    K * R ^ (2 + P₀.σ) ≤ b * ((R ^ (-P₀.γ)) ^ 2 * (side R j) ^ 3) := by
  filter_upwards [dom0 s0 g1 K (b := b / (2 ^ (j + 1)) ^ 3) (by positivity),
    FHGR.DN_low j, eventually_gt_atTop 0] with R h1 h2 h3
  rw [DN_eq] at h2
  refine h1.trans ?_
  calc b / (2 ^ (j + 1)) ^ 3 * ((R ^ (-P₀.γ)) ^ 2 * R ^ 3) =
      b * ((R ^ (-P₀.γ)) ^ 2 * (R / 2 ^ (j + 1)) ^ 3) := by field_simp
    _ ≤ _ := by gcongr

variable (R : Run A P₀ c)

include R in
lemma exps : 0 < P₀.γ ∧ P₀.γ < 1/2 ∧ 0 < P₀.σ ∧ 50 * P₀.σ < 1 - 2 * P₀.γ := by
  rw [← (R.ok 0).same.γ, ← (R.ok 0).same.σ]
  have e := (R.ok 0).exp
  exact ⟨e.θpos.trans e.θγ, e.γhalf, e.σpos, e.s1⟩

lemma side_est (j : ℕ) (z : V3_D) (K : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, 1 ≤ dIdx (R.D n) j ∧ side (R.D n) j ≤ R.D n ∧
      K * (side (R.D n) j) ^ 2 ≤ ε * (aR (R.S n).P (R.D n) ^ 2 * (side (R.D n) j) ^ 3) ∧
      n3 (aR (R.S n).P (R.D n) • z) ≤ 1 := by
  have hg := exps R
  filter_upwards [R.top.eventually (side_ev (K := K) hg.2.1 he j z hg.1)] with n hn
  unfold aR
  rw [(R.ok n).same.γ]
  exact hn.2

lemma scale (z : V3_D) (j : ℕ) :
    ∀ᶠ n in atTop, ∃ i : ℕ, (F8.mesh i : ℝ) ≤ side (R.D n) j / 2 ∧
      (F8.mesh i : ℝ) ≤ (1 - c.cgap) * R.D n ∧
      n3 (aR (R.S n).P (R.D n) • z) ≤ DT.rad (R.S n).P (F8.mesh i) ∧
      (F8.mesh i : ℝ)^(R.S n).P.σ / (F8.mesh i : ℝ) ≤ (1 + 4 * n3 z ^ 2) * (aR (R.S n).P (R.D n))^2 := by
  have hg := exps R
  have h0 := mesh_pos 0
  have h1 : 0 < (F8.mesh 0 : ℝ) ^ (-(P₀.γ + P₀.δ)) := by positivity
  filter_upwards [R.top.eventually (dom hg.2.2.1 hg.2.2.2 j 16 one_pos),
    R.top.eventually ((side_top j).eventually_ge_atTop (8 * F8.mesh 0)),
    R.top.eventually ((tilt_zero hg.1 z).eventually (ge_mem_nhds h1))] with n hn hi hw
  have t := R.ok n
  have hd : 0 ≤ R.D n := zero_le_one.trans (R.one n)
  have hs : side (R.D n) j ≤ R.D n := by rw [← DN_eq]; exact FHGR.DN_leR hd j
  have hh : 4 * (F8.mesh 0 : ℝ) ≤ side (R.D n) j / 2 := by
    change 8 * (F8.mesh 0 : ℝ) ≤ side (R.D n) j at hi
    linarith
  have hl : n3 (aR (R.S n).P (R.D n) • z) ≤
      (F8.mesh 0 : ℝ) ^ (-((R.S n).P.γ + (R.S n).P.δ)) := by
    unfold aR Params.δ
    rw [t.same.γ, t.same.σ]
    exact hw
  have hc : 16 * (R.D n) ^ (2 + (R.S n).P.σ) ≤
      (aR (R.S n).P (R.D n)) ^ 2 * side (R.D n) j ^ 3 := by
    unfold aR
    rw [t.same.σ, t.same.γ]
    rw [one_mul] at hn
    exact hn
  obtain ⟨i, hw, hb, ha⟩ := select_scale t.exp z j hs hh hl hc
  have pi := mesh_pos i
  exact ⟨i, by linarith, by linarith [mul_le_mul_of_nonneg_right t.d1.gap.2 hd], hb, ha⟩

end FH.J8
#print axioms FH.J8.scale
