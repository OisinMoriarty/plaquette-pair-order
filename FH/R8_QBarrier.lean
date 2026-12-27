/-
FH.R8_QBarrier. From a one-sided rectangular cut inequality to equality
of the limiting densities. The lower bound is only used with a fixed
upper test U on the aligned subboxes, never as a finite-volume equality.
-/
import FH.R8_QCompact
open MeasureTheory Filter Topology
noncomputable section
namespace FH.R8.Q
open FH

variable {d : ℕ → ℕ → V3_D → ℝ} {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ}

def frac (k : ℕ) : ℝ := 9 / (2:ℝ)^k

lemma frac_small {k : ℕ} (hk : 5 ≤ k) : frac k ≤ 1 / 2 := by
  have h : (2:ℝ)^5 ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
  unfold frac
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma frac_limit : Tendsto frac atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

def Upper (d : ℕ → ℕ → V3_D → ℝ) (g : ℕ → V3_D → ℝ) : Prop :=
  ∀ j ≥ 1, ∀ z, ∀ ε > 0, ∀ᶠ n in atTop, d j n z ≤ g j z + ε

def Barrier (d : ℕ → ℕ → V3_D → ℝ) (g : ℕ → V3_D → ℝ) : Prop :=
  ∀ j ≥ 1, ∀ z, ∃ B ≥ 0, ∀ k ≥ 5, ∀ U : ℝ, U + (B + |U|) * frac k < g j z →
    ∀ᶠ n in atTop, U < d (j+k) n z

lemma Barrier.lo (h : Barrier d g) (j : ℕ) (hj : 6 ≤ j) : ELo (d j) := by
  intro z
  obtain ⟨B, hB, hb⟩ := h 1 le_rfl z
  let U := -(B + 2 * |g 1 z| + 1)
  have un : U ≤ 0 := by unfold U; linarith [abs_nonneg (g 1 z)]
  have u : U + (B + |U|) * frac (j-1) < g 1 z := by
    have a := mul_le_mul_of_nonneg_left (frac_small (show 5 ≤ j - 1 by omega))
      (show 0 ≤ B + |U| by positivity)
    rw [abs_of_nonpos un] at a ⊢
    unfold U at a ⊢
    linarith [neg_le_abs (g 1 z)]
  have b := hb (j-1) (by omega) U u
  rw [show 1 + (j - 1) = j by omega] at b
  exact ⟨U, b.mono fun _ h' => h'.le⟩

theorem common_limit (cv : ∀ j ≥ 6, ECvx (d j))
    (up : Upper d g) (h : Barrier d g) (lim : ∀ z, Tendsto (fun j => g j z) atTop (𝓝 (q z))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : ℕ → V3_D → ℝ,
      (∀ j ≥ 6, ∀ z, Tendsto (fun n => d j (φ n) z) atTop (𝓝 (u j z))) ∧
      ∀ z, Tendsto (fun j => u j z) atTop (𝓝 (q z)) := by
  obtain ⟨φ, hφ, u, hu⟩ := extract cv
    (fun j hj z => ⟨_, up j (by omega) z 1 one_pos⟩) h.lo
  have a := hφ.tendsto_atTop
  refine ⟨φ, hφ, u, hu, fun z => tendsto_order.2 ⟨fun x hx => ?_, fun y hy => ?_⟩⟩
  · obtain ⟨U, hxU, hU⟩ := exists_between hx
    obtain ⟨j, hj, hj'⟩ := ((eventually_ge_atTop (1:ℕ)).and ((lim z).eventually (lt_mem_nhds hU))).exists
    obtain ⟨B, -, hb⟩ := h j hj z
    have t : Tendsto (fun k => U + (B + |U|) * frac k) atTop (𝓝 U) := by
      simpa using (frac_limit.const_mul (B + |U|)).const_add U
    obtain ⟨K, hK⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds (show U < g j z from hj')))
    filter_upwards [eventually_ge_atTop (j + K + 6)] with i hi
    have lower := hb (i-j) (by omega) U (hK _ (by omega))
    rw [show j + (i-j) = i by omega] at lower
    exact hxU.trans_le (ge_of_tendsto (hu i (by omega) z) (a.eventually (lower.mono fun _ h' => h'.le)))
  · obtain ⟨v, hv, hv'⟩ := exists_between hy
    filter_upwards [(lim z).eventually (gt_mem_nhds hv), eventually_ge_atTop 6] with j hj h6
    have b := le_of_tendsto (hu j h6 z) (a.eventually (up j (by omega) z _ (half_pos (sub_pos.2 hv'))))
    change g j z < v at hj
    linarith

end FH.R8.Q
#print axioms FH.R8.Q.common_limit
