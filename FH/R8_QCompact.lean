/-
FH.R8_QCompact. A pointwise compactness argument for the density comparison.
A fixed index has only pointwise eventual bounds. Convexity supplies the
local bounds needed to pass from rational tilts to real ones.
-/
import FH.R8_D2Full
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R8.Q
open FH

variable {f : ℕ → V3_D → ℝ}

def ECvx (f : ℕ → V3_D → ℝ) : Prop :=
  ∀ (x y : V3_D) (α β : ℝ), 0 < α → 0 < β → α + β = 1 →
    ∀ᶠ n in atTop, f n (fun i => α * x i + β * y i) ≤ α * f n x + β * f n y

def EUp (f : ℕ → V3_D → ℝ) : Prop := ∀ z, ∃ C : ℝ, ∀ᶠ n in atTop, f n z ≤ C

def ELo (f : ℕ → V3_D → ℝ) : Prop := ∀ z, ∃ C : ℝ, ∀ᶠ n in atTop, C ≤ f n z

lemma box_up (cv : ECvx f) (up : EUp f) (J : Finset (Fin 3)) (z : V3_D) :
    ∃ C : ℝ, ∀ w : V3_D, (∀ i, if i ∈ J then |w i - z i| ≤ 3 else w i = z i) →
      ∀ᶠ n in atTop, f n w ≤ C := by
  classical
  induction J using Finset.induction_on generalizing z with
  | empty =>
    obtain ⟨C, hC⟩ := up z
    exact ⟨C, fun w hw => by rw [show w = z from funext (fun i => by simpa using hw i)]; exact hC⟩
  | @insert i J hi ih =>
    let pt (v : V3_D) (t : ℝ) : V3_D := Function.update v i (z i + t)
    obtain ⟨A, ha⟩ := ih (pt z 4)
    obtain ⟨B, hb⟩ := ih (pt z (-4))
    refine ⟨max A B, fun w hw => ?_⟩
    have e (t : ℝ) : ∀ j, if j ∈ J then |pt w t j - pt z t j| ≤ 3 else pt w t j = pt z t j := by
      intro j
      by_cases h : j = i
      · subst j; simp [pt]
      · simpa [pt, h] using hw j
    have hi3 : |w i - z i| ≤ 3 := by simpa using hw i
    let α := (w i - z i + 4) / 8
    have a : 0 < α := by unfold α; linarith [(abs_le.1 hi3).1]
    have b : 0 < 1 - α := by unfold α; linarith [(abs_le.1 hi3).2]
    have ew : (fun j => α * pt w 4 j + (1-α) * pt w (-4) j) = w := by
      funext j
      by_cases h : j = i
      · subst j; simp only [pt, Function.update_self, α]; ring
      · simp only [pt, Function.update_of_ne h]; ring
    filter_upwards [cv (pt w 4) (pt w (-4)) α (1 - α) a b (by ring),
      ha _ (e 4), hb _ (e (-4))] with n hn h1 h2
    rw [ew] at hn
    have h1' := mul_le_mul_of_nonneg_left (h1.trans (le_max_left A B)) a.le
    have h2' := mul_le_mul_of_nonneg_left (h2.trans (le_max_right A B)) b.le
    linarith only [hn, h1', h2']

lemma box_bd (cv : ECvx f) (up : EUp f) (lo : ELo f) (z : V3_D) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ w : V3_D, (∀ i, |w i - z i| ≤ 3) →
      ∀ᶠ n in atTop, -K ≤ f n w ∧ f n w ≤ K := by
  obtain ⟨C, hC⟩ := box_up cv up Finset.univ z
  obtain ⟨L, hL⟩ := lo z
  let K := 1 + |C| + 2 * |L|
  refine ⟨K, by unfold K; linarith [abs_nonneg C, abs_nonneg L], fun w hw => ?_⟩
  let v : V3_D := fun i => 2 * z i - w i
  have eq : (fun i => (1/2 : ℝ) * w i + 1/2 * v i) = z := by funext i; unfold v; ring
  have hv : ∀ i, |v i - z i| ≤ 3 := by
    intro i
    rw [show v i - z i = -(w i - z i) by unfold v; ring, abs_neg]
    exact hw i
  filter_upwards [cv w v (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num),
    hC w (fun i => by simpa using hw i), hC v (fun i => by simpa using hv i), hL] with n hc h1 h2 hl
  rw [eq] at hc
  unfold K
  constructor <;> linarith [le_abs_self C, neg_le_abs L, abs_nonneg L]

set_option maxHeartbeats 1200000 in
/-- Dense-set extension, adapted from FHGR.dens to local bounds. -/
lemma dens_local (cv : ECvx f) (up : EUp f) (lo : ELo f)
    (hr : ∀ r : Fin 3 → ℚ, ∃ l, Tendsto (fun n => f n fun i => (r i : ℝ)) atTop (𝓝 l))
    (z : V3_D) : ∃ l, Tendsto (fun n => f n z) atTop (𝓝 l) := by
  obtain ⟨K, K1, bd⟩ := box_bd cv up lo z
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun e he => ?_)
  have K0 : 0 < K := by linarith
  set t := min (1 / 2) (e / (20 * K)) with ht
  have t0 : 0 < t := by positivity
  have t1 : t ≤ 1 / 2 := min_le_left _ _
  have t2 : 20 * K * t ≤ e := by have := min_le_right (1 / 2) (e / (20 * K)); rw [← ht, le_div_iff₀ (by positivity)] at this; linarith
  have hq : ∀ i, ∃ r : ℚ, |(r : ℝ) - z i| < t := fun i => by
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show z i - t < z i + t by linarith); exact ⟨r, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  choose r hr' using hq
  obtain ⟨l, hl⟩ := hr r
  set w1 : Fin 3 → ℝ := fun i => (z i - (1 - t) * r i) / t with hw1
  set w2 : Fin 3 → ℝ := fun i => (r i - (1 - t) * z i) / t with hw2
  have e1 : z = fun i => (1 - t) * (r i : ℝ) + t * w1 i := by funext i; simp only [hw1]; field_simp; ring
  have e2 : (fun i => (r i : ℝ)) = fun i => (1 - t) * z i + t * w2 i := by funext i; simp only [hw2]; field_simp; ring
  have b1 : ∀ᶠ n in atTop, -K ≤ f n w1 ∧ f n w1 ≤ K := bd w1 fun i => by
    have : w1 i - z i = (1 - t) * (z i - r i) / t := by simp only [hw1]; field_simp; ring
    rw [this, abs_div, abs_mul, abs_of_pos t0, abs_of_pos (show 0 < 1 - t by linarith), div_le_iff₀ t0, abs_sub_comm]
    nlinarith [hr' i, abs_nonneg ((r i : ℝ) - z i)]
  have b2 : ∀ᶠ n in atTop, -K ≤ f n w2 ∧ f n w2 ≤ K := bd w2 fun i => by
    have : w2 i - z i = (r i - z i) / t := by simp only [hw2]; field_simp; ring
    rw [this, abs_div, abs_of_pos t0, div_le_iff₀ t0]
    linarith [hr' i]

  have b3 := bd z (fun i => by simp)
  have b4 := bd (fun i => (r i : ℝ)) (fun i => (hr' i).le.trans (by linarith))
  have Kt : 0 < K * t := by positivity
  have c1 := cv (fun i => (r i : ℝ)) w1 (1 - t) t (by linarith) t0 (by ring)
  have c2 := cv z w2 (1 - t) t (by linarith) t0 (by ring)
  rw [← e1] at c1; rw [← e2] at c2
  have key : ∀ᶠ n in atTop, |f n z - l| ≤ 5 * (K * t) := by
    filter_upwards [c1, c2, b1, b2, b3, b4, Metric.tendsto_nhds.1 hl (K * t) Kt]
      with n h1 h2 h3 h4 h5 h6 h7
    rw [Real.dist_eq] at h7
    obtain ⟨h8,h9⟩ := abs_lt.1 h7
    have m1 := mul_le_mul_of_nonneg_left h3.2 t0.le
    have m2 := mul_le_mul_of_nonneg_left h4.2 t0.le
    have m3 := mul_le_mul_of_nonneg_left h5.1 t0.le
    have m4 := mul_le_mul_of_nonneg_left h6.1 t0.le
    exact abs_le.2 ⟨by linarith only [h2, h8, m2, m3, Kt],
      by linarith only [h1, h9, m1, m4, Kt]⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 key
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have a := abs_le.1 (hN n hn)
  have b := abs_le.1 (hN N le_rfl)
  exact abs_lt.2 ⟨by linarith [a.1,b.2], by linarith [a.2,b.1]⟩

/-- Diagonal extraction for all sufficiently large fixed ratios at once. -/
theorem extract {d : ℕ → ℕ → V3_D → ℝ} {J : ℕ} (cv : ∀ j ≥ J, ECvx (d j))
    (up : ∀ j ≥ J, EUp (d j)) (lo : ∀ j ≥ J, ELo (d j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : ℕ → V3_D → ℝ,
      ∀ j ≥ J, ∀ z, Tendsto (fun n => d j (φ n) z) atTop (𝓝 (u j z)) := by
  obtain ⟨L, φ, hφ, hL⟩ := CompactSpace.tendsto_subseq
    (fun n => fun i : ℕ × (Fin 3 → ℚ) => ((d i.1 n fun k => (i.2 k : ℝ)) : EReal))
  have ht := hφ.tendsto_atTop
  have ex (j : ℕ) (hj : J ≤ j) (z : V3_D) :
      ∃ u : ℝ, Tendsto (fun n => d j (φ n) z) atTop (𝓝 u) := by
    refine dens_local (f := d j ∘ φ) (fun x y α β a b hab => ht.eventually (cv j hj x y α β a b hab))
      (fun v => ?_) (fun v => ?_) (fun r => ?_) z
    · obtain ⟨C, hC⟩ := up j hj v
      exact ⟨C, ht.eventually hC⟩
    · obtain ⟨C, hC⟩ := lo j hj v
      exact ⟨C, ht.eventually hC⟩
    · let v := fun k => (r k : ℝ)
      obtain ⟨A, hA⟩ := up j hj v
      obtain ⟨B, hB⟩ := lo j hj v
      have lim : Tendsto (fun n => ((d j (φ n) v : ℝ) : EReal)) atTop (𝓝 (L (j, r))) :=
        (tendsto_pi_nhds.1 hL) (j, r)
      have h1 : L (j, r) ≤ (A : EReal) := le_of_tendsto lim
        (ht.eventually (hA.mono fun _ h => EReal.coe_le_coe_iff.2 h))
      have h2 : (B : EReal) ≤ L (j, r) := ge_of_tendsto lim
        (ht.eventually (hB.mono fun _ h => EReal.coe_le_coe_iff.2 h))
      refine ⟨(L (j, r)).toReal, ?_⟩
      have h := (EReal.tendsto_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) h1)
        (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h2)).comp lim
      simpa [Function.comp_def, v] using h
  choose! u hu using ex
  exact ⟨φ, hφ, u, hu⟩

end FH.R8.Q
#print axioms FH.R8.Q.extract
