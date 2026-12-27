/-
FH.ER_E3: **Lemma E.3 (exposed slopes) holds** (`E_3_holds`), line 1436 of `../the working text.md`. Rademacher's theorem, Fubini and the integration
along lines of the text are not used: points of differentiability of a convex function are dense because a paraboloid touches it from above
(`touch`), and for a point of differentiability `x` near `b + te` the subgradient inequality at `x`, evaluated at `b`, gives the bound that
the text obtains by integration.
-/
import FH.E_Conv
import FH.ER_Cara
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE

/-! ## Topology of `nE` -/
theorem sq_cont : Continuous sq := by unfold sq; fun_prop
theorem nE_cont : Continuous nE := Real.continuous_sqrt.comp sq_cont
theorem dot_cont : Continuous fun p : V × V => dot p.1 p.2 := by unfold dot; fun_prop
theorem dot_lim (e : V) {g : ℕ → V} {w : V} (h : Tendsto g atTop (𝓝 w)) : Tendsto (fun n => dot e (g n)) atTop (𝓝 (dot e w)) := by
  have : Continuous fun x : V => dot e x := by unfold dot; fun_prop
  exact (this.tendsto w).comp h
theorem norm_le_nE (v : V) : ‖v‖ ≤ nE v := by
  refine (pi_norm_le_iff_of_nonneg (nE_nn v)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
theorem sq_le_norm (v : V) : sq v ≤ 3 * ‖v‖ ^ 2 := by
  have h : ∀ i, v i ^ 2 ≤ ‖v‖ ^ 2 := fun i => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v i) 2
  simp only [sq, Fin.sum_univ_three]; linarith [h 0, h 1, h 2]
theorem nE_neg (v : V) : nE (-v) = nE v := by
  have : -v = (-1 : ℝ) • v := by simp
  rw [this, nE_smul]; norm_num
theorem nE_sub_comm (v w : V) : nE (v - w) = nE (w - v) := by rw [← nE_neg, neg_sub]
theorem dot_comm (v w : V) : dot v w = dot w v := Finset.sum_congr rfl fun _ _ => mul_comm _ _
theorem dot_sub_left (v w z : V) : dot (v - w) z = dot v z - dot w z := by rw [dot_comm, dot_sub, dot_comm z, dot_comm z]
theorem dot_neg (v w : V) : dot v (-w) = -dot v w := by simp [dot]
theorem sq_add (v w : V) : sq (v + w) = sq v + 2 * dot v w + sq w := by
  simp only [sq, dot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem sq_neg' (v : V) : sq (-v) = sq v := by simp [sq]
theorem sq_pos' {v : V} (h : v ≠ 0) : 0 < sq v := by
  refine lt_of_le_of_ne (sq_nn v) fun h0 => h (sq_eq_zero' ?_)
  rw [nE, ← h0, Real.sqrt_zero]
theorem ball_compact (x : V) (r : ℝ) : IsCompact {y : V | nE (y - x) ≤ r} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (nE_cont.comp (continuous_id.sub continuous_const)) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := x) (r := r)).subset fun y hy => ?_
  rw [Metric.mem_closedBall, dist_eq_norm]; exact (norm_le_nE _).trans hy
/-- a sequence with `nE v_n ≤ R` has a convergent subsequence -/
theorem bdd_subseq {v : ℕ → V} {R : ℝ} (h : ∀ n, nE (v n) ≤ R) : ∃ w, ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (v ∘ s) atTop (𝓝 w) := by
  obtain ⟨w, _, s, hs, ht⟩ := (ball_compact 0 R).tendsto_subseq (x := v) fun n => by simpa using h n
  exact ⟨w, s, hs, ht⟩
theorem tendsto_of_nE {v : ℕ → V} {w : V} (h : Tendsto (fun n => nE (v n - w)) atTop (𝓝 0)) : Tendsto v atTop (𝓝 w) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun _ => norm_le_nE _) h)

/-! ## Differentiability -/
/-- `h ↦ v·h` as a continuous linear map -/
def dotL (v : V) : V →L[ℝ] ℝ := ∑ i, v i • ContinuousLinearMap.proj i
theorem dotL_apply (v h : V) : dotL v h = dot v h := by simp [dotL, dot, ContinuousLinearMap.sum_apply]
theorem GradAt.hasFDerivAt {q b v} (h : GradAt q b v) : HasFDerivAt q (dotL v) b := by
  have h1 := h.1.hasFDerivAt
  have : fderiv ℝ q b = dotL v := by
    ext z
    rw [dotL_apply]
    conv_lhs => rw [← Finset.univ_sum_single z, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (z i) : V) = z i • (Pi.single i (1 : ℝ) : V) := by
      funext j; by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    rw [this, map_smul, h.2 i, smul_eq_mul, mul_comm]
  rwa [this] at h1
theorem gradAt_of {q b v} (h : HasFDerivAt q (dotL v) b) : GradAt q b v :=
  ⟨h.differentiableAt, fun i => by rw [h.fderiv, dotL_apply, dot_comm, dot_single, one_mul]⟩

section
variable {q : V → ℝ} {cq Cq : ℝ} (h : E1 q cq Cq)
include h
theorem E1.cont : Continuous q := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : Tendsto (fun p' => 4 * Cq * max (nE p') (nE p) * nE (p' - p)) (𝓝 p) (𝓝 0) := by
    have : Continuous fun p' => 4 * Cq * max (nE p') (nE p) * nE (p' - p) :=
      (continuous_const.mul (nE_cont.max continuous_const)).mul (nE_cont.comp (continuous_id.sub continuous_const))
    have h2 := this.tendsto p
    simpa [nE_zero] using h2
  exact squeeze_zero (fun _ => norm_nonneg _) (fun p' => lip_two h p' p) h1
theorem E1.nn (z : V) : 0 ≤ q z := (mul_nonneg h.pos.le (sq_nn _)).trans (h.lo z)
/-- a gradient is a subgradient -/
theorem GradAt.sub {b v : V} (hg : GradAt q b v) : Sub q b v := by
  intro z
  have h1 : HasDerivAt (fun t : ℝ => q (b + t • (z - b))) (dot v (z - b)) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => b + t • (z - b)) (z - b) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (z - b)).const_add b
    have h3 : HasFDerivAt q (dotL v) (b + (0:ℝ) • (z - b)) := by simpa using hg.hasFDerivAt
    have := h3.comp_hasDerivAt (0:ℝ) h2
    rwa [dotL_apply] at this
  have h4 := h1.tendsto_slope_zero_right
  have h5 : dot v (z - b) ≤ q z - q b := by
    refine le_of_tendsto h4 ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have h6 := h.conv.2 (Set.mem_univ b) (Set.mem_univ z) (sub_nonneg.2 ht.2) ht.1.le (by ring)
    have e : (1 - t) • b + t • z = b + (0 + t) • (z - b) := by funext i; simp; ring
    rw [e] at h6
    simp only [smul_eq_mul, zero_smul, add_zero] at h6 ⊢
    rw [inv_mul_le_iff₀ ht.1]; linarith
  linarith
/-- a paraboloid touching from above gives differentiability -/
theorem touch {x g : V} {N r : ℝ} (hr : 0 < r) (ht : ∀ z, nE z < r → q (x + z) ≤ q x + dot g z + N * sq z) : GradAt q x g := by
  refine gradAt_of (hasFDerivAt_iff_isLittleO_nhds_zero.2 ?_)
  have h1 : (fun z : V => q (x + z) - q x - dotL g z) =O[𝓝 0] fun z => ‖z‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (3 * |N|) ?_
    have hev : ∀ᶠ z : V in 𝓝 0, nE z < r := nE_cont.continuousAt.eventually_lt continuousAt_const (by rw [nE_zero]; exact hr)
    filter_upwards [hev] with z hz
    have h2 := ht z hz
    have h3 := ht (-z) (by rwa [nE_neg])
    rw [dot_neg, sq_neg'] at h3
    have h4 := h.conv.2 (Set.mem_univ (x + z)) (Set.mem_univ (x + -z)) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have e : (1 / 2 : ℝ) • (x + z) + (1 / 2 : ℝ) • (x + -z) = x := by funext i; simp; ring
    rw [e] at h4; simp only [smul_eq_mul] at h4
    have h5 := sq_le_norm z
    have h6 : N * sq z ≤ |N| * (3 * ‖z‖ ^ 2) := by
      refine (mul_le_mul_of_nonneg_right (le_abs_self N) (sq_nn z)).trans (mul_le_mul_of_nonneg_left h5 (abs_nonneg _))
    rw [dotL_apply, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ 2), abs_le]
    constructor <;> nlinarith
  exact h1.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)
/-- points of differentiability are dense -/
theorem dense_grad (x₀ : V) {δ : ℝ} (hδ : 0 < δ) : ∃ x g, nE (x - x₀) < δ ∧ GradAt q x g := by
  have hC := h.Cpos
  set N := (Cq * (nE x₀ + δ) ^ 2 + 1) / δ ^ 2 with hN
  have hf : Continuous fun x => q x - N * sq (x - x₀) := h.cont.sub (continuous_const.mul (sq_cont.comp (continuous_id.sub continuous_const)))
  obtain ⟨x, hx, hmax⟩ := (ball_compact x₀ δ).exists_isMaxOn ⟨x₀, by simp [nE_zero, hδ.le]⟩ hf.continuousOn
  have h1 : q x₀ ≤ q x - N * sq (x - x₀) := by
    have := hmax (show x₀ ∈ {y : V | nE (y - x₀) ≤ δ} by simp [nE_zero, hδ.le])
    simpa [sq_zero'] using this
  have hlt : nE (x - x₀) < δ := by
    refine lt_of_le_of_ne hx fun heq => ?_
    have h2 : sq (x - x₀) = δ ^ 2 := by rw [← nE_sq, heq]
    have h3 : N * sq (x - x₀) = Cq * (nE x₀ + δ) ^ 2 + 1 := by rw [h2, hN]; field_simp
    have h4 := h.hi x
    have h5 : nE x ≤ nE x₀ + δ := by
      have : x = x₀ + (x - x₀) := by simp
      rw [this]; exact (nE_add _ _).trans (by rw [heq])
    have h6 : sq x ≤ (nE x₀ + δ) ^ 2 := by rw [← nE_sq]; exact pow_le_pow_left₀ (nE_nn _) h5 2
    have h7 := h.nn x₀
    nlinarith
  refine ⟨x, (2 * N) • (x - x₀), hlt, touch h (N := N) (sub_pos.2 hlt) fun z hz => ?_⟩
  have h2 : x + z ∈ {y : V | nE (y - x₀) ≤ δ} := by
    have : x + z - x₀ = (x - x₀) + z := by abel
    rw [Set.mem_setOf_eq, this]; exact (nE_add _ _).trans (by linarith)
  have h3 : q (x + z) - N * sq (x + z - x₀) ≤ q x - N * sq (x - x₀) := hmax h2
  have e : x + z - x₀ = (x - x₀) + z := by abel
  rw [e, sq_add] at h3
  rw [dot_smul_left]; linarith
omit h in
theorem Sub.lim (hq : Continuous q) {bn vn : ℕ → V} {b v : V} (hs : ∀ n, Sub q (bn n) (vn n)) (hb : Tendsto bn atTop (𝓝 b)) (hv : Tendsto vn atTop (𝓝 v)) :
    Sub q b v := by
  intro z
  have h1 : Tendsto (fun n => q (bn n) + dot (vn n) (z - bn n)) atTop (𝓝 (q b + dot v (z - b))) :=
    ((hq.tendsto b).comp hb).add ((dot_cont.tendsto (v, z - b)).comp (hv.prodMk_nhds (tendsto_const_nhds.sub hb)))
  exact le_of_tendsto' h1 fun n => hs n z
theorem slim_sub {b v : V} (hv : v ∈ Slim q b) : Sub q b v := by
  obtain ⟨bn, vn, h1, h2, h3⟩ := hv
  exact Sub.lim h.cont (fun n => (h1 n).sub h) h2 h3
theorem slim_bd {b v : V} (hv : v ∈ Slim q b) : nE v ≤ 4 * Cq * nE b := (sub_bounds h (slim_sub h hv)).2.2
/-- gradients at points tending to `b` have a subsequence tending to a point of `S(b)` -/
theorem slim_cluster {b : V} {bn vn : ℕ → V} (h1 : ∀ n, GradAt q (bn n) (vn n)) (h2 : Tendsto bn atTop (𝓝 b)) :
    ∃ v ∈ Slim q b, ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (vn ∘ s) atTop (𝓝 v) := by
  have hC := h.Cpos
  have h3 : Tendsto (fun n => nE (bn n)) atTop (𝓝 (nE b)) := (nE_cont.tendsto b).comp h2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h3.eventually (gt_mem_nhds (lt_add_one (nE b))))
  have h4 : ∀ n, nE (vn (n + N)) ≤ 4 * Cq * (nE b + 1) := fun n =>
    (sub_bounds h ((h1 _).sub h)).2.2.trans (mul_le_mul_of_nonneg_left (hN _ (by omega)).le (by positivity))
  obtain ⟨v, s, hs, ht⟩ := bdd_subseq h4
  have hs' : StrictMono fun n => s n + N := fun a b hab => Nat.add_lt_add_right (hs hab) N
  exact ⟨v, ⟨fun n => bn (s n + N), fun n => vn (s n + N), fun n => h1 _, h2.comp hs'.tendsto_atTop, ht⟩, _, hs', ht⟩
theorem slim_ne (b : V) : (Slim q b).Nonempty := by
  have h1 : ∀ n : ℕ, ∃ x g, nE (x - b) < 1 / ((n : ℝ) + 1) ∧ GradAt q x g := fun n => dense_grad h b (by positivity)
  choose x g hx hg using h1
  have h2 : Tendsto x atTop (𝓝 b) := tendsto_of_nE (squeeze_zero (fun _ => nE_nn _) (fun n => (hx n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨v, hv, _⟩ := slim_cluster h hg h2
  exact ⟨v, hv⟩
omit h in
theorem slim_iff {b v : V} : v ∈ Slim q b ↔ ∀ δ > 0, ∃ x g, GradAt q x g ∧ nE (x - b) < δ ∧ nE (g - v) < δ := by
  constructor
  · rintro ⟨bn, vn, h1, h2, h3⟩ δ hδ
    have e1 : ∀ᶠ n in atTop, nE (bn n - b) < δ := by
      have := (nE_cont.tendsto (b - b)).comp (h2.sub_const b)
      rw [sub_self, nE_zero] at this; exact this.eventually (gt_mem_nhds hδ)
    have e2 : ∀ᶠ n in atTop, nE (vn n - v) < δ := by
      have := (nE_cont.tendsto (v - v)).comp (h3.sub_const v)
      rw [sub_self, nE_zero] at this; exact this.eventually (gt_mem_nhds hδ)
    obtain ⟨n, hn1, hn2⟩ := (e1.and e2).exists
    exact ⟨_, _, h1 n, hn1, hn2⟩
  · intro h1
    have h2 : ∀ n : ℕ, ∃ x g, GradAt q x g ∧ nE (x - b) < 1 / ((n : ℝ) + 1) ∧ nE (g - v) < 1 / ((n : ℝ) + 1) := fun n => h1 _ (by positivity)
    choose x g hg hx hv using h2
    exact ⟨x, g, hg, tendsto_of_nE (squeeze_zero (fun _ => nE_nn _) (fun n => (hx n).le) tendsto_one_div_add_atTop_nhds_zero_nat),
      tendsto_of_nE (squeeze_zero (fun _ => nE_nn _) (fun n => (hv n).le) tendsto_one_div_add_atTop_nhds_zero_nat)⟩
theorem slim_compact (b : V) : IsCompact (Slim q b) := by
  refine (ball_compact 0 (4 * Cq * nE b)).of_isClosed_subset ?_ fun v hv => by simpa using slim_bd h hv
  refine isClosed_iff_clusterPt.2 fun v hv => slim_iff.2 fun δ hδ => ?_
  have h1 : {w : V | nE (w - v) < δ / 2} ∈ 𝓝 v := by
    have : Continuous fun w : V => nE (w - v) := nE_cont.comp (continuous_id.sub continuous_const)
    exact this.continuousAt.eventually_lt continuousAt_const (by simp [nE_zero, hδ])
  obtain ⟨w, hw, hwS⟩ := (mem_closure_iff_nhds.1 (mem_closure_iff_clusterPt.2 hv)) _ h1
  obtain ⟨x, g, hg, hx, hgw⟩ := slim_iff.1 hwS (δ / 2) (half_pos hδ)
  refine ⟨x, g, hg, by linarith, ?_⟩
  have : g - v = (g - w) + (w - v) := by abel
  rw [this]; refine (nE_add _ _).trans_lt ?_
  have : nE (w - v) < δ / 2 := hw
  linarith
omit h in
/-- the convex hull of a compact set in `ℝ³` is compact -/
theorem hull_compact {S : Set V} (hS : IsCompact S) : IsCompact (convexHull ℝ S) := by
  have h1 : IsCompact ((Set.univ.pi fun _ : Fin 4 => S) ×ˢ stdSimplex ℝ (Fin 4)) := (isCompact_univ_pi fun _ => hS).prod (isCompact_stdSimplex _)
  have h2 : Continuous fun p : (Fin 4 → V) × (Fin 4 → ℝ) => ∑ i, p.2 i • p.1 i := by fun_prop
  have h3 : convexHull ℝ S = (fun p : (Fin 4 → V) × (Fin 4 → ℝ) => ∑ i, p.2 i • p.1 i) '' ((Set.univ.pi fun _ : Fin 4 => S) ×ˢ stdSimplex ℝ (Fin 4)) := by
    ext x; constructor
    · intro hx
      obtain ⟨z, w, h1, h2, h3, h4⟩ := cara4 hx
      exact ⟨(z, w), ⟨fun i _ => h1 i, h2, h3⟩, h4⟩
    · rintro ⟨⟨z, w⟩, ⟨h1, h2, h3⟩, rfl⟩
      exact (convex_convexHull ℝ S).sum_mem (fun i _ => h2 i) h3 fun i _ => subset_convexHull ℝ S (h1 i trivial)
  rw [h3]; exact h1.image h2
omit h in
/-- separation from a compact convex set, by the nearest point -/
theorem separate {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K) (hne : K.Nonempty) {v : V} (hv : v ∉ K) :
    ∃ e : V, 0 < sq e ∧ ∀ w ∈ K, dot e w ≤ dot e v - sq e := by
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne (sq_cont.comp (continuous_const.sub continuous_id) : Continuous fun w => sq (v - w)).continuousOn
  refine ⟨v - p, sq_pos' (sub_ne_zero.2 fun hvp => hv (hvp ▸ hp)), fun w hw => ?_⟩
  by_contra hcon
  push_neg at hcon
  have h1 : dot (v - p) v - sq (v - p) = dot (v - p) p := by rw [← dot_self, dot_sub (v - p) v p]; ring
  rw [h1] at hcon
  set a := dot (v - p) (w - p) with ha
  have ha0 : 0 < a := by rw [ha, dot_sub]; linarith
  -- move from `p` towards `w` by a small `t`
  have h2 : ∀ t : ℝ, 0 < t → t ≤ 1 → 2 * a ≤ t * sq (w - p) := by
    intro t ht ht1
    have h3 : p + t • (w - p) ∈ K := by
      have := hc hp hw (sub_nonneg.2 ht1) ht.le (by ring)
      have e : (1 - t) • p + t • w = p + t • (w - p) := by funext i; simp; ring
      rwa [e] at this
    have h4 : sq (v - p) ≤ sq (v - (p + t • (w - p))) := hmin h3
    have e : v - (p + t • (w - p)) = (v - p) + (-t) • (w - p) := by funext i; simp; ring
    rw [e, sq_add, dot_smul, sq_smul, ← ha] at h4
    have : t * (2 * a) ≤ t * (t * sq (w - p)) := by nlinarith
    exact le_of_mul_le_mul_left this ht
  have h5 := h2 (min 1 (a / (sq (w - p) + 1))) (lt_min one_pos (div_pos ha0 (by have := sq_nn (w - p); linarith))) (min_le_left _ _)
  have h6 : min 1 (a / (sq (w - p) + 1)) * sq (w - p) ≤ a := by
    have h7 := sq_nn (w - p)
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) h7).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  linarith
set_option maxHeartbeats 800000 in
/-- `∂q(b) = conv S(b)` -/
theorem sub_eq_hull (b : V) : {v | Sub q b v} = convexHull ℝ (Slim q b) := by
  apply Set.Subset.antisymm
  · intro v hv
    by_contra hcon
    obtain ⟨e, he, hsep⟩ := separate (hull_compact (slim_compact h b)) (convex_convexHull ℝ _) ((slim_ne h b).convexHull) hcon
    -- near `b` the gradients stay below
    obtain ⟨r, hr, hgap⟩ : ∃ r > 0, ∀ x g, GradAt q x g → nE (x - b) < r → dot e g ≤ dot e v - sq e / 2 := by
      by_contra hno
      push_neg at hno
      choose x g hg hx hbig using fun n : ℕ => hno (1 / ((n : ℝ) + 1)) (by positivity)
      have h2 : Tendsto x atTop (𝓝 b) := tendsto_of_nE (squeeze_zero (fun _ => nE_nn _) (fun n => (hx n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
      obtain ⟨w, hw, s, hs, ht⟩ := slim_cluster h hg h2
      have h3 : Tendsto (fun n => dot e (g (s n))) atTop (𝓝 (dot e w)) := dot_lim e ht
      have h4 := ge_of_tendsto' h3 fun n => (hbig (s n)).le
      have h5 := hsep w (subset_convexHull ℝ _ hw)
      linarith
    set t := r / (2 * (nE e + 1)) with ht
    have hne := nE_nn e
    have ht0 : 0 < t := by positivity
    have hte : nE (t • e) < r := by
      rw [nE_smul, abs_of_pos ht0, ht, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    have h1 : ∀ n : ℕ, ∃ x g, nE (x - (b + t • e)) < 1 / ((n : ℝ) + 1) ∧ GradAt q x g := fun n => dense_grad h _ (by positivity)
    choose x g hx hg using h1
    have h2 : Tendsto x atTop (𝓝 (b + t • e)) := tendsto_of_nE (squeeze_zero (fun _ => nE_nn _) (fun n => (hx n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    obtain ⟨w, hw, s, hs, hts⟩ := slim_cluster h hg h2
    have h3 : dot e w ≤ dot e v - sq e / 2 := by
      have h4 : Tendsto (fun n => dot e (g (s n))) atTop (𝓝 (dot e w)) := dot_lim e hts
      refine le_of_tendsto h4 ?_
      have h5 : Tendsto (fun n => nE (x (s n) - b)) atTop (𝓝 (nE (t • e))) := by
        have := (nE_cont.tendsto (b + t • e - b)).comp ((h2.comp hs.tendsto_atTop).sub_const b)
        rwa [add_sub_cancel_left] at this
      filter_upwards [h5.eventually (gt_mem_nhds hte)] with n hn
      exact hgap _ _ (hg _) hn
    have h6 := slim_sub h hw b
    have h7 := hv (b + t • e)
    have e1 : b - (b + t • e) = (-t) • e := by funext i; simp
    rw [e1, dot_smul] at h6
    rw [add_sub_cancel_left, dot_smul] at h7
    rw [dot_comm w e] at h6
    rw [dot_comm v e] at h7
    nlinarith
  · refine convexHull_min (fun v hv => slim_sub h hv) ?_
    intro v hv w hw s t hs ht hst z
    have h1 := mul_le_mul_of_nonneg_left (hv z) hs
    have h2 := mul_le_mul_of_nonneg_left (hw z) ht
    rw [dot_add_left, dot_smul_left, dot_smul_left]
    have e1 : q b = s * q b + t * q b := by rw [← add_mul, hst, one_mul]
    have e2 : q z = s * q z + t * q z := by rw [← add_mul, hst, one_mul]
    rw [e1, e2]; linarith
/-- the supremum defining `q*(v)` is attained -/
theorem exists_sub (v : V) : ∃ b, Sub q b v ∧ cq * nE b ≤ nE v := by
  have hc := h.pos
  have hf : Continuous fun z => dot v z - q z := (dot_cont.comp (continuous_const.prodMk continuous_id)).sub h.cont
  obtain ⟨b, _, hmax⟩ := (ball_compact 0 (nE v / cq)).exists_isMaxOn ⟨0, by simpa [nE_zero] using div_nonneg (nE_nn v) hc.le⟩ hf.continuousOn
  have h0 : 0 ≤ dot v b - q b := by
    have := hmax (show (0:V) ∈ {y : V | nE (y - 0) ≤ nE v / cq} by simpa [nE_zero] using div_nonneg (nE_nn v) hc.le)
    simpa [dot_zero, h.F0] using this
  have hs : Sub q b v := by
    intro z
    rw [dot_sub]
    by_cases hz : nE z ≤ nE v / cq
    · have : dot v z - q z ≤ dot v b - q b := hmax (show z ∈ {y : V | nE (y - 0) ≤ nE v / cq} by simpa using hz)
      linarith
    · push_neg at hz
      rw [div_lt_iff₀ hc] at hz
      have h1 := dot_le v z; have h2 := h.lo z; have h3 := nE_nn z
      rw [← nE_sq] at h2
      nlinarith
  exact ⟨b, hs, (sub_bounds h hs).2.1⟩
end

/-- **Lemma E.3 holds.** -/
theorem E_3_holds : E_3 := by
  intro q cq Cq h
  have hc := h.pos; have hC := h.Cpos
  have aff : ∀ b v, Sub q b v → conj q v = dot b v - q b := fun b v hs => by rw [← fenchel h hs, dot_comm]
  refine ⟨fun b => ⟨sub_eq_hull h b, aff b⟩, fun M ε hε v hv => ?_⟩
  obtain ⟨b, hb, hbn⟩ := exists_sub h v
  have hb' : v ∈ convexHull ℝ (Slim q b) := by rw [← sub_eq_hull h b]; exact hb
  obtain ⟨z, l, hz, hl, hl1, hlz⟩ := cara4 hb'
  have hnb := nE_nn b
  set Λ := 1 / cq * (4 * Cq * nE b + 1) with hΛ
  have hΛ0 : 0 < Λ := by positivity
  set δ := min 1 (min ε (ε / Λ)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : Λ * δ ≤ ε := by
    have : δ ≤ ε / Λ := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hΛ0] at this; linarith
  choose x w hg _ hw using fun i => slim_iff.1 (hz i) δ hδ0
  have hsize : ∀ i, nE (w i) ≤ 4 * Cq * nE b + 1 := fun i => by
    have : w i = z i + (w i - z i) := by abel
    rw [this]; refine (nE_add _ _).trans ?_
    have := slim_bd h (hz i); have := hw i; linarith
  have hd : ∀ i, |conj q (w i) - conj q (z i)| ≤ Λ * δ := fun i => by
    have h1 := lip_two (E1_conj h) (w i) (z i)
    have h2 : max (nE (w i)) (nE (z i)) ≤ 4 * Cq * nE b + 1 := max_le (hsize i) ((slim_bd h (hz i)).trans (by linarith))
    refine h1.trans ?_
    have e : 4 * (1 / (4 * cq)) = 1 / cq := by field_simp
    rw [e, hΛ]
    refine mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) (hw i).le (nE_nn _) (by positivity)
  have nsum : ∀ f : Fin 4 → V, nE (∑ i, f i) ≤ ∑ i, nE (f i) := fun f => by
    simp only [Fin.sum_univ_four]
    exact (nE_add _ _).trans (add_le_add_right ((nE_add _ _).trans (add_le_add_right (nE_add _ _) _)) _)
  refine ⟨x, w, l, hg, hl, hl1, ?_, ?_, fun i => ?_⟩
  · have e : (∑ i, l i • w i) - v = ∑ i, l i • (w i - z i) := by rw [← hlz, ← Finset.sum_sub_distrib]; simp only [smul_sub]
    rw [e]
    refine (nsum _).trans ?_
    calc ∑ i, nE (l i • (w i - z i)) ≤ ∑ i, l i * δ := Finset.sum_le_sum fun i _ => by
          rw [nE_smul, abs_of_nonneg (hl i)]; exact mul_le_mul_of_nonneg_left (hw i).le (hl i)
      _ = δ := by rw [← Finset.sum_mul, hl1, one_mul]
      _ ≤ ε := hδ2
  · have e1 : ∑ i, l i * conj q (z i) = conj q v := by
      rw [aff b v hb]
      have : ∀ i, l i * conj q (z i) = dot b (l i • z i) - l i * q b := fun i => by rw [aff b _ (slim_sub h (hz i)), dot_smul]; ring
      simp only [this, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hl1, one_mul, ← hlz]
      simp only [Fin.sum_univ_four, dot_add]
    have e : ∑ i, l i * conj q (w i) - conj q v = ∑ i, l i * (conj q (w i) - conj q (z i)) := by
      rw [← e1, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |l i * (conj q (w i) - conj q (z i))| ≤ ∑ i, l i * (Λ * δ) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (hl i)]; exact mul_le_mul_of_nonneg_left (hd i) (hl i)
      _ = Λ * δ := by rw [← Finset.sum_mul, hl1, one_mul]
      _ ≤ ε := hδ3
  · refine (hsize i).trans ?_
    have : 4 * (Cq / cq) * M = 4 * Cq * (M / cq) := by ring
    rw [this]
    have : nE b ≤ M / cq := by rw [le_div_iff₀ hc]; linarith
    gcongr
#print axioms E_3_holds
end FHE
