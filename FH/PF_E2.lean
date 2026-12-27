/-
FH.PF_E2: **(C23), n = 2, as a second difference** (Theorem C.12(a)): `|f(y+h)+f(y-h)-2f(y)| ≤ 16 ‖f‖ (|h|/δ)²` for `f` analytic in `|y| < δ`, `|y|, |h| ≤ δ/2` (`snd_diff`); the sum over the potentials through a cell (`C23_cell`), over the volume (`C23_tot`); `ε₂(R₀) → 0`, uniformly in the number of stages (`e2_small`). No axioms, no `sorry`.
-/
import FH.PF_C11e
open MeasureTheory FH.C FH.R6
open scoped ENNReal NNReal
set_option linter.all false
noncomputable section
namespace FH.PF
open FH.C FH.R6 Classical
/-- Schwarz to second order -/
theorem schw2 {g : ℂ → ℂ} {r N : ℝ} (hr : 1 ≤ r) (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) (hb : ∀ z ∈ Metric.ball (0:ℂ) r, ‖g z‖ ≤ N) (h0 : g 0 = 0) (h1 : deriv g 0 = 0) (c1 : ‖g 1‖ ≤ N) : ‖g 1‖ ≤ N / r ^ 2 := by
  rcases hr.eq_or_lt with rfl | hr
  · simpa using c1
  have r0 : 0 < r := by linarith
  have mem : (1:ℂ) ∈ Metric.ball (0:ℂ) r := by simpa using hr
  have m0 : (0:ℂ) ∈ Metric.ball (0:ℂ) r := Metric.mem_ball_self r0
  refine le_of_forall_pos_le_add fun η hη => ?_
  have N0 : 0 ≤ N := (norm_nonneg _).trans c1
  set N1 := N + η * r ^ 2 / 2
  set N2 := N + η * r ^ 2
  have e1 : N < N1 := by have : 0 < η * r ^ 2 := by positivity
                         simp only [N1]; linarith
  have e2 : N1 < N2 := by have : 0 < η * r ^ 2 := by positivity
                          simp only [N1, N2]; linarith
  have d1 : ∀ z ∈ Metric.ball (0:ℂ) r, ‖dslope g 0 z‖ ≤ N1 / r := fun z hz =>
    Complex.norm_dslope_le_div_of_mapsTo_ball hg (fun w hw => by rw [h0]; simpa using (hb w hw).trans_lt e1) hz
  have an : DifferentiableOn ℂ (dslope g 0) (Metric.ball 0 r) := (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds m0)).2 hg
  have z0 : dslope g 0 0 = 0 := by rw [dslope_same, h1]
  have d2 := Complex.norm_dslope_le_div_of_mapsTo_ball (R₂ := N2 / r) an (fun w hw => by rw [z0]; simpa using (d1 w hw).trans_lt (div_lt_div_of_pos_right e2 r0)) mem
  have v : dslope (dslope g 0) 0 1 = g 1 := by
    rw [dslope_of_ne _ one_ne_zero, slope_def_field, z0, dslope_of_ne _ one_ne_zero, slope_def_field, h0]; simp
  rw [v] at d2
  refine d2.trans (le_of_eq ?_)
  simp only [N2]; field_simp
theorem snd_diff {f : Fld → ℂ} {δ N : ℝ} (hδ : 0 < δ) (hf : DifferentiableOn ℂ f (Metric.ball 0 δ)) (hb : ∀ y, ‖y‖ ≤ δ → ‖f y‖ ≤ N) {y h : Fld} (hy : ‖y‖ ≤ δ / 2) (hh : ‖h‖ ≤ δ / 2) : ‖f (y + h) + f (y - h) - 2 * f y‖ ≤ 16 * N * ‖h‖ ^ 2 / δ ^ 2 := by
  by_cases h00 : h = 0
  · subst h00; simp; rw [← two_mul, sub_self]
  have hp : 0 < ‖h‖ := norm_pos_iff.2 h00
  set r := δ / (2 * ‖h‖)
  have hr : 1 ≤ r := by rw [le_div_iff₀ (by positivity)]; linarith
  let g : ℂ → ℂ := fun z => f (y + z • h) + f (y - z • h) - 2 * f y
  have rh : r * ‖h‖ = δ / 2 := by simp only [r]; field_simp
  have b1 : ∀ z : ℂ, ‖z • h‖ = ‖z‖ * ‖h‖ := fun z => norm_smul z h
  have nz : ∀ z ∈ Metric.ball (0:ℂ) r, ‖y + z • h‖ < δ ∧ ‖y - z • h‖ < δ := fun z hz => by
    have hz : ‖z‖ < r := by simpa using hz
    have : ‖z • h‖ < δ / 2 := by rw [b1, ← rh]; exact mul_lt_mul_of_pos_right hz hp
    exact ⟨(norm_add_le _ _).trans_lt (by linarith), (norm_sub_le _ _).trans_lt (by linarith)⟩
  have nb : ∀ a b : Fld, ‖a‖ ≤ δ → ‖b‖ ≤ δ → ‖f a + f b - 2 * f y‖ ≤ 4 * N := fun a b ha hb' => by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_mul _ _).le).trans ?_)
    have := hb a ha; have := hb b hb'; have := hb y (by linarith)
    rw [Complex.norm_ofNat]; linarith
  have dg : DifferentiableOn ℂ g (Metric.ball 0 r) := by
    refine (DifferentiableOn.add ?_ ?_).sub (differentiableOn_const _)
    · exact hf.comp ((differentiable_const _).add (differentiable_id.smul_const h)).differentiableOn fun z hz => by simpa using (nz z hz).1
    · exact hf.comp ((differentiable_const _).sub (differentiable_id.smul_const h)).differentiableOn fun z hz => by simpa using (nz z hz).2
  have ev : ∀ z, g (-z) = g z := fun z => by simp only [g, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg]; ring
  have d0 : deriv g 0 = 0 := by
    have e : (fun z => g (-z)) = g := funext ev
    have := deriv_comp_neg (f := g) (0:ℂ)
    rw [e, neg_zero] at this
    have h2 : (2:ℂ) * deriv g 0 = 0 := by linear_combination this
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have g0 : g 0 = 0 := by simp only [g, zero_smul, add_zero, sub_zero]; ring
  have key := schw2 (N := 4 * N) hr dg (fun z hz => nb _ _ (nz z hz).1.le (nz z hz).2.le) g0 d0 (by
    simp only [g, one_smul]; exact nb _ _ ((norm_add_le _ _).trans (by linarith)) ((norm_sub_le _ _).trans (by linarith)))
  simp only [g, one_smul] at key
  refine key.trans (le_of_eq ?_)
  simp only [r]; field_simp; ring
section gen
variable {M : PM} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {R₀ : ℝ}
/-- `ε₂` -/
def e2S (c : Cst) (R₀ : ℝ) (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, 16 / c.del R₀ (i + 1) ^ 2 * (c.C4 * c.Rj R₀ i ^ 9 * Real.exp (-(c.lam R₀ i * 2 ^ i)))
def sdv (U : Pot M) (a : U.ι) (ω : M.Hist) (G : ML M) (y h : Fld) : ℂ := U.val a ω G (y + h) + U.val a ω G (y - h) - 2 * U.val a ω G y
lemma del_pos (hc : c.Ok) (h1 : 1 ≤ R₀) : ∀ j, 0 < c.del R₀ j
  | 0 => by show 0 < c.ys; linarith [hc.s.1, hc.s.2.1]
  | j + 1 => by have := Rj0 hc h1 j; exact div_pos hc.s.1 (by positivity)
/-- one function -/
theorem sdv_le (hc : c.Ok) (h1 : 1 ≤ R₀) {j : ℕ} {U : Pot M} (hp : PotOkC agree c R₀ j U) (a : U.ι) (ω : M.Hist) (G : ML M) {y h : Fld} (hy : ‖y‖ ≤ c.del R₀ j / 2) (hh : ‖h‖ ≤ c.del R₀ j / 2) :
    er ‖sdv U a ω G y h‖ ≤ er (16 / c.del R₀ (U.gen a + 1) ^ 2 * ‖h‖ ^ 2) * supN (c.del R₀ (U.gen a + 1)) (U.val a) := by
  have dm := del_mon hc h1 (hp a).1
  have dp := del_pos hc h1 (U.gen a + 1)
  by_cases t : supN (c.del R₀ (U.gen a + 1)) (U.val a) = ⊤
  · by_cases h0 : h = 0
    · subst h0; unfold sdv
      have : U.val a ω G (y + 0) + U.val a ω G (y - 0) - 2 * U.val a ω G y = 0 := by rw [add_zero, sub_zero]; ring
      rw [this]; simp
    · have : 0 < 16 / c.del R₀ (U.gen a + 1) ^ 2 * ‖h‖ ^ 2 := by have := norm_pos_iff.2 h0; positivity
      rw [t, ENNReal.mul_top (ENNReal.ofReal_pos.2 this).ne']; exact le_top
  · have b := snd_diff (N := (supN (c.del R₀ (U.gen a + 1)) (U.val a)).toReal) dp ((hp a).2.2.2.1 ω G) (fun y hy => toR t hy ω G) (y := y) (h := h) (by linarith) (by linarith)
    refine (ENNReal.ofReal_le_ofReal b).trans (le_of_eq ?_)
    rw [show 16 * (supN (c.del R₀ (U.gen a + 1)) (U.val a)).toReal * ‖h‖ ^ 2 / c.del R₀ (U.gen a + 1) ^ 2 = 16 / c.del R₀ (U.gen a + 1) ^ 2 * ‖h‖ ^ 2 * (supN (c.del R₀ (U.gen a + 1)) (U.val a)).toReal by ring]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal t]
/-- **(C23), n = 2**, for the functions through a cell -/
theorem C23_cell (hc : c.Ok) (h1 : 1 ≤ R₀) {j : ℕ} {U : Pot M} (hp : PotOkC agree c R₀ j U) (hU : FH.C.C17 c R₀ j U) (ω : U.ι → M.Hist) (G : U.ι → ML M) {y h : Fld} (hy : ‖y‖ ≤ c.del R₀ j / 2) (hh : ‖h‖ ≤ c.del R₀ j / 2) (z : M.Cell) :
    ∑' a, (if z ∈ U.sup a then er ‖sdv U a (ω a) (G a) y h‖ else 0) ≤ er (e2S c R₀ j * ‖h‖ ^ 2) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (s := T.filter fun a => z ∈ U.sup a) (t := Finset.range j) (g := U.gen) fun a _ => Finset.mem_range.2 (hp a).1]
  unfold e2S
  rw [Finset.sum_mul]
  have p0 : ∀ i, 0 ≤ 16 / c.del R₀ (i + 1) ^ 2 * (c.C4 * c.Rj R₀ i ^ 9 * Real.exp (-(c.lam R₀ i * 2 ^ i))) * ‖h‖ ^ 2 := fun i => by
    have := Rj0 hc h1 i; have := hc.pos.2.2.2.2; positivity
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) (ENNReal.ofReal_sum_of_nonneg fun i _ => p0 i).ge
  refine (Finset.sum_le_sum fun a _ => sdv_le hc h1 hp a (ω a) (G a) hy hh).trans ?_
  have : ∀ a ∈ (T.filter fun a => z ∈ U.sup a).filter fun a => U.gen a = i, er (16 / c.del R₀ (U.gen a + 1) ^ 2 * ‖h‖ ^ 2) * supN (c.del R₀ (U.gen a + 1)) (U.val a) = er (16 / c.del R₀ (i + 1) ^ 2 * ‖h‖ ^ 2) * supN (c.del R₀ (i + 1)) (U.val a) := fun a ha => by rw [(Finset.mem_filter.1 ha).2]
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  refine (mul_le_mul_left' (hU i (Finset.mem_range.1 hi) z _ fun a ha => ⟨(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2⟩) _).trans (le_of_eq ?_)
  rw [show 16 / c.del R₀ (i + 1) ^ 2 * (c.C4 * c.Rj R₀ i ^ 9 * Real.exp (-(c.lam R₀ i * 2 ^ i))) * ‖h‖ ^ 2 = 16 / c.del R₀ (i + 1) ^ 2 * ‖h‖ ^ 2 * (c.C4 * c.Rj R₀ i ^ 9 * Real.exp (-(c.lam R₀ i * 2 ^ i))) by ring]
  exact (ENNReal.ofReal_mul (by positivity)).symm
/-- the whole potential -/
theorem C23_tot (hc : c.Ok) (h1 : 1 ≤ R₀) {j : ℕ} {U : Pot M} (hp : PotOkC agree c R₀ j U) (hU : FH.C.C17 c R₀ j U) (hN : ∀ a, (U.sup a).Nonempty) (ω : M.Hist) (G : ML M) {y h : Fld} (hy : ‖y‖ ≤ c.del R₀ j / 2) (hh : ‖h‖ ≤ c.del R₀ j / 2) :
    ‖U.tot (y + h) ω G + U.tot (y - h) ω G - 2 * U.tot y ω G‖ ≤ e2S c R₀ j * ‖h‖ ^ 2 * Fintype.card M.Cell := by
  have dp := del_pos hc h1 j
  have s : ∀ y : Fld, ‖y‖ ≤ c.del R₀ j → Summable fun a => U.val a ω G y := fun y hy => (val_sum hc h1 hU hp hN hy ω G).of_norm
  have s1 := s (y + h) ((norm_add_le _ _).trans (by linarith))
  have s2 := s (y - h) ((norm_sub_le _ _).trans (by linarith))
  have s3 := s y (by linarith)
  have e : U.tot (y + h) ω G + U.tot (y - h) ω G - 2 * U.tot y ω G = ∑' a, sdv U a ω G y h := by
    unfold Pot.tot sdv
    rw [← s1.tsum_add s2, ← tsum_mul_left, ← (s1.add s2).tsum_sub (s3.mul_left 2)]
  rw [e]
  have b : ‖∑' a, sdv U a ω G y h‖ₑ ≤ er (e2S c R₀ j * ‖h‖ ^ 2 * Fintype.card M.Cell) := by
    refine enorm_tsum_le_tsum_enorm.trans ?_
    calc _ ≤ ∑' a, ∑ z : M.Cell, (if z ∈ U.sup a then er ‖sdv U a ω G y h‖ else 0) := ENNReal.tsum_le_tsum fun a => by
          obtain ⟨z, hz⟩ := hN a
          refine le_trans ?_ (Finset.single_le_sum (f := fun z => if z ∈ U.sup a then er ‖sdv U a ω G y h‖ else 0) (fun _ _ => zero_le _) (Finset.mem_univ z))
          dsimp only; rw [if_pos hz]; exact (ofReal_norm _).ge
      _ = ∑ z : M.Cell, ∑' a, (if z ∈ U.sup a then er ‖sdv U a ω G y h‖ else 0) := Summable.tsum_finsetSum fun _ _ => ENNReal.summable
      _ ≤ ∑ z : M.Cell, er (e2S c R₀ j * ‖h‖ ^ 2) := Finset.sum_le_sum fun z _ => C23_cell hc h1 hp hU (fun _ => ω) (fun _ => G) hy hh z
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        have : ((Fintype.card M.Cell : ℕ) : ℝ≥0∞) = er (Fintype.card M.Cell : ℝ) := (ENNReal.ofReal_natCast _).symm
        rw [this]; exact (ENNReal.ofReal_mul' (Nat.cast_nonneg _)).symm
  have n0 : 0 ≤ e2S c R₀ j * ‖h‖ ^ 2 * Fintype.card M.Cell := by
    have : 0 ≤ e2S c R₀ j := Finset.sum_nonneg fun i _ => by have := Rj0 hc h1 i; have := hc.pos.2.2.2.2; positivity
    positivity
  rw [← ofReal_norm] at b
  exact (ENNReal.ofReal_le_ofReal_iff n0).1 b
/-- **`ε₂(R₀) → 0`**, uniformly in the number of stages -/
theorem e2_small (hc : c.Ok) (η : ℝ) (hη : 0 < η) : ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ j, e2S c R₀ j ≤ η := by
  have cs := hc.s.1
  have C4 := hc.pos.2.2.2.2
  set A := 16 / c.cs ^ 2 * c.C4 with hA
  have A0 : 0 < A := by positivity
  refine ⟨max 1 (2 * A / η), le_max_left _ _, fun R₀ hR j => ?_⟩
  have h1 : 1 ≤ R₀ := (le_max_left _ _).trans hR
  have h2 : 2 * A / η ≤ R₀ := (le_max_right _ _).trans hR
  have R0 : 0 < R₀ := by linarith
  have ϱ2 : 2 ≤ c.ϱ := by linarith [hc.r.2.2.1]
  have t : ∀ i ∈ Finset.range j, 16 / c.del R₀ (i + 1) ^ 2 * (c.C4 * c.Rj R₀ i ^ 9 * Real.exp (-(c.lam R₀ i * 2 ^ i))) ≤ A / R₀ * (1 / 2) ^ i := fun i _ => by
    have r1 := Rj1 hc h1 i
    have r0 : 0 < c.Rj R₀ i := by linarith
    have e := exp200 hc h1 i
    have ed : c.del R₀ (i + 1) = c.cs / c.Rj R₀ i ^ 10 := rfl
    have rr : R₀ * 2 ^ i ≤ c.Rj R₀ i := by unfold Cst.Rj; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ϱ2 i) R0.le
    rw [ed]
    calc _ ≤ 16 / (c.cs / c.Rj R₀ i ^ 10) ^ 2 * (c.C4 * c.Rj R₀ i ^ 9 * (1 / c.Rj R₀ i ^ 200)) := by gcongr
      _ = A * (1 / c.Rj R₀ i ^ 171) := by rw [hA]; field_simp
      _ ≤ A * (1 / c.Rj R₀ i) := by
        refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le r0 (le_self_pow₀ r1 (by norm_num))) A0.le
      _ ≤ A * (1 / (R₀ * 2 ^ i)) := by
        refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) rr) A0.le
      _ = _ := by rw [one_div_pow]; field_simp
  unfold e2S
  refine (Finset.sum_le_sum t).trans ?_
  rw [← Finset.mul_sum]
  have g : ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ i ≤ 2 := by
    have := Summable.sum_le_tsum (Finset.range j) (fun i _ => by positivity) (summable_geometric_two)
    rwa [tsum_geometric_two] at this
  rw [div_le_iff₀ hη] at h2
  calc _ ≤ A / R₀ * 2 := mul_le_mul_of_nonneg_left g (by positivity)
    _ ≤ η := by rw [div_mul_eq_mul_div, div_le_iff₀ R0]; linarith
end gen
end FH.PF
#print axioms FH.PF.snd_diff
#print axioms FH.PF.C23_tot
#print axioms FH.PF.e2_small
