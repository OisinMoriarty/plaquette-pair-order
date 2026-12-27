/-
FH.TR9_Pot: the potential at two complex fields: **(C23), n = 1, as a first difference** (`C23a_tot`), and holomorphy of the total potential (`tot_hol`).
The proofs are those of FH.PF_E2. No axioms, no `sorry`.
-/
import FH.PF_E2
import FH.CN_PC11e
open MeasureTheory FH.C FH.R6
open scoped ENNReal NNReal
set_option linter.all false
noncomputable section
namespace FH.TR9
open FH.C FH.R6 FH.PF Classical
/-- first difference of a holomorphic function, by Schwarz's lemma -/
theorem fst_diff {f : Fld → ℂ} {δ N : ℝ} (hδ : 0 < δ) (hf : DifferentiableOn ℂ f (Metric.ball 0 δ)) (hb : ∀ y, ‖y‖ ≤ δ → ‖f y‖ ≤ N) {y h : Fld} (hy : ‖y‖ ≤ δ / 2) (hh : ‖h‖ ≤ δ / 4) :
    ‖f (y + h) - f y‖ ≤ 4 * N * ‖h‖ / δ := by
  by_cases h00 : h = 0
  · subst h00; simp
  have hp : 0 < ‖h‖ := norm_pos_iff.2 h00
  set r := δ / (2 * ‖h‖) with hr0
  have hr : 2 ≤ r := by rw [le_div_iff₀ (by positivity)]; linarith
  have rp : 0 < r := by linarith
  have rh : r * ‖h‖ = δ / 2 := by simp only [r]; field_simp
  let g : ℂ → ℂ := fun z => f (y + z • h)
  have nz : ∀ z ∈ Metric.ball (0:ℂ) r, ‖y + z • h‖ < δ := fun z hz => by
    have hz : ‖z‖ < r := by simpa using hz
    have : ‖z • h‖ < δ / 2 := by rw [norm_smul, ← rh]; exact mul_lt_mul_of_pos_right hz hp
    exact (norm_add_le _ _).trans_lt (by linarith)
  have dg : DifferentiableOn ℂ g (Metric.ball 0 r) :=
    hf.comp ((differentiable_const _).add (differentiable_id.smul_const h)).differentiableOn fun z hz => by simpa using nz z hz
  have g0 : g 0 = f y := by simp [g]
  refine le_of_forall_pos_le_add fun η hη => ?_
  have k := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * N + η * r) (z := 1) dg (fun z hz => by
    rw [mem_ball_iff_norm]
    have a := (norm_sub_le (g z) (g 0)).trans (add_le_add (hb _ (nz z hz).le) (hb _ (nz 0 (Metric.mem_ball_self rp)).le))
    have : 0 < η * r := by positivity
    linarith) (by simpa using (by linarith : (1:ℝ) < r))
  rw [dist_eq_norm, dist_eq_norm, sub_zero, norm_one, mul_one, g0] at k
  have g1 : g 1 = f (y + h) := by simp [g]
  rw [g1] at k
  refine k.trans (le_of_eq ?_)
  rw [add_div, mul_div_assoc η, div_self rp.ne', mul_one, hr0]; field_simp; ring
section gen
variable {M : PM} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {R₀ : ℝ}
def fdv (U : Pot M) (a : U.ι) (ω : M.Hist) (G : ML M) (y h : Fld) : ℂ := U.val a ω G (y + h) - U.val a ω G y
/-- one function -/
theorem fdv_le (hc : c.Ok) (h1 : 1 ≤ R₀) {j : ℕ} {U : Pot M} (hp : PotOkC agree c R₀ j U) (a : U.ι) (ω : M.Hist) (G : ML M) {y h : Fld} (hy : ‖y‖ ≤ c.del R₀ j / 2) (hh : ‖h‖ ≤ c.del R₀ j / 4) :
    er ‖fdv U a ω G y h‖ ≤ er (16 / c.del R₀ (U.gen a + 1) ^ 2 * ‖h‖) * supN (c.del R₀ (U.gen a + 1)) (U.val a) := by
  have dm := del_mon hc h1 (hp a).1
  have dp := del_pos hc h1 (U.gen a + 1)
  have d1 : c.del R₀ (U.gen a + 1) ≤ 1 := (del_mon hc h1 (Nat.zero_le _)).trans (by show c.ys ≤ 1; linarith [hc.s.2.2])
  by_cases t : supN (c.del R₀ (U.gen a + 1)) (U.val a) = ⊤
  · by_cases h0 : h = 0
    · subst h0; unfold fdv; simp
    · have : 0 < 16 / c.del R₀ (U.gen a + 1) ^ 2 * ‖h‖ := by have := norm_pos_iff.2 h0; positivity
      rw [t, ENNReal.mul_top (ENNReal.ofReal_pos.2 this).ne']; exact le_top
  · have b := fst_diff (N := (supN (c.del R₀ (U.gen a + 1)) (U.val a)).toReal) dp ((hp a).2.2.2.1 ω G) (fun y hy => toR t hy ω G) (y := y) (h := h) (by linarith) (by linarith)
    have fin := ENNReal.ofReal_toReal t
    set N := (supN (c.del R₀ (U.gen a + 1)) (U.val a)).toReal
    set δ := c.del R₀ (U.gen a + 1)
    have N0 : 0 ≤ N := ENNReal.toReal_nonneg
    have k : 4 * N * ‖h‖ / δ ≤ 16 / δ ^ 2 * ‖h‖ * N := by
      have e : 4 * N * ‖h‖ / δ = 4 * δ / δ ^ 2 * ‖h‖ * N := by field_simp
      rw [e]
      have : 4 * δ / δ ^ 2 ≤ 16 / δ ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (norm_nonneg _)) N0
    rw [← fin]
    exact (ENNReal.ofReal_le_ofReal (b.trans k)).trans (le_of_eq (ENNReal.ofReal_mul (by positivity)))
/-- the functions through a cell -/
theorem C23a_cell (hc : c.Ok) (h1 : 1 ≤ R₀) {j : ℕ} {U : Pot M} (hp : PotOkC agree c R₀ j U) (hU : FH.C.C17 c R₀ j U) (ω : M.Hist) (G : ML M) {y h : Fld} (hy : ‖y‖ ≤ c.del R₀ j / 2) (hh : ‖h‖ ≤ c.del R₀ j / 4) (z : M.Cell) :
    ∑' a, (if z ∈ U.sup a then er ‖fdv U a ω G y h‖ else 0) ≤ er (e2S c R₀ j * ‖h‖) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (s := T.filter fun a => z ∈ U.sup a) (t := Finset.range j) (g := U.gen) fun a _ => Finset.mem_range.2 (hp a).1]
  unfold e2S
  rw [Finset.sum_mul]
  have p0 : ∀ i, 0 ≤ 16 / c.del R₀ (i + 1) ^ 2 * (c.C4 * c.Rj R₀ i ^ 9 * Real.exp (-(c.lam R₀ i * 2 ^ i))) * ‖h‖ := fun i => by
    have := Rj0 hc h1 i; have := hc.pos.2.2.2.2; positivity
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) (ENNReal.ofReal_sum_of_nonneg fun i _ => p0 i).ge
  refine (Finset.sum_le_sum fun a _ => fdv_le hc h1 hp a ω G hy hh).trans ?_
  have : ∀ a ∈ (T.filter fun a => z ∈ U.sup a).filter fun a => U.gen a = i, er (16 / c.del R₀ (U.gen a + 1) ^ 2 * ‖h‖) * supN (c.del R₀ (U.gen a + 1)) (U.val a) = er (16 / c.del R₀ (i + 1) ^ 2 * ‖h‖) * supN (c.del R₀ (i + 1)) (U.val a) := fun a ha => by rw [(Finset.mem_filter.1 ha).2]
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  refine (mul_le_mul_left' (hU i (Finset.mem_range.1 hi) z _ fun a ha => ⟨(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2⟩) _).trans (le_of_eq ?_)
  rw [show 16 / c.del R₀ (i + 1) ^ 2 * (c.C4 * c.Rj R₀ i ^ 9 * Real.exp (-(c.lam R₀ i * 2 ^ i))) * ‖h‖ = 16 / c.del R₀ (i + 1) ^ 2 * ‖h‖ * (c.C4 * c.Rj R₀ i ^ 9 * Real.exp (-(c.lam R₀ i * 2 ^ i))) by ring]
  exact (ENNReal.ofReal_mul (by positivity)).symm
theorem e2S0 (hc : c.Ok) (h1 : 1 ≤ R₀) (j : ℕ) : 0 ≤ e2S c R₀ j := Finset.sum_nonneg fun i _ => by have := Rj0 hc h1 i; have := hc.pos.2.2.2.2; positivity
/-- **the whole potential at two fields** -/
theorem C23a_tot (hc : c.Ok) (h1 : 1 ≤ R₀) {j : ℕ} {U : Pot M} (hp : PotOkC agree c R₀ j U) (hU : FH.C.C17 c R₀ j U) (hN : ∀ a, (U.sup a).Nonempty) (ω : M.Hist) (G : ML M) {y h : Fld} (hy : ‖y‖ ≤ c.del R₀ j / 2) (hh : ‖h‖ ≤ c.del R₀ j / 4) :
    ‖U.tot (y + h) ω G - U.tot y ω G‖ ≤ e2S c R₀ j * ‖h‖ * Fintype.card M.Cell := by
  have dp := del_pos hc h1 j
  have s : ∀ y : Fld, ‖y‖ ≤ c.del R₀ j → Summable fun a => U.val a ω G y := fun y hy => (FH.PF.CN.val_sum hc h1 hU hp hN hy ω G).of_norm
  have s1 := s (y + h) ((norm_add_le _ _).trans (by linarith))
  have s3 := s y (by linarith)
  have e : U.tot (y + h) ω G - U.tot y ω G = ∑' a, fdv U a ω G y h := by
    unfold Pot.tot fdv; exact (s1.tsum_sub s3).symm
  rw [e]
  have b : ‖∑' a, fdv U a ω G y h‖ₑ ≤ er (e2S c R₀ j * ‖h‖ * Fintype.card M.Cell) := by
    refine enorm_tsum_le_tsum_enorm.trans ?_
    calc _ ≤ ∑' a, ∑ z : M.Cell, (if z ∈ U.sup a then er ‖fdv U a ω G y h‖ else 0) := ENNReal.tsum_le_tsum fun a => by
          obtain ⟨z, hz⟩ := hN a
          refine le_trans ?_ (Finset.single_le_sum (f := fun z => if z ∈ U.sup a then er ‖fdv U a ω G y h‖ else 0) (fun _ _ => zero_le _) (Finset.mem_univ z))
          dsimp only; rw [if_pos hz]; exact (ofReal_norm _).ge
      _ = ∑ z : M.Cell, ∑' a, (if z ∈ U.sup a then er ‖fdv U a ω G y h‖ else 0) := Summable.tsum_finsetSum fun _ _ => ENNReal.summable
      _ ≤ ∑ z : M.Cell, er (e2S c R₀ j * ‖h‖) := Finset.sum_le_sum fun z _ => C23a_cell hc h1 hp hU ω G hy hh z
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        have : ((Fintype.card M.Cell : ℕ) : ℝ≥0∞) = er (Fintype.card M.Cell : ℝ) := (ENNReal.ofReal_natCast _).symm
        rw [this]; exact (ENNReal.ofReal_mul' (Nat.cast_nonneg _)).symm
  have n0 : 0 ≤ e2S c R₀ j * ‖h‖ * Fintype.card M.Cell := by have := e2S0 hc h1 j; positivity
  rw [← ofReal_norm] at b
  exact (ENNReal.ofReal_le_ofReal_iff n0).1 b
/-- the total potential is holomorphic in the field -/
theorem tot_hol (hc : c.Ok) (h1 : 1 ≤ R₀) (h2 : 2 * c.C4 ≤ R₀) {j : ℕ} {U : Pot M} (hp : PotOkC agree c R₀ j U) (hU : FH.C.C17 c R₀ j U) (hN : ∀ a, (U.sup a).Nonempty) (ω : M.Hist) (G : ML M) :
    DifferentiableOn ℂ (fun y => U.tot y ω G) (Metric.ball 0 (c.del R₀ j)) := by
  simp only [FH.PF.CN.tot_on hN]; exact on_hol hc h1 h2 hU hp Finset.univ ω G
end gen
#print axioms C23a_tot
#print axioms tot_hol
end FH.TR9
