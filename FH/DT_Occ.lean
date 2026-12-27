/-
FH.DT_Occ: the occupation integral of the box history of Lemma D.11 (l. 3297, "except the slope factor"): it differs from that of the torus by at most `4 m² Σ ω_j`, `ω_j` the length of the interval of the cut event `j`
(cruder than the text's `2|I_e|` per half-action; the intervals are superexponentially short). No axioms, no `sorry`.
-/
import FH.DT_Geo
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu
theorem n_rng (a : Letter) : 0 ≤ a.n ∧ a.n ≤ 2 := by cases a <;> simp [Letter.n]
theorem count_rng (R : Finset Site) (w : Word) : 0 ≤ (count R w : ℝ) ∧ (count R w : ℝ) ≤ 2 * R.card := by
  unfold count
  constructor
  · exact_mod_cast Finset.sum_nonneg fun x _ => (n_rng (w x)).1
  · have := Finset.sum_le_sum fun x (_ : x ∈ R) => (n_rng (w x)).2
    rw [Finset.sum_const, nsmul_eq_mul] at this
    have h : ((∑ x ∈ R, (w x).n : ℤ) : ℝ) ≤ ((R.card * 2 : ℤ) : ℝ) := by exact_mod_cast this
    refine h.trans (le_of_eq ?_); push_cast; ring
theorem card_bxS (m : ℕ) (p : Site) : (bxS m p).card = m ^ 2 := by unfold bxS; rw [Finset.card_product, Int.card_Ico, Int.card_Ico]; simp [pow_two]
theorem tb_sites (m : ℕ) : (FHG.tbox m 1).sites = bxS m (0, 0) := rfl
/-- sums over the box are sums over the torus -/
theorem sum_red {m : ℕ} (hm : 0 < m) (p : Site) {β : Type} [AddCommMonoid β] (g : Site → β) : ∑ x ∈ bxS m p, g (FHG.redT m x) = ∑ x ∈ bxS m (0, 0), g x := by
  have r0 : ∀ {x}, x ∈ bxS m (0, 0) → FHG.redT m x = x := fun h => bx_red h
  refine Finset.sum_nbij' (fun x => FHG.redT m x) (fun x => lf m p x) (fun x _ => red_bx hm x) (fun x _ => lf_mem hm x) (fun x hx => ?_) (fun x hx => ?_) fun x _ => rfl
  · exact (lf_eq hm hx).2 (red_red x)
  · dsimp only; rw [red_lf hm, r0 hx]
/-- opening a circle -/
theorem open_circle {G : ℝ → ℝ} {m t0 : ℝ} (h0 : 0 ≤ t0) (h1 : t0 < m) (hG : ∀ a b, IntervalIntegrable G volume a b) : IntervalIntegrable (fun t => G (if t < m then t else t - m)) volume t0 (t0 + m) ∧ ∫ t in t0..(t0 + m), G (if t < m then t else t - m) = ∫ t in (0 : ℝ)..m, G t := by
  have e1 : ∀ᵐ t, t ∈ Set.uIoc t0 m → G t = G (if t < m then t else t - m) := by
    have : ∀ᵐ t : ℝ, t ≠ m := by rw [ae_iff]; simp
    refine this.mono fun t ht h => ?_
    rw [Set.uIoc_of_le h1.le] at h; rw [if_pos (lt_of_le_of_ne h.2 ht)]
  have e2 : ∀ t, t ∈ Set.uIoc m (t0 + m) → G (t - m) = G (if t < m then t else t - m) := fun t h => by
    rw [Set.uIoc_of_le (by linarith)] at h; rw [if_neg (not_lt.2 h.1.le)]
  have i2 : IntervalIntegrable (fun t => G (t - m)) volume m (t0 + m) := by have := (hG 0 t0).comp_sub_right m; rwa [zero_add] at this
  have j1 : IntervalIntegrable (fun t => G (if t < m then t else t - m)) volume t0 m := (hG t0 m).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 e1)
  have j2 : IntervalIntegrable (fun t => G (if t < m then t else t - m)) volume m (t0 + m) := i2.congr fun t h => e2 t h
  refine ⟨j1.trans j2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals j1 j2, ← intervalIntegral.integral_congr_ae e1, ← intervalIntegral.integral_congr_ae (Eventually.of_forall e2), intervalIntegral.integral_comp_sub_right, sub_self, add_sub_cancel_right, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hG _ _) (hG _ _)]
theorem cnt_ii (w : Word) (l : List Timed) (R : Finset Site) (a b : ℝ) : IntervalIntegrable (fun t : ℝ => (count R (wordAt w l t) : ℝ)) volume a b := by
  refine (intervalIntegrable_const (c := (2 * R.card : ℝ))).mono_fun (word_meas w l R).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have := count_rng R (wordAt w l t)
  show |(count R (wordAt w l t) : ℝ)| ≤ |(2 * R.card : ℝ)|
  rw [abs_of_nonneg this.1, abs_of_nonneg (by positivity)]; exact this.2
section
variable {m n k l : ℕ} (hm : 2 ≤ m) {y : Site × ℝ} {w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {s : Fin k → ℝ} {e1 : Fin k → FreeEvent} {t : Fin l → ℝ} {e2 : Fin l → FreeEvent}
  {α β ω : Fin k → ℝ} (D : Dt m m w ts ev) (C : Cfg m y ts ev s e1 t e2 α β ω)
include hm D C
/-- the letters of the box history outside the moved intervals -/
theorem word_out {L : List Timed} (B : Bx m ev (bxS m y.1) L (psi m y ts ev s e1 α β)) {wr : Word} (hw : ∀ x ∈ bxS m y.1, wr x = wordAt w (bT m ts ev) y.2 (FHG.redT m x)) {u : ℝ} (hu : y.2 < u ∧ u < y.2 + m)
    (hb : ∀ j, ω j < |u - rr m y.2 (s j)|) {x : Site} (hx : x ∈ bxS m y.1) : wordAt wr (chron L) u x = wordAt w (bT m ts ev) (if u < m then u else u - m) (FHG.redT m x) := by
  refine bx_word hm D B C.ne (fun i j x h => C.ord i j x x h) hw C.y0 C.y1 hx hu fun i => ?_
  rcases C.psi_abs i x with h | ⟨j, h, h'⟩
  · rw [h]
  · have b := hb j; rw [h] at b
    have a := abs_le.1 h'
    rcases lt_abs.1 b with b | b <;> constructor <;> intro <;> linarith [a.1, a.2]
theorem occ_diff {L : List Timed} (B : Bx m ev (bxS m y.1) L (psi m y ts ev s e1 α β)) {wr : Word} (hw : ∀ x ∈ bxS m y.1, wr x = wordAt w (bT m ts ev) y.2 (FHG.redT m x)) :
    |(∫ u in y.2..(y.2 + m), (count (bxS m y.1) (wordAt wr (chron L) u) : ℝ)) - ∫ u in (0 : ℝ)..m, (count (bxS m (0, 0)) (wordAt w (bT m ts ev) u) : ℝ)| ≤ 4 * (m : ℝ) ^ 2 * ∑ j, ω j := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set G : ℝ → ℝ := fun u => (count (bxS m (0, 0)) (wordAt w (bT m ts ev) u) : ℝ) with hG
  obtain ⟨i1, e1⟩ := open_circle (G := G) C.y0 C.y1 fun a b => cnt_ii _ _ _ a b
  have i0 := cnt_ii wr (chron L) (bxS m y.1) y.2 (y.2 + m)
  have e1' : intervalIntegral G 0 (m : ℝ) volume = ∫ t in y.2..(y.2 + m), G (if t < m then t else t - m) := e1.symm
  rw [e1', ← intervalIntegral.integral_sub i0 i1]
  set Bd : Set ℝ := ⋃ j, Set.Icc (rr m y.2 (s j) - ω j) (rr m y.2 (s j) + ω j) with hBd
  have mB : MeasurableSet Bd := .iUnion fun j => measurableSet_Icc
  have vB : volume Bd ≤ ENNReal.ofReal (2 * ∑ j, ω j) := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ => by have := C.ω0 j; positivity]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have cd : ((bxS m y.1).card : ℝ) = (m : ℝ) ^ 2 := by rw [card_bxS]; push_cast; rfl
  have cd' : ((bxS m (0, 0)).card : ℝ) = (m : ℝ) ^ 2 := by rw [card_bxS]; push_cast; rfl
  have bd : ∀ u ∈ Set.Ioo y.2 (y.2 + m), ‖(count (bxS m y.1) (wordAt wr (chron L) u) : ℝ) - G (if u < m then u else u - m)‖ ≤ Bd.indicator (fun _ => 2 * (m : ℝ) ^ 2) u := fun u hu => by
    by_cases h : u ∈ Bd
    · rw [Set.indicator_of_mem h, Real.norm_eq_abs, abs_le]
      have a := count_rng (bxS m y.1) (wordAt wr (chron L) u); have b := count_rng (bxS m (0, 0)) (wordAt w (bT m ts ev) (if u < m then u else u - m))
      rw [cd] at a; rw [cd'] at b
      constructor <;> simp only [hG] <;> linarith [a.1, a.2, b.1, b.2]
    · rw [Set.indicator_of_notMem h, norm_le_zero_iff, sub_eq_zero]
      have hb : ∀ j, ω j < |u - rr m y.2 (s j)| := fun j => by
        by_contra h'; rw [not_lt, abs_le] at h'
        exact h (Set.mem_iUnion.2 ⟨j, by constructor <;> linarith [h'.1, h'.2]⟩)
      simp only [hG]; congr 1
      unfold count
      rw [← sum_red (by omega) y.1 fun x => (wordAt w (bT m ts ev) (if u < m then u else u - m) x).n]
      exact Finset.sum_congr rfl fun x hx => by rw [word_out hm D C B hw hu hb hx]
  have le : y.2 ≤ y.2 + m := by linarith
  rw [intervalIntegral.integral_of_le le, integral_Ioc_eq_integral_Ioo, ← Real.norm_eq_abs]
  have vI : volume (Set.Ioo y.2 (y.2 + m)) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioo y.2 (y.2 + (m : ℝ)))) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 vI⟩
  refine (norm_integral_le_of_norm_le ((integrable_const (2 * (m : ℝ) ^ 2)).indicator mB) ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall bd))).trans ?_
  rw [integral_indicator mB, setIntegral_const, smul_eq_mul]
  have : (volume.restrict (Set.Ioo y.2 (y.2 + (m : ℝ)))).real Bd ≤ 2 * ∑ j, ω j := by
    unfold Measure.real
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ => C.ω0 j)) ((Measure.restrict_apply_le _ _).trans vB)
  calc _ ≤ (2 * ∑ j, ω j) * (2 * (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring
end
end FH.DT
#print axioms FH.DT.occ_diff
