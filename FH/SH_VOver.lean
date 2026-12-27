/-
  When a refined cell fails the slope test, its full anchor is affordable from the discrepancy at that cell.
-/
import FH.SH_VBill
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


variable {n : ℕ} {U W : V → V} {q : V → ℝ} {c C M Λ δ : ℝ} {D : V → ℝ}

def factor (M δ : ℝ) := 1 + 4 * M^2 / δ^2
def rate (Λ M δ : ℝ) := 16 * Λ * factor M δ

theorem rate_ge (hΛ : 0 ≤ Λ) : 8*Λ ≤ rate Λ M δ := by
  have h : 1 ≤ factor M δ := le_add_of_nonneg_right (by positivity)
  exact (show 8*Λ ≤ 16*Λ by linarith).trans (le_mul_of_one_le_right (by positivity) h)
theorem rate_nn (hΛ : 0 ≤ Λ) : 0 ≤ rate Λ M δ :=
  (show 0 ≤ 8*Λ by positivity).trans (rate_ge hΛ)

theorem over (hw : L2v Q W) (hu : L2v Q U) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (k : Cx n) {v : V} (hv : nE v ≤ M) (he : wt n * δ^2 ≤ 4 * err W k v) :
    Λ * (4 * err W k 0) ≤ rate Λ M δ * err U k v + rate Λ M δ * localEn W U k := by
  have hf : 0 ≤ factor M δ := by unfold factor; positivity
  have hv' : wt n * M^2 ≤ 4*M^2/δ^2*err W k v := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact (by ring : wt n * M^2 * δ^2 = wt n * δ^2 * M^2).le.trans
      ((mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans (by ring_nf;exact le_rfl))
  have h1 : err W k 0 ≤ 2 * factor M δ * err W k v := by
    unfold factor
    linarith only [err_bound hw k hv,hv']
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (err_split hw hu k v) (by positivity))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 4))
    hΛ).trans (by unfold rate;ring_nf;exact le_rfl)

theorem absent (hw : L2v Q W) (hu : L2v Q U) (hΛ : 0 ≤ Λ) (hi : IntegrableOn D Q)
    (k : Cx n) (h : ∀ x ∈ cell n k, 8*Λ * FHE.sq (U x) ≤ D x) :
    Λ * (4 * err W k 0) ≤ bill D k + rate Λ M δ * localEn W U k := by
  have h1 := mul_le_mul_of_nonneg_left (err_split hw hu k 0) hΛ
  have h2 := bill_none hu hi k h
  have h3 := mul_le_mul_of_nonneg_right (rate_ge (M:=M) (δ:=δ) hΛ) (local_nn W U k)
  linarith only [h1,h2,h3]

theorem offered (h : FHE.E1 q c C) (hw : L2v Q W) (hu : L2v Q U) (hΛ : 0 ≤ Λ)
    (hδ : 0 < δ) (hi : IntegrableOn D Q) (k : Cx n) (a : Slope q M)
    (h' : ∀ x ∈ cell n k, price (rate Λ M δ) (8*Λ) (some a) (U x) ≤ D x) :
    (4 * err W k a.v ≤ wt n * δ^2 ∧
      wt n * FHE.conj q a.v ≤ bill D k + rate Λ M δ * localEn W U k) ∨
    Λ * (4 * err W k 0) ≤ bill D k + rate Λ M δ * localEn W U k := by
  have hb := bill_some hu hi k a h'
  rcases le_total (4 * err W k a.v) (wt n * δ^2) with he|he
  · exact Or.inl ⟨he,((le_add_of_nonneg_right
      (mul_nonneg (rate_nn hΛ) (err_nn ..))).trans hb).trans
      (le_add_of_nonneg_right (mul_nonneg (rate_nn hΛ) (local_nn ..)))⟩
  · exact Or.inr ((over hw hu hΛ hδ k a.cap he).trans (add_le_add
      ((le_add_of_nonneg_left (mul_nonneg (wt_pos n).le (FHE.conj_nn h _))).trans hb) le_rfl))

#print axioms over
#print axioms absent
#print axioms offered
end FH.QG.SH.VF
