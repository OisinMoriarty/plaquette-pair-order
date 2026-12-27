/-
Cost of ignoring the inserted graph markers in the ordinary interaction.
The graph's prescribed nodes and explicit source factor remain in the weight.
-/
import FH.Marks_Incidence
import FH.Marks_Erase
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Prim
open FH.R6.CN Classical
open FHG (er FreeList)

theorem wt_le (P : Params) (g : ℝ) (Q : Box) (w w' : Word) (L : List Timed)
    {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) {φ ψ : History → ℝ} {C : ℝ}
    (h : ∀ ω, φ ω ≤ C + ψ ω) :
    weight P g 0 φ Q w w' L ts ev ≤
      er (Real.exp C) * weight P g 0 ψ Q w w' L ts ev := by
  unfold weight
  dsimp only
  split_ifs
  · rw [ENNReal.ofReal_mul' (Real.exp_pos _).le, ENNReal.ofReal_mul' (Real.exp_pos _).le,
      mul_left_comm (er _),er,← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) (zero_le _)
    linarith [h ⟨w, allActs L ts ev⟩]
  · simp

theorem kernel_le (P : Params) (g : ℝ) (Q : Box) (w w' : Word) (L : List Timed)
    (f : FreeList → ℝ≥0∞) {φ ψ : History → ℝ} {C : ℝ} (h : ∀ ω, φ ω ≤ C + ψ ω) :
    FHG.kernelF P g 0 φ Q w w' L f ≤
      er (Real.exp C) * FHG.kernelF P g 0 ψ Q w w' L f := by
  unfold FHG.kernelF
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ts => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (wt_le P g Q w w' L ts ev h) (zero_le _)

/-- Graph weight with the additional markers removed solely from PhiOnM. -/
def Zplain (P : Params) (g : ℝ) (Φ : FHG.MPot) (ext : FHG.ExtM)
    (Q : Box) (lam : Record) (G : FHG.Graph) (f : FreeList → ℝ≥0∞) :=
  er (g ^ FHG.nSrc Q G) * FHG.kernelF P g 0 (FHG.PhiOnM Φ Q ext []) Q lam.wlo lam.whi
    (FHG.presG Q lam G) f

theorem zplain_cost {s : Data} {k : ℕ} (hv : s.Valid) (prev : ∀ j < k, s.Good j)
    (Q : Box) (ext : FHG.ExtM) (G : FHG.Graph) (h : FHGR.U.NoIso G)
    (lam : Record) (f : FreeList → ℝ≥0∞) :
    Zplain s.P s.g (s.Φ k) ext Q lam G f ≤ er (Real.exp ((G.E : ℝ)/10)) *
      FHG.ZG s.P s.g 0 (s.Φ k) ext Q lam G f := by
  have hz : FHG.edgeX Q 1 G (fun _ => 0) = 0 := by simp [FHG.edgeX]
  rw [Zplain,FHG.ZG,hz,Real.exp_zero,mul_one,mul_left_comm (er (Real.exp _))]
  refine mul_le_mul_of_nonneg_left (kernel_le _ _ _ _ _ _ _ fun ω => ?_) (zero_le _)
  linarith [(abs_le.mp (graph_shift hv prev Q ext G h ω)).1]

end FH.RiskH.Prim
#print axioms FH.RiskH.Prim.zplain_cost

