/- Uniform smallness and transfer of properties of the actual open
   prefix. The threshold is set before the torus cutoff, and the
   statement is only eventual in the working side. -/
import FH.R8_GSel
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R8
open FH FH.DR FH.T.U FH.T.U.X
open FHG (Model Fix3 Par Thr InI Sub Pref prm HC)
open FH.T (pull XF caseOf tDf)

variable {rk : RankRule} {M : Model} {F : Fix3} {h : HC}
  {e2s s₀ d0 δ : ℝ} {t : Thr} {P₀ : Params} {c : DConst}

theorem eventual_small {Y : Potential → Prop}
    (small : 0 < δ) (ht : 1/δ ≤ t.Df0)
    (model : ∀ F q μ L, Y (fun X x => Pref M F q μ L X x [])) :
    ∃ D₁ : ℝ, ∀ S D, StateOk P₀ c S →
      Tori (G14Exact rk M F h e2s t s₀ d0) c S D →
      D₁ ≤ D → Y S.Φ ∧ S.P.ε₀ ≤ δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt d0
  let m := b₀ * (n + 1)
  have hm : (n : ℝ) + 1 ≤ m := by
    unfold m b₀
    push_cast
    linarith
  have m0 : 0 < m := by unfold m b₀; positivity
  refine ⟨2 * (m : ℝ), fun S D hS hO d => ?_⟩
  have m1 : (m : ℝ) ≤ (1 - c.cgap) * D := by
    have p : 0 ≤ D := le_trans (by positivity) d
    nlinarith [mul_le_mul_of_nonneg_right hS.d1.gap.2 p]
  obtain ⟨q, μ, v, L, L₁, p, H, Ha, e, ml, hpr, _⟩ :=
    hO m (dvd_mul_right _ _) m0 m1 (by linarith)
  have hh := hpr.1
  have b := (div_le_iff₀ small).mp (ht.trans hh.Df.1)
  rw [e]
  refine ⟨model F q μ L,?_⟩
  change q.ε₀ ≤ δ
  exact le_of_mul_le_mul_right (hh.e0.2.2.trans
    (by rw [mul_comm]; exact b)) (one_pos.trans_le hh.Df.2)

end FH.R8
#print axioms FH.R8.eventual_small
