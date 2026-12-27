/- Positive linearity and order for the parent history functional. -/
import FH.J11_Frame
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J11
open FH FH.HX.Cu FH.HX.Cu.J9 FH.BR FH.QG.SH.MF Classical
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params}
  {lam : Record} {b h : V3_D} {n : ℕ}
  {ℓ L : List Ev} {u w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
open FH.J9 (hist Meas)

lemma weight_meas (hs : FH.KQ.Sup S Φ) (b : V3_D) (Q : Box) (lam : Record)
    (ev : Fin n → FreeEvent) :
    Measurable fun ts : Fin n → ℝ => weight S.P 0 b (PhiOn S.Φ Q .open_) Q
      lam.wlo lam.whi lam.timed ts ev := by
  rw [hs.1]
  exact FH.P.weight_meas hs.2.toPotOkM S.P 0 b Q .open_ lam.wlo lam.whi lam.timed ev

variable {f g : List Ev → ℝ≥0∞}

lemma hist_mono (h : ∀ l, f l ≤ g l) : hist S b Q lam f ≤ hist S b Q lam g :=
  ENNReal.tsum_le_tsum fun _ => ENNReal.tsum_le_tsum fun _ =>
    lintegral_mono fun _ => mul_le_mul_left' (h _) _

lemma hist_mul {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : List Ev → ℝ≥0∞) :
    hist S b Q lam (fun l => c * f l) = c * hist S b Q lam f := by
  unfold hist FHG.kernelF
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun e => ?_
  rw [← lintegral_const_mul' _ _ hc]
  exact lintegral_congr fun _ => mul_left_comm _ _ _

lemma hist_add (hs : FH.KQ.Sup S Φ) (hf : Meas f) (g : List Ev → ℝ≥0∞) :
    hist S b Q lam (fun l => f l + g l) = hist S b Q lam f + hist S b Q lam g := by
  unfold hist FHG.kernelF
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun e => ?_
  simp only [mul_add]
  exact lintegral_add_left ((weight_meas hs b Q lam e).mul (hf _ _)) _

lemma hist_const (c : ℝ) :
    hist S b Q lam (fun _ => er c) = er c * Zfree S b .open_ Q lam := by
  rw [← J9.hist_one,← hist_mul ENNReal.ofReal_ne_top]
  simp only [mul_one]

end FH.J11
#print axioms FH.J11.hist_add
#print axioms FH.J11.hist_mul
