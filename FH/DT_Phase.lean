/-
The integration over a time placement is the phase integral of the sum over the mesh. At each fixed phase, ties have zero measure for the actual histories.
-/
import FH.DT_PanelTotal
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Net
open Classical
open Mesh
variable {m L : ℕ} [NeZero m] [NeZero L] {t u : ℝ} {P : Params} {h : THist} {i k s : ℕ}

variable {j a b : ℕ} {o x : ℤ} {z : Site} {hm : 0 < m} {f : Face}

variable {N : ℕ} {y : Site} {U : ℕ → ℝ}

variable {Φ : ℕ → History → ℝ} {w : V3_D} {F : Test}

theorem ae_clear (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (w : Word) (n : ℕ)
    (ev : Fin n → FreeEvent) : ∀ᵐ ts : Fin n → ℝ, Clear m L t (tH w ts ev) := by
  have k (j : Fin n) (i : ℕ) : ∀ᵐ ts : Fin n → ℝ, ts j ≠ time m L t i := by
    rw [ae_iff]
    simp only [not_not,volume_pi]
    exact Measure.pi_hyperplane (fun _ : Fin n => (volume : Measure ℝ)) j _
  have b : ∀ᵐ ts : Fin n → ℝ, ∀ j i, ts j ≠ time m L t i :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun i => k j i
  refine b.mono (fun ts h e he i _ => ?_)
  obtain ⟨j,rfl⟩ := List.mem_ofFn.1 he
  exact h j i

theorem zf_clear (hd : b₀ ∣ m) (hm : 0 < m) (L : ℕ) [NeZero L] (t : ℝ)
    {X Y : THist → ℝ≥0∞} (k : ∀ h, RegT m (0,0) h → Clear m L t h → X h ≤ Y h) :
    ZperF P Φ m w X ≤ ZperF P Φ m w Y := by
  let Z := fun h => if Clear m L t h then X h else 0
  refine le_trans (b:=ZperF P Φ m w Z) ?_ (zf_reg hd hm fun h r => by
    unfold Z; split
    next e => exact k h r e
    exact zero_le _)
  rw [zperF_eq,zperF_eq]
  refine Finset.sum_le_sum fun u _ => ENNReal.tsum_le_tsum fun n =>
    ENNReal.tsum_le_tsum fun ev => lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_clear m L t (w0 m u) n ev)] with ts a
  rw [show Z (tH (w0 m u) ts ev) = X (tH (w0 m u) ts ev) from if_pos a]

def denom (m L : ℕ) := ((m/b₀:ℕ):ℝ)^2 * L
def phases (m L : ℕ) (z : Site) (t : ℝ) (F : Test) (h : THist) :=
  ∑ q ∈ offsets m L, F (sampling m L z t q) h

theorem phase_eq (L : ℕ) [NeZero L] (ms : MeasT Φ m) (hf : JM F) (z : Site) :
    mix P Φ m w z F =
      (∫⁻ t in Set.Ico 0 (dt m L), ZperF P Φ m w (phases m L z t F)) / er (denom m m) := by
  let G := fun q t => ZperF P Φ m w (F (sampling m L z t q))
  have e (t : ℝ) : ZperF P Φ m w (phases m L z t F) = ∑ q ∈ offsets m L, G q t :=
    zf_sum ms _ (fun q => F (sampling m L z t q)) (fun q _ => hf.hm _)
  have hG (q : Idx) : Measurable (G q) := by
    have g : Measurable fun t => time m L t q.2.2 := measurable_id.add_const ((q.2.2:ℝ)*dt m L)
    let f := fun r => ZperF P Φ m w (F (shifted z q.1 q.2.1,r))
    have a : Measurable f := hf.zf_meas ms (shifted z q.1 q.2.1)
    have b := a.comp g
    simp only [Function.comp_def,f] at b
    unfold G sampling
    exact b
  simp_rw [e]
  rw [lintegral_finset_sum _ (fun q _ => hG q)]
  unfold mix meanPl offsets
  rw [Finset.sum_product]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ => ?_
  have f := ico_split (hf.zf_meas (P:=P) (b:=w) ms (shifted z i j)) (positive m L) L
  rw [period] at f
  exact f.symm

theorem phase_bound (hd : b₀ ∣ m) (hm : 0 < m) (L : ℕ) [NeZero L]
    (ms : MeasT Φ m) (hf : JM F) (z : Site) {X : ℝ≥0∞}
    (a : ∀ t ∈ Set.Ico 0 (dt m L), ZperF P Φ m w (phases m L z t F) ≤ er (denom m L)*X) :
    mix P Φ m w z F ≤ X := by
  rw [phase_eq L ms hf z,ENNReal.div_le_iff (ENNReal.ofReal_pos.2 (show 0 < denom m m from pl_pos hd hm)).ne'
    ENNReal.ofReal_ne_top]
  refine le_trans (lintegral_mono_ae (g:=fun _ => er (denom m L)*X)
    ((ae_restrict_mem measurableSet_Ico).mono fun t ht => a t ht)) ?_
  rw [setLIntegral_const,Real.volume_Ico,sub_zero,mul_comm (er (denom m L)),mul_assoc,
    ← ENNReal.ofReal_mul (by unfold denom; positivity)]
  unfold denom
  rw [mul_assoc _ (L:ℝ),period]
end Net
end FH.DT
#print axioms FH.DT.Net.zf_clear
#print axioms FH.DT.Net.phase_bound

