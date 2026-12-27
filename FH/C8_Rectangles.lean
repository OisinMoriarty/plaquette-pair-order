/-
Signed flux and sharp incidence bounds for every shifted rectangle, including the smallest admitted scale.
-/
import FH.C8_Rate
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
open Classical
variable {f : Face} {w r : Record} {W : Box} {a ω : ℝ} {v : V3_D} {T : Tile} {j : ℕ} {hk : 5 ≤ k}
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile)
variable {y : N3}
variable {d : CoreDatum} {ts : Fin d.n → ℝ} {lam : Record} {Qc : Box} {b : Action}
  {L L' : List Action} {t : ℝ}
open FH.QG.SH.B (old layer)
variable {x : Site} {E : List Ev} {W₀ : ℝ → Word}
open FH.QG.SH.B (Good amount mem_layer mem_old)
variable {Pal : Palette} {l : Face → ℝ}
variable {J : ℕ} {κ R A U : ℝ}
variable {Cm U₀ w₁ : ℝ}
variable {y₁ : ℝ}


theorem Sample.fl (m : Sample Q P T l J R)
    (h : Rate P κ R (l T.f) Cm A) (hc : Clip Q W T J) (hs : Shape W κ T)
    (hw : 1 ≤ T.width W) :
    |m.val W| ≤ A * T.width W ^ 2 + Cm * (1 + T.width W * Real.log (2+T.width W)) := by
  let n := (T.width W + (256+κ))/(P.B-257)+2
  have bp : 0 < (P.B:ℝ)-257 := by linarith [h.b8]
  have b {x : ℝ} (h₁ : 0 ≤ x) (h₂ : |x - T.width W| ≤ 256+κ) :
      x / (R-257)+2 ≤ n := by
    unfold n;gcongr <;> linarith [(abs_le.mp h₂).2,h.low,h.k0]
  exact (m.reg.bd hc.x hc.y (b (sub_nonneg.mpr hc.x) hs.x)
    (b (sub_nonneg.mpr hc.y) hs.y)).trans (h.fl hw m.cap rfl)

namespace CopyR
variable (h : CopyR Q lam W w T.f)
include h
theorem sharp (ht : T ∈ tilesAt T.j) (hf : T.f.temporal = false)
    (nq : NQ Q κ J R) (hj : J = lastLevel P.B Q.s)
    (hr : Regular Pal P Q lam l) (rate : Rate P κ R (l T.f) Cm A)
    (hc : Clip Q W T J) (hs : Shape W κ T) (hw : 1 ≤ T.width W) :
    (KP W w T : ℝ) ≤ (A + 6 * ((P.B:ℝ)^2)⁻¹) * T.width W^2 +
      Cm*(1 + T.width W*Real.log (2+T.width W)) := by
  have hr' := ri_lat nq hj hr hf
  have b : (0:ℝ) < P.B := by linarith [rate.b8]
  have bp : 0 < P.B := by exact_mod_cast b
  obtain ⟨p,q⟩ := nq.span bp rate.bdiv rate.low T.f
  have step {x : ℝ} (h₁ : |x - T.width W| ≤ 256+κ) :
      (x+κ)/P.B+2 ≤ (T.width W + (256+κ+κ))/P.B+2 := by
    refine add_le_add_right (div_le_div_of_nonneg_right ?_ b.le) _
    linarith [(abs_le.mp h₁).2]
  rw [h.count ht]
  exact (rect_cnt_span p q b rate.k0 hr'.1.gA hr'.1.gC hr'.1.hp hr'.2 hr'.1.K0
    hc.x hc.y (step hs.x) (step hs.y)).trans (rate.count hw)
end CopyR
end FH.C8
#print axioms FH.C8.CopyR.sharp
#print axioms FH.C8.Sample.fl

