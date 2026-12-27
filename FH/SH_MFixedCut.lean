/-
  Marked analogue of B.7(2) for the original constant-field Zw, without a minimum width or arithmetic condition on time seams.
-/
import FH.SH_MDisplacement
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {G : Graph} {lam : Record} {ℓ L : List Ev}

open FH.BR
variable {rk : RankRule} {c : Case} {E : ExtM} {Fl : List Flag} {Fi : ι → List Flag}
variable {fee : ℝ} {b : Fin 3 → ℝ}

theorem zw_cut (hm : FH.U.MeasOk rk) (D : Dv I B Q S)
    (hΦ : FH.U.PotOkM c.P.ε₀ c.Φ) (he : FH.U.ExtOk E Q lam) (hw : Unrestr Q lam)
    (hG : FH.GraphOk Q G) (hb : n3 b ≤ 1) (hr : ∀ e, Full Q G e → 24 ≤ (G.edge e).charge)
    (hf : Retain I B Fl Fi fee)
    {Cs : Finset Site}
    (hC : ∀ t ev, Q.t0 < t → t < Q.t1 → t ∉ S → ev.ok Q.sites → Cr I B t ev → ev ∈ evs Cs)
    {U : ι → ℝ≥0∞} (hu : ∀ i ∈ I, ∀ r, Unrestr (B i) r →
      Zw rk c.P c.g b c.Φ .open_ (B i) r G c.H (Fi i) (fun _ => 1) ≤ U i) :
    Zw rk c.P c.g b c.Φ E Q lam G c.H Fl (fun _ => 1) ≤
      er (Real.exp (cutFee c I B Q Cs fee)) * ∏ i ∈ I, U i := by
  have hp : plain lam := fun a ha => (hw a ha).1
  rw [← fixed_mass rk c E Q hp]
  refine cut hm D hΦ he hw (fixed_add _ _ _) (fixed_meas _ _ _) ?_ hf ?_ hC ?_
  · intro e he
    exact (le_abs_self _).trans ((displacement_le hG hb e).trans (hr e he))
  · intro y _ _ h
    exact (le_abs_self _).trans ((move_le h b).trans hb)
  · intro i hi r hr
    rw [fixed_mass rk c _ _ (show plain r from fun a ha => (hr a ha).1)]
    exact hu i hi r hr

#print axioms cut
#print axioms zw_cut
end FH.QG.SH.MF
