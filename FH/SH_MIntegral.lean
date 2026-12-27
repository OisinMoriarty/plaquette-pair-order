/-
  The abstract integral inequality incurs one Poisson factor for all crossing moves.
-/
import FH.SH_MWindow
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Sh FH.HX.Cu FH.R4
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {W : Pay} {K : ℝ≥0∞} {κ : FreeEvent → ℝ≥0∞} {R : Pieces ι} {U : ι → ℝ≥0∞}

theorem Split.integrate (D : Dv I B Q S) (h : Split Q I B S W R K κ)
    (hw : Borel W) (hm : ∀ i L u v, Borel (R i L u v))
    (hu : ∀ i ∈ I, ∀ L u v, mass (B i) (R i L u v) ≤ U i)
    {A : ℝ} (ha : 0 ≤ A) (hκ : ∑' ev, κ ev ≤ er A) :
    mass Q W ≤ (K * ∏ i ∈ I, (16 ^ (B i).sites.card * U i)) * er (Real.exp (A * Q.len)) := by
  have hl : Q.t0 < Q.t1 := by unfold Box.t1; linarith [Q.hlen]
  rw [mass,shuffleT (up_meas (assign W) hw) Q.t0 Q.t1 (Cr_meas I B)]
  have le : Q.t1 - Q.t0 = Q.len := by unfold Box.t1;ring
  rw [← le]
  refine le_trans ?_ (exp_sum κ hl ha hκ _)
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun e => ?_
  refine lintegral_mono_ae ((ae_restrict_iff' (Sx_meas _ _ n)).2
    ((ne_ae' D.cnt.countable).mono fun s hS hs => ?_))
  by_cases hc : ∀ i, Cr I B (s i) (e i)
  · rw [ind_t hc,one_mul]
    exact (h.window D hm hu hs hS hc).trans (le_of_eq (mul_right_comm _ _ _))
  · rw [ind_f hc,zero_mul]
    exact zero_le _

#print axioms Split.integrate
end FH.QG.SH.MF
