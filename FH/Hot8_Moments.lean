/-
FH.Hot8_Moments. All three conclusions of F.8 for the corrected witness sequences, with one common constant.
-/
import FH.Hot8_F11
import FH.FM8_First
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Hot8
open FH FH.U FH.BP FH.HX.Cu FH.DR
open Classical
local notation "er" => ENNReal.ofReal

open FH.HX.Sh (ms MM Sx ms_list Sx_meas ind_t ind_f)
open FH.J17 (Legal)
variable {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    {Q : Box} {P : Params} {M : List Ev} {T r : ℝ} {c : Case} {w : Wit}
    {rk : RankRule} {D C γ : ℝ} {L : List ℝ}

open FH.HX.Sh (J MM.indmul J_congr J_classes ms_forall)
open FH.DT.Charge (card_ms card_mm)
variable {I S : Finset Cell} {z z' : Cell} {t : ℝ} {e : FreeEvent}
    {M' : Multiset Ev} {F : Cell → ℕ → ℝ≥0∞}
variable {Y : Fixd} {X : FHG.Fix3} {rk₀ : FH.B.RankRule}
   {Df0 Cb CA q Cs ps : ℝ} {ℓ : ℝ≥0∞} {md : Mode} {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}

open FH.T
def Moments (rk : RankRule) (Y : Fixd) : Prop :=
  ∀ CA : ℝ, ∃ C > 0, ∀ {Df0 Cb q : ℝ} {ℓ : ℝ≥0∞} {md : Mode}
    {c : ℕ → Case} {w : ℕ → Wit} {gg : ℕ → ℝ}, 256 ≤ Df0 → 0 < q →
    U.WSqv rk Y Df0 Cb CA q ℓ md c w gg → ∀ᶠ n in atTop,
  (w n).E rk (c n) (fun fl => (nMoves fl : ℝ≥0∞)) ≤ er (C * (c n).D ^ 3) ∧
  (w n).E rk (c n) (fun fl => ∑' z : Cell, if (c n).D ^ (2 * (c n).P.σ) < nCell fl z then
      er (nCell fl z * Real.log (nCell fl z)) else 0) ≤ er (C * (c n).D ^ (2 * (c n).P.δ) * (w n).A (c n) (gg n)) ∧
  (w n).E rk (c n) (fun fl => er (((gaps (moveTimes fl)).map fun g => logp (qp (c n).P (c n).D / g)).sum +
      ((moveTimes fl).map fun t => logp (qp (c n).P (c n).D / Metric.infDist t (capList (c n).P (c n).D (w n).Q))).sum)) ≤
    er (C * (c n).D ^ (2 * (c n).P.δ) * (w n).A (c n) (gg n))


theorem moments (hy : FixOk Y) (hm : U.MeasOk rk) (pr : Ins.Selection rk Y) : Moments rk Y := by
  obtain ⟨L,hL,p⟩ := crowd_of hy hm pr
  obtain ⟨H,hH,b⟩ := GX8.gaps_of hy hm pr
  intro CA
  let B := 24 * (FM8.cubic Y CA + 1)
  let C := max B (max L H)
  have b1 : B ≤ C := le_max_left _ _
  have b2 : L ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have b3 : H ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hL.trans_le b2,?_⟩
  intro Df0 Cb q ℓ md cs ws gg hd hq hw
  filter_upwards [FM8.first hy hm (by linarith) hq hw,p hd hq hw,b hd hq hw,
    hw.sq.old.top.eventually_ge_atTop 1] with i a u v d
  have d0 := one_pos.trans_le d
  have g0 : 0 ≤ gg i := U.gg_nn hw hq (by linarith)
  have w0 : 0 ≤ (ws i).A (cs i) (gg i) := by unfold Wit.A;positivity
  refine ⟨?_,u.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b2 (by positivity)) w0)),
    v.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b3 (by positivity)) w0))⟩
  refine le_trans ?_ (a.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right b1 (by positivity))))
  apply E_mono
  intro fl
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
  exact_mod_cast (show nMoves fl ≤ fl.1 by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      (Finset.card_filter_le (Finset.univ : Finset (Fin fl.1)) (fun i => (fl.2.2 i).isPin = false)))

theorem f8 [FHGR.U.Item3] {D : FH.HI.Local} (hr : BR.RankLoc rk₀)
    (hm : U.MeasOk (FH.W.rkF rk₀)) (hD : D.Good) (pref) (hf : FHGR.U.Adm3 X)
    (ht : X.X.P₀.τ = D.τ) (hc : 0 < Cs) (hp : 0 < ps)
    (st : FH.T.U.StdAt (FH.P.modelP D pref) Cs ps) : Moments (FH.W.rkF rk₀) (XF X Cs ps) :=
  moments (XF_ok hf.ok hc hp) hm (Ins.item hr hm hD pref hf ht hc hp st)
#print axioms moments
#print axioms f8
end FH.Hot8
