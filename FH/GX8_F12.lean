/-
FH.GX8_F12. Inequality (F12) in Lemma F.8 on the repaired witness sequences.
-/
import FH.GX8_Combine
import FH.GX8_Linear
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.GX8
open FH FH.U FH.BP FH.HX.Cu FH.DR
open Classical
local notation "er" => ENNReal.ofReal

open FH.HX.Sh (ms MM Sx ms_list Sx_meas ind_t ind_f)
open FH.J17 (Legal)
variable {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    {Q : Box} {P : Params} {M : List Ev} {T r : ℝ} {c : Case} {w : Wit}
    {rk : RankRule} {D C γ : ℝ} {L : List ℝ}

variable {Y : Fixd} {X : FHG.Fix3} {rk₀ : FH.B.RankRule}
   {Df0 Cb CA q Cs ps : ℝ} {ℓ : ℝ≥0∞} {md : Mode} {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}

open FH.T
def Gaps (rk : RankRule) (Y : Fixd) : Prop :=
  ∃ L > 0, ∀ {Df0 Cb CA q : ℝ} {ℓ : ℝ≥0∞} {md : Mode}
    {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}, 256 ≤ Df0 → 0 < q →
    U.WSqv rk Y Df0 Cb CA q ℓ md cs ws gg →
    ∀ᶠ n in atTop, (ws n).E rk (cs n) (fun fl => er (
      ((gaps (moveTimes fl)).map fun g => logp (qp (cs n).P (cs n).D / g)).sum +
      ((moveTimes fl).map fun t => logp (qp (cs n).P (cs n).D /
        Metric.infDist t (capList (cs n).P (cs n).D (ws n).Q))).sum)) ≤
      er (L * (cs n).D ^ (2 * (cs n).P.δ) * (ws n).A (cs n) (gg n))

theorem gaps_of (hy : FixOk Y) (hm : U.MeasOk rk) (pr : Ins.Selection rk Y) : Gaps rk Y := by
  obtain ⟨L,l,p⟩ := pr
  refine ⟨4*(L+2),by positivity,?_⟩
  intro Df0 Cb CA q ℓ md cs ws gg hd hq hw
  have z := hw.sq.old.top
  filter_upwards [p hd hq hw,FM8.control_ev hy (by linarith) hq hw,z.eventually_ge_atTop 256,
    Ins.intensity_seq one_pos hw.sq.old,z.eventually (small hy)] with i a y d v s
  have x := hw.sq.old.pri i
  have u := hw.ok i
  have k : 0 < (cs i).P.K := by rw [x.same.2.2.2.2.2.2.2.2.2];have := hy.kk.2.1;omega
  have same : bound (cs i).P (cs i).D = bound Y.P₀ (cs i).D := by
    unfold bound size;rw [ratio_same x.same,x.same.2.2.1]
  rw [Real.rpow_one] at v
  rw [← same] at s
  have b := exponential a k u.cube.1 u.cube.2 d v s
  have hs : 0 ≤ (cs i).P.σ := by rw [x.same.2.2.1];exact hy.g11.1.le
  have f := mean_linear (f:=charge (cs i).P (cs i).D (ws i).Q) y hm x.c11 (hw.evm i)
    (by norm_num : (0:ℝ)<4) d hs (U.gg_nn hw hq (by linarith)) l.le
    (u.cube.1.2.2.2.trans u.cube.2) b
  rw [funds,← mul_assoc] at f
  exact f

theorem item [FHGR.U.Item3] {D : FH.HI.Local} (hr : BR.RankLoc rk₀)
    (hm : U.MeasOk (FH.W.rkF rk₀)) (hD : D.Good) (pref) (hf : FHGR.U.Adm3 X)
    (ht : X.X.P₀.τ = D.τ) (hc : 0 < Cs) (hp : 0 < ps)
    (st : FH.T.U.StdAt (FH.P.modelP D pref) Cs ps) : Gaps (FH.W.rkF rk₀) (XF X Cs ps) :=
  gaps_of (XF_ok hf.ok hc hp) hm (Ins.item hr hm hD pref hf ht hc hp st)
#print axioms item
end FH.GX8
