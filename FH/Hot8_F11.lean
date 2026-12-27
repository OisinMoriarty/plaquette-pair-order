/-
FH.Hot8_F11. Equation (F11) of Lemma F.8 for the corrected sequences, including reverse moves and optional free pins.
-/
import FH.Hot8_Exponential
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
def Crowd (rk : RankRule) (Y : Fixd) : Prop :=
  ∃ L > 0, ∀ {Df0 Cb CA q : ℝ} {ℓ : ℝ≥0∞} {md : Mode}
    {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}, 256 ≤ Df0 → 0 < q →
    U.WSqv rk Y Df0 Cb CA q ℓ md cs ws gg →
    ∀ᶠ n in atTop, (ws n).E rk (cs n) (fun fl => ∑' z : Cell,
      if (cs n).D ^ (2 * (cs n).P.σ) < nCell fl z then
        er (nCell fl z * Real.log (nCell fl z)) else 0) ≤
      er (L * (cs n).D ^ (2 * (cs n).P.δ) * (ws n).A (cs n) (gg n))

theorem crowd_of (hy : FixOk Y) (hm : U.MeasOk rk) (pr : Ins.Selection rk Y) : Crowd rk Y := by
  obtain ⟨L,l,p⟩ := pr
  refine ⟨4*(L+2),by positivity,?_⟩
  intro Df0 Cb CA q ℓ md cs ws gg hd hq hw
  have z := hw.sq.old.top
  filter_upwards [p hd hq hw,FM8.control_ev hy (by linarith) hq hw,z.eventually_ge_atTop 256,
    scales hy.g11.1 hw.sq.old] with i a y d v
  have x := hw.sq.old.pri i
  have u := hw.ok i
  have b := exponential a u.cube.1 u.cube.2 d v
  have hs : 0 ≤ (cs i).P.σ := by rw [x.same.2.2.1];exact hy.g11.1.le
  have f := GX8.mean_linear (f:=total (limit (cs i))) y hm x.c11 (hw.evm i)
    (by norm_num : (0:ℝ)<4) d hs (U.gg_nn hw hq (by linarith)) l.le
    (u.cube.1.2.2.2.trans u.cube.2) b
  rw [GX8.funds,← mul_assoc] at f
  simp only [total_er] at f
  exact f

theorem item [FHGR.U.Item3] {D : FH.HI.Local} (hr : BR.RankLoc rk₀)
    (hm : U.MeasOk (FH.W.rkF rk₀)) (hD : D.Good) (pref) (hf : FHGR.U.Adm3 X)
    (ht : X.X.P₀.τ = D.τ) (hc : 0 < Cs) (hp : 0 < ps)
    (st : FH.T.U.StdAt (FH.P.modelP D pref) Cs ps) : Crowd (FH.W.rkF rk₀) (XF X Cs ps) :=
  crowd_of (XF_ok hf.ok hc hp) hm (Ins.item hr hm hD pref hf ht hc hp st)
#print axioms item
end FH.Hot8
