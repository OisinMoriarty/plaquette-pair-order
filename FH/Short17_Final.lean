/-
FH.Short17_Final. Expected occupancy cost, including the stronger N/64 threshold needed in the propagation bound.
-/
import FH.Short17_Exponential
import FH.Short17_Scales
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Short17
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

open FH.QG.SH.MF (anchor)
open FH.Hot8 (prize price Fits intensity bill_zero bill_nn)
variable {b : ℕ}
variable {Y : Fixd}
theorem mov_bound (hy : FixOk Y) (hm : U.MeasOk rk) (pr : Ins.Selection rk Y)
    (t : Case → ℕ) (lt : ∀ c, N c / 64 ≤ t c) :
  ∃ L > 0, ∀ {Df0 Cb CA q : ℝ} {ℓ : ℝ≥0∞} {md : Mode}
    {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}, 256 ≤ Df0 → 0 < q →
    U.WSqv rk Y Df0 Cb CA q ℓ md cs ws gg →
    ∀ᶠ n in atTop, (ws n).E rk (cs n) (fun fl => ∑' z : Cell,
      if t (cs n) < count (N (cs n)) fl z then
        er ((count (N (cs n)) fl z : ℝ) * Real.log (count (N (cs n)) fl z)) else 0) ≤
      er (L * (cs n).D ^ (2 * (cs n).P.δ) * (ws n).A (cs n) (gg n)) := by
  obtain ⟨L,l,p⟩ := pr
  refine ⟨4*(L+2),by positivity,?_⟩
  intro Df0 Cb CA q ℓ md cs ws gg hd hq hw
  have z := hw.sq.old.top
  filter_upwards [p hd hq hw,FM8.control_ev hy (by linarith) hq hw,z.eventually_ge_atTop 256,
    scales hy.g11.1 hw.sq.old] with i a y d v
  have x := hw.sq.old.pri i
  have u := hw.ok i
  have le : cut (cs i) ≤ (t (cs i):ℝ) := by unfold cut;exact_mod_cast lt (cs i)
  have h : Fits (big (cs i)) (t (cs i):ℝ) (intensity (cs i)) :=
    ⟨v.2.one,v.2.pos,v.2.ln.trans le,fun n p => v.2.gain n (le.trans_lt p)⟩
  have b := exponential a u.cube.1 u.cube.2 d v.1 h
  have hs : 0 ≤ (cs i).P.σ := by rw [x.same.2.2.1];exact hy.g11.1.le
  have f := GX8.mean_linear (f:=total (N (cs i)) (t (cs i))) y hm x.c11 (hw.evm i)
    (by norm_num : (0:ℝ)<4) d hs (U.gg_nn hw hq (by linarith)) l.le
    (u.cube.1.2.2.2.trans u.cube.2) b
  rw [GX8.funds,← mul_assoc] at f
  simp only [total_er,Nat.cast_lt] at f
  exact f

theorem tight_of (hy : FixOk Y) (hm : U.MeasOk rk) (pr : Ins.Selection rk Y) : Tight rk Y :=
  mov_bound hy hm pr (fun c => N c / 64) (fun _ => le_rfl)

theorem crowd_of (hy : FixOk Y) (hm : U.MeasOk rk) (pr : Ins.Selection rk Y) : Crowd rk Y :=
  mov_bound hy hm pr N (fun _ => Nat.div_le_self _ _)

#print axioms tight_of
#print axioms crowd_of
end FH.Short17
