/-
FH.Ts17_Placement. If the two traces and the frozen volume are within their bounds, exceptional placements are paid for by the cap and crowded-move average.
-/
import FH.Ts17_Suffices
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ts17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal



variable {c : Case} {w : Wit} {rk : RankRule} {fl : FreeList} {r : Cnd}
  {Cb c₀ κ₀ C e : ℝ} {X : Fixd}

open FH.Sv17 (cost cutoff Enough toll)

def calm (rk : RankRule) (c : Case) (h : MHist) (R : Box) : ℝ≥0∞ :=
  if FirstThree rk c h R ∧ ¬ test6 c.P (tol₀ c.P) c.H R (candRec rk h R) ∧
    trace rk c 1 h R ≤ cutoff c ∧ trace rk c ((cutoff c ^ 20)⁻¹) h R ≤ (cutoff c ^ 18)⁻¹ ∧
    coldCost c.P R (candRec rk h R) ≤ (R.s^(-10*c.P.σ) * TT c.P c.H R.s)/2
  then 1 else 0

theorem placed (hx : FixOk X) (same : SameP X.P₀ c.P) (hr : RankOk rk)
    (hw : U.WitOk rk w c Cb) (hκ : 0 < κ₀) (he : 0 < e)
    (rd : Ready c.P c.D c₀ 1 1)
    (funds : Enough c.P c.D) (rt : Rates c.P c.D (cutoff c))
    (pay : ∀ u, c.D/ratio c.P ≤ u →
      2*24576*C*(ratio c.P)^3 * c.D^(2*c.P.δ) ≤ (e*(8*κ₀)^3)*u^c.P.σ)
    (h : r.Ok c.P c.D c₀ κ₀ w.Q)
    (a : Support c w fl) (cp : (nFull w.Q w.G:ℝ) + cost c fl ≤ C*Qt17.scale c.P c.H c.D) :
    r.avg (calm rk c (w.h fl)) ≤ er e := by
  have d : 1 < c.D := by linarith [rd.big]
  have hd : 0 < c.D := by linarith
  have k := rd.k
  apply avg_upper (side_pos d k h) (hκ.trans_le h.2.2.2.1) h.2.2.1
  intro ph hp u hu
  have low : c.D/ratio c.P ≤ u := h.1.trans (side_min r hu)
  have high := h.2.1 u hu
  have len : 2 ≤ u := (show (2:ℝ) ≤ c.P.B by linarith [B_ge hx same]).trans (rd.low.trans low)
  have up : 0 < u := by linarith
  have bill := toll up ph r.x hw.graph.toGraphOk rk w.wall fl funds.1
  have lev := Qt17.lower_pos (H:=c.H) hd up k
  have op := bill.markov (fun _ _ => by split <;> positivity) (half_pos lev)
  have cv := op.raise (Qt17.threshold hd up k cp (pay u low))
  have h8 := h.2.2.2.2.1
  refine le_trans (transfer up hκ h.2.2.2.1 h8 cv
    (fun _ => by unfold calm;split <;> simp) ?_) ?_
  · intro v hv hb
    have box := R6.tb_cand ph r.x up le_rfl (by linarith : u ≤ 2*u) (subcube up h8 hv)
    have cube : (cand ph r.x u v).IsCube := ⟨box.lat,box.L.1,by norm_num [b₀];exact box.L.2,box.len⟩
    have deep : Deep w.Q (cand ph r.x u v) (c₀*c.D) := h.2.2.2.2.2 u hu ph v hp hv
    rw [if_pos (deep.room rd.dep)] at hb
    unfold calm
    exact if_neg fun ⟨f,no,one,tiny,q⟩ =>
      no (apply_tests hx same rt low high hr hw a cube (rd.low.trans low) f hb one tiny q)
  exact le_of_eq (congrArg er (by field_simp))

#print axioms placed
end FH.Ts17
