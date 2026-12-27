/-
FH.Qt17_Placement. With a cutoff on the F.8 gap sum, test 4 fails after the first three tests with probability at most e.
-/
import FH.Qt17_Uniform
import FH.Qt17_Pass
import FH.Qt17_Shift
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Qt17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal

variable {c : Case} {w : Wit} {rk : RankRule} {fl : FreeList} {r : Cnd}
  {Cb c₀ κ₀ C e : ℝ} {X : Fixd}

def cost (c : Case) (w : Wit) (fl : FreeList) :=
  total (qp c.P c.D) (capList c.P c.D w.Q) (moveTimes fl)

theorem placed (hx : FixOk X) (same : SameP X.P₀ c.P) (hr : RankOk rk)
    (hw : U.WitOk rk w c Cb) (hκ : 0 < κ₀) (he : 0 < e)
    (rd : Ready c.P c.D c₀ 1 1)
    (pay : ∀ u, c.D/ratio c.P ≤ u →
      2*24576*C*(ratio c.P)^3 * c.D^(2*c.P.δ) ≤ (e*(8*κ₀)^3)*u^c.P.σ)
    (h : r.Ok c.P c.D c₀ κ₀ w.Q)
    (a : Support c w fl) (cp : cost c w fl ≤ C*scale c.P c.H c.D) :
    r.avg (fail rk c (w.h fl)) ≤ er e := by
  have d : 1 < c.D := by linarith [rd.big]
  have hd : 0 < c.D := by linarith
  have k := rd.k
  have pk : 0 < c.P.K := by rw [same.2.2.2.2.2.2.2.2.2];have := hx.kk.2.1;omega
  have sx := hw.cube.2
  obtain ⟨f,b⟩ := have_prices pk (by rw [sx];exact hd) a.ordered.1 a.slots
  rw [sx] at b
  apply avg_upper (side_pos d k h) (hκ.trans_le h.2.2.2.1) h.2.2.1
  intro ph hp u hu
  have low : c.D/ratio c.P ≤ u := h.1.trans (side_min r hu)
  have high := h.2.1 u hu
  have len : 2 ≤ u := (show (2:ℝ) ≤ c.P.B by linarith [B_ge hx same]).trans (rd.low.trans low)
  have up : 0 < u := by linarith
  have bill := marked_bound up ph r.x b
  have lev := lower_pos (H:=c.H) hd up k
  have op := bill.markov (fun _ _ => marked_nn b.pos ..) (half_pos lev)
  have cv := op.raise (threshold hd up k cp (pay u low))
  have h8 := h.2.2.2.2.1
  refine le_trans (transfer up hκ h.2.2.2.1 h8 cv
    (fun _ => by unfold fail;split <;> simp) ?_) ?_
  · intro v hv hb
    have box := R6.tb_cand ph r.x up le_rfl (by linarith : u ≤ 2*u) (subcube up h8 hv)
    have cube : (cand ph r.x u v).IsCube := ⟨box.lat,box.L.1,by norm_num [b₀];exact box.L.2,box.len⟩
    have deep : Deep w.Q (cand ph r.x u v) (c₀*c.D) := h.2.2.2.2.2 u hu ph v hp hv
    exact pass hx same hr hw a (deep.room rd.dep) cube len rd.big k low high (rd.fine u low) b hb
  exact le_of_eq (congrArg er (by field_simp))

#print axioms placed
end FH.Qt17
