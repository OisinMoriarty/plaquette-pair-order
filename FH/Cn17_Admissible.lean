/-
FH.Cn17_Admissible. Combine phase, side and displacement averages under the cubic cutoff for F.17.
-/
import FH.Cn17_Truncate
import FH.Cn17_Side
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E17
open FH FH.U FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk₀ : B.RankRule} {fl : FreeList} {r : Cnd}
  {Cb c₀ κ₀ C e : ℝ}

theorem side_pos (hD : 1 < c.D) (hk : 0 < ratio c.P)
    (h : r.Ok c.P c.D c₀ κ₀ w.Q) : 0 < r.r :=
  lt_of_lt_of_le (div_pos (by linarith) hk) h.1

theorem placed_all (hr : B.RankOk b₀ rk₀)
    (hw : U.WitOk (W.rkF rk₀) w c Cb) (hκ : 0 < κ₀) (he : 0 < e) (hC : 0 < C)
    (rd : Ready c.P c.D c₀ C (e*(8*κ₀)^3/2))
    (h : r.Ok c.P c.D c₀ κ₀ w.Q)
    (ok : Support c w fl) (cp : FM8.score w fl ≤ C*c.D^3) :
    r.avg (fails (W.rkF rk₀) c (w.h fl)) ≤ er e := by
  have hD : 1 < c.D := by linarith [rd.big]
  have u0 := side_pos hD rd.k h
  have m : Cheap w.Q w.G C fl := ⟨ok.ordered,ok.slots,by rw [← hw.cube.2] at cp;exact cp⟩
  apply avg_upper u0 (hκ.trans_le h.2.2.2.1) h.2.2.1
  intro ph hp u hu
  have low : c.D/ratio c.P ≤ u := h.1.trans (side_min r hu)
  have p := hw.cube.2
  have b := placed_three hr hw ok m rd.k hκ h.2.2.2.1 h.2.2.2.2.1 ph r.x rd.dep
    (fun v hv => h.2.2.2.2.2 u hu ph v hp hv) (by rw [p];linarith [rd.big])
    (by rwa [p]) (by rw [p];exact h.2.1 u hu) rd.base (rd.low.trans low)
    rd.pos.le rd.top (by positivity : 0 < e*(8*κ₀)^3/2) hC (rd.fee u low)
    (by rw [p];exact rd.cal) (by rw [p];exact rd.fine u low)
  rwa [show (e*(8*κ₀)^3/2 + e*(8*κ₀)^3/2)/(8*κ₀)^3 = e by field_simp;ring] at b

#print axioms placed_all
end FH.E17
