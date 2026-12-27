/-
FH.Ts17_Suffices. Test 6 on the exact candidate. It is enough to control two trace sums, the small incidence record and the truncated immobile volume.
-/
import FH.Ts17_Spend
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ts17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {lam : Record} {rk : RankRule}
  {θ η H D U : ℝ} {b : Bool} {h : MHist} {j m : ℕ} {c : Case} {w : Wit}
variable {rec : Record} {n : ℕ}
variable {L u : ℝ} {X : Fixd} {H₀ : ℝ≥0∞}

theorem sufficient (hx : FixOk X) (same : SameP X.P₀ c.P)
    (r : Rates c.P c.D L) (lo : c.D/ratio c.P ≤ R.s) (hi : R.s ≤ c.D)
    (d : Data c.P R (candRec rk h R) rec L)
    (hn : NotExcluded R (candRec rk h R))
    (small : (rec.acts.length:ℝ) ≤ Qt17.lower c.P c.H c.D R.s / 2)
    (one : trace rk c 1 h R ≤ L) (low : trace rk c ((L^20)⁻¹) h R ≤ (L^18)⁻¹)
    (quiet : coldCost c.P R (candRec rk h R) ≤ (R.s^(-10*c.P.σ) * TT c.P c.H R.s)/2) :
    test6 c.P (tol₀ c.P) c.H R (candRec rk h R) := by
  obtain ⟨m,x,y⟩ := r.choose
  have s := r.sparse hx same lo hi small
  have k := total_le d.side r.hs.le d.p hn r.one (r.short lo hi) one low
  have u := add_le_add k s
  have v : budget c.P R (candRec rk h R) rec ≤
      (2/tol c.P + 1)*(TT c.P c.H R.s/L^18) := u.trans_eq (by ring)
  have g := r.extra (Qt17.tt_pos _ _ d.side) hi d.side d.big d.budget_nn
    (r.den_u hx same lo hi _) x v
  apply certify hx same (by linarith [d.gr,d.big])
  exact (d.all_levels y).trans ((add_le_add quiet g).trans_eq (add_halves _))

theorem apply_tests {Cb : ℝ} {fl : FreeList} (hx : FixOk X) (same : SameP X.P₀ c.P)
    (r : Rates c.P c.D L) (lo : c.D/ratio c.P ≤ R.s) (hi : R.s ≤ c.D)
    (hr : RankOk rk) (hw : FH.U.WitOk rk w c Cb) (s : Support c w fl)
    (hc : R.IsCube) (big : (c.P.B:ℝ) ≤ R.s)
    (f : FirstThree rk c (w.h fl) R)
    (small : ((Sv17.scarce L rk (w.h fl) R).acts.length:ℝ) ≤ Qt17.lower c.P c.H c.D R.s / 2)
    (one : trace rk c 1 (w.h fl) R ≤ L)
    (low : trace rk c ((L^20)⁻¹) (w.h fl) R ≤ (L^18)⁻¹)
    (quiet : coldCost c.P R (candRec rk (w.h fl) R) ≤ (R.s^(-10*c.P.σ) * TT c.P c.H R.s)/2) :
    test6 c.P (tol₀ c.P) c.H R (candRec rk (w.h fl) R) := by
  have z := f.1.2.1
  change (recd rk w.Q w.wall w.G fl R).caps.length ≤ Ms R.s at z
  rw [only_caps s.ok rk R,W.capsOf_len] at z
  have sm : narrow R w.G := z
  have l : 1 < R.len := by rw [hc.2.2.2];linarith [r.gr]
  have wf := clean s.ok hw.graph hr sm f.1.1.1 l
  have a := data (h:=w.h fl) r.hp r.gr big hc s.ok.1 wf r.lt.le
  exact sufficient hx same r lo hi a f.1.1 small one low quiet

#print axioms sufficient
#print axioms apply_tests
end FH.Ts17
