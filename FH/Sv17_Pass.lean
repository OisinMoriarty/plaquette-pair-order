/-
FH.Sv17_Pass. Pointwise test 7 from the number of caps and crowded crossings on a candidate that has passed 1 through 3.
-/
import FH.Sv17_Funds
import FH.Sv17_Toll
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sv17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {fl : FreeList} {G : Graph}
    {rk : RankRule} {u D B : ℝ} {j : ℕ} {c : Case} {w : Wit} {z : Cell}
variable {X : Fixd} {Cb : ℝ}

def fail (rk : RankRule) (c : Case) (h : MHist) (R : Box) : ℝ≥0∞ :=
  if FirstThree rk c h R ∧ ¬ test7 c.P (tol₀ c.P) c.H R (candRec rk h R) then 1 else 0

theorem pass (hX : FixOk X) (same : SameP X.P₀ c.P) (hr : RankOk rk)
    (hw : U.WitOk rk w c Cb) (a : Support c w fl) (hc : R.IsCube) (len : (c.P.B:ℝ) ≤ R.s)
    (hd : 0 < c.D) (lo : c.D/ratio c.P ≤ R.s) (hi : R.s ≤ c.D) (pay : Enough c.P c.D)
    (b : ((scarce (cutoff c) rk (w.h fl) R).acts.length:ℝ) ≤ Qt17.lower c.P c.H c.D R.s/2) :
    fail rk c (w.h fl) R = 0 := by
  unfold fail
  refine if_neg fun ⟨first,no⟩ => no ?_
  have z := first.1.2.1
  change (recd rk w.Q w.wall w.G fl R).caps.length ≤ Ms R.s at z
  rw [only_caps a.ok rk R,W.capsOf_len] at z
  have sm : narrow R w.G := z
  have hn := B_ge hX same
  have hu : 0 < R.s := by linarith
  have l : 1 < R.len := by rw [hc.2.2.2];linarith
  have wf := clean a.ok hw.graph hr sm first.1.1.1 l
  have q : 0 ≤ cutoff c := (Real.exp_pos _).le.trans pay.1
  have p := weighted (w.h fl) a.ok.1 wf hc hn len q (pay.2 _ lo hi).1
    (show 0 ≤ 3*R.s^c.P.ζ by positivity)
  unfold test7
  rw [show (tol₀ c.P).mult = 1 by rfl,one_mul]
  exact p.trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans (enough_le hX same hd lo hi hu pay))

#print axioms pass
end FH.Sv17
