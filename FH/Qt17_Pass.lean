/-
FH.Qt17_Pass. Clock test on nonexcluded placements that have passed the first three tests. No restriction on vertical wrapping or the phase law.
-/
import FH.Qt17_Clock
import FH.Qt17_Scale
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Qt17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal

variable {L : List ℝ} {p q x y D u : ℝ} {P : Params} {Q R : Box}
  {fl : FreeList} {G : Graph} {rk : RankRule} {lam : Record}
variable {X : Fixd} {H : ℝ≥0∞} {c : Case} {w : Wit} {f : ℝ → ℝ} {Cb : ℝ}

def fail (rk : RankRule) (c : Case) (h : MHist) (R : Box) : ℝ≥0∞ :=
  if FirstThree rk c h R ∧ ¬ test4 c.P (tol₀ c.P) c.H R (candRec rk h R) then 1 else 0

theorem pass (hX : FixOk X) (same : SameP X.P₀ c.P) (hr : RankOk rk)
    (hw : U.WitOk rk w c Cb) (a : Support c w fl) (h : Room w.Q R)
    (hc : R.IsCube) (len : 2 ≤ R.s) (big : 2000 ≤ c.D)
    (k : 0 < ratio c.P) (low : c.D/ratio c.P ≤ R.s) (hi : R.s ≤ c.D)
    (q : qAp c.P R.s ≤ gap c.D)
    (cost : Prices (qp c.P c.D) (capList c.P c.D w.Q) (moveTimes fl) f)
    (b : marked R fl f ≤ lower c.P c.H c.D R.s/2) :
    fail rk c (w.h fl) R = 0 := by
  unfold fail
  refine if_neg fun ⟨first,no⟩ => no ?_
  have z := first.1.2.1
  change (recd rk w.Q w.wall w.G fl R).caps.length ≤ Ms R.s at z
  rw [only_caps a.ok rk R,W.capsOf_len] at z
  have sm : narrow R w.G := z
  have hD : 0 < c.D := by linarith
  have l : 1 < R.len := by rw [hc.2.2.2];linarith
  have r : B.Excl R := first.1.1.1
  have sx := hw.cube.2
  have m := cap_mem (P:=c.P) h hw.graph hr r l (by rwa [sx]) (by rwa [sx]) sm
  have pk : 0 < c.P.K := by unfold ratio at k; by_contra! z;rw [Nat.eq_zero_of_le_zero z] at k;norm_num at k
  have off := moves_off (P:=c.P) pk (by rw [sx];exact hD) a.slots
  rw [sx] at off m
  have hs : 0 ≤ c.P.σ := by rw [same.2.2.1];exact hX.g11.1.le
  have v := clock_fee a.ok hr sm m off cost (Real.exp_pos _)
    (compare_q hD k hs low) (q.trans (sep_big big len hi))
  unfold test4
  rw [show (tol₀ c.P).mult = 1 by rfl,one_mul]
  exact v.trans ((show 2*marked R fl f ≤ lower c.P c.H c.D R.s by linarith only [b]).trans
    (lower_le hX same hD low hi (by linarith)))

#print axioms pass
end FH.Qt17
