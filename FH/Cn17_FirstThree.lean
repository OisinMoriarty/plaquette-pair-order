/-
FH.Cn17_FirstThree. F.17 tests 1, 2 and 3 for screened and regular candidates. Handles both outer wall classes, including H infinite.
-/
import FH.Cn17_Interior
import FH.Cn17_Support
import FH.BP_Admission
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E17
open FH FH.U FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {fl : FreeList} {R : Box} {Cb : ℝ}
variable {d : ℝ} {rk₀ : B.RankRule}

def FirstThree (rk : RankRule) (c : Case) (h : MHist) (R : Box) :=
  test1 c.H R (candRec rk h R) ∧ test2 c.P (tol₀ c.P) R (candRec rk h R) ∧
    test3 c.P R (candRec rk h R)

theorem avoid_wall (hw : U.WitOk rk w c Cb) (hd : 18 ≤ d) (h : Deep w.Q R d) :
    NoWall R w.wall := by
  have a := hw.wall
  split at a
  · have o := (h.room hd).old a.1.1 a.1.2.1
    exact fun x m e _ => o x m e
  · exact h.unrest hd a

theorem first_three (hr : B.RankOk b₀ rk₀)
    (hw : U.WitOk (W.rkF rk₀) w c Cb) (ok : Support c w fl)
    (hd : 18 ≤ d) (deep : Deep w.Q R d) (hc : R.IsCube) (len : 2 ≤ R.s)
    (size : R.s ≤ w.Q.s) (hB : b₀ ≤ c.P.B)
    (s0 : 0 ≤ c.P.σ) (s1 : c.P.σ ≤ 1)
    (q : qAp c.P R.s ≤ gap w.Q.s)
    (good : Suitable c.P w.Q R w.G fl) : FirstThree (W.rkF rk₀) c (w.h fl) R := by
  let k := W.rkF rk₀
  let r := recd k w.Q w.wall w.G fl R
  have rr : RankOk k := W.rankOk_of hr
  have sm := narrow_of good.few s1 (by linarith)
  have l : 1 < R.len := by rw [hc.2.2.2];linarith
  have h := deep.room hd
  have a := clean ok.ok hw.graph rr sm good.ex l
  have m := times_slots h hw.graph rr good.ex l (by linarith) size sm
  have u : 0 < w.Q.s := by linarith
  have x := clock_sources ok.ok m
  have p := avoid_wall hw hd deep
  have par := balance h.sub good.up p hw.graph.toGraphOk ok.ok (good.clr.upper u) k
  have z : r.caps.length ≤ Ms R.s := by
    rw [show r.caps = _ from only_caps ok.ok k R,W.capsOf_len]
    exact sm
  have entryok : NotExcluded R r :=
    ⟨good.ex,fun t ht => ⟨(a _ ht).2.1.ne',(a _ ht).2.2.1.ne⟩⟩
  have ord : CapOrd c.P.B R r := R7.capOrd_candF ⟨w.Q,w.wall,w.G,fl,false⟩ hw.graph
    (by decide) hB hr (by linarith) hc.1 good.ex l
  refine ⟨⟨entryok,z,par,fun t => ?_⟩,counts good.few s0 (by linarith) hc.1 a,
    ⟨⟨clock_unique rr sm ok.ok ok.ordered.1 ok.slots m,ord⟩,
      fun t ht j hj => q.trans (good.clr t (x _ ht) j hj)⟩⟩
  exact net_ok h.sub good.up p hw.graph.toGraphOk ok.ok (good.clr.upper u)
    (ok.pin t).1 (ok.pin t).2 k

#print axioms first_three
end FH.E17
