/-
FH.Cn17_Placement. Tests 1 to 3 outside the closed integer strips have arbitrarily small failure probability at a fixed side, if the history has bounded cubic score.
-/
import FH.Cn17_Clear
import FH.Cn17_Charge
import FH.Cn17_Transfer
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E17
open FH FH.U FH.BP
open Classical
local notation "er" => ENNReal.ofReal

variable {c : Case} {w : Wit} {rk : RankRule} {fl : FreeList} {R : Box} {Cb : ℝ}
variable {u κ κ₀ d C e : ℝ} {rk₀ : B.RankRule}

def fails (rk : RankRule) (c : Case) (h : MHist) (R : Box) : ℝ≥0∞ :=
  if ¬ Excl R ∧ ¬ FirstThree rk c h R then 1 else 0

theorem no_excl {R : Box} (h : ¬ Excl R) : B.Excl R :=
  fun j => ⟨lt_of_not_ge fun a => h ⟨j,.inl a⟩,lt_of_not_ge fun a => h ⟨j,.inr a⟩⟩

theorem placed_three (hr : B.RankOk b₀ rk₀)
    (hw : U.WitOk (W.rkF rk₀) w c Cb) (ok : Support c w fl) (cp : Cheap w.Q w.G C fl)
    (hk : 0 < ratio c.P) (hk0 : 0 < κ₀) (hκ : κ₀ ≤ κ) (h8 : κ ≤ 1/8)
    (ph : Phase) (x : V3)
    (hd : 18 ≤ d) (dp : ∀ v ∈ cubeS κ u, Deep w.Q (cand ph x u v) d)
    (hD : 2 ≤ w.Q.s) (hu : w.Q.s/ratio c.P ≤ u) (size : u ≤ w.Q.s)
    (hB : b₀ ≤ c.P.B) (hb : (c.P.B:ℝ) ≤ u)
    (s0 : 0 ≤ c.P.σ) (s1 : c.P.σ ≤ 1) (he : 0 < e) (hC : 0 < C)
    (b : 24576*4*C*(ratio c.P)^3/e ≤ u^c.P.σ)
    (a : 16*(C+300)/e ≤ w.Q.s) (q : qAp c.P u ≤ gap w.Q.s) :
    placeE κ u (fun v => fails (W.rkF rk₀) c (w.h fl) (cand ph x u v)) ≤ er ((e+e)/(8*κ₀)^3) := by
  have bl : 2 ≤ c.P.B := (show 2 ≤ b₀ by decide).trans hB
  have len : 2 ≤ u := (show (2:ℝ) ≤ c.P.B by exact_mod_cast bl).trans hb
  have up : 0 < u := by linarith
  have f := fresh_shift up ph x w.G
  have cl := clear_at he ((show 0 < b₀ by decide).trans_le hB) hb hw.cube.1 hD cp a ph x
  have fe := few_at (P:=c.P) he up hC (by linarith) hk hu b ph x hw.graph.toGraphOk cp
  have cv := f.both (cl.both fe)
  rw [zero_add] at cv
  refine transfer up hk0 hκ h8 cv (fun _ => by unfold fails; split <;> simp) ?_
  intro v hv p
  unfold fails
  refine if_neg fun j => j.2 ?_
  have box := R6.tb_cand ph x up le_rfl (by linarith : u ≤ 2*u) (subcube up h8 hv)
  have cube : (cand ph x u v).IsCube := ⟨box.lat,box.L.1,by norm_num [b₀];exact box.L.2,box.len⟩
  have deep := dp v hv
  exact first_three hr hw ok hd deep cube len size hB s0 s1 q
    ⟨no_excl j.1,p.1,p.2.1,p.2.2 (deep.room hd)⟩

#print axioms placed_three
end FH.E17
