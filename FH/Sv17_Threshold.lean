/-
FH.Sv17_Threshold. A lower cutoff for crowded cells in F.17. Using D^σ leaves room for any fixed positive C₀ and all allowed subbox ratios.
-/
import FH.Qt17_Reduce
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sv17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal

open FH.Hot8 FH.DR FH.HX.Cu
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {fl : FreeList} {G : Graph}
    {rk : RankRule} {u D B : ℝ} {j : ℕ} {c : Case} {w : Wit} {z : Cell}
variable {γ C : ℝ}

def cutoff (c : Case) := c.D^c.P.σ

theorem scales {cs : ℕ → Case} {Y : Fixd}
    (p : 0 < Y.P₀.σ) (h : U.Sq rk Y cs) :
    ∀ᶠ i in atTop, Fits (cs i).D (cutoff (cs i)) (intensity (cs i)) := by
  let u := Y.P₀.σ / 2
  have a : 0 < u := half_pos p
  have t := Real.tendsto_log_atTop.comp h.top
  filter_upwards [h.top.eventually_ge_atTop 1,
    h.top.eventually (DT.ev_ln (show 0 < 2*u by positivity) (show (0:ℝ) ≤ 3 by norm_num)),
    t.eventually_ge_atTop ((Real.log 3168 + 3) / u),
    Ins.intensity_seq (half_pos a) h] with i d l k r
  let Q := cs i
  have hD : 0 < Q.D := one_pos.trans_le d
  have eq : cutoff Q = Q.D^(2*u) := by unfold cutoff;rw [(h.pri i).same.2.2.1,show 2*u=Y.P₀.σ by unfold u;ring]
  have hr : 0 < intensity Q := Ins.rate_pos _ _
  refine ⟨d,by unfold Hot8.price;change 0 < 3168*intensity Q;positivity,?_,?_⟩
  · change Real.log (Q.D^3) ≤ cutoff Q
    rw [eq,Real.log_pow]
    norm_num
    change 1 + 3 * Real.log Q.D ≤ Q.D^(2*u) at l
    linarith
  · intro n hn
    rw [eq] at hn
    have e := Real.log_le_log hr r
    have f := Real.log_lt_log (Real.rpow_pos_of_pos hD _) hn
    rw [Real.log_rpow hD] at f
    change Real.log (intensity Q) ≤ Real.log (Q.D ^ (u/2)) at e
    rw [Real.log_rpow hD] at e
    have b : Real.log 3168 + 3 ≤ Real.log Q.D * u := (div_le_iff₀ a).mp k
    change Real.log (3168*intensity Q) + 3 ≤ _
    rw [Real.log_mul (by norm_num : (3168:ℝ) ≠ 0) hr.ne']
    linarith only [e,b,f]

theorem exponential (hu : Ins.Law rk c w γ C) (hQ : w.Q.IsCube) (e : w.Q.s = c.D)
    (d : 256 ≤ c.D) (h : Fits c.D (cutoff c) (intensity c)) :
    w.E rk c (fun fl => E (total (cutoff c) fl/4)) ≤ E (C*c.D^c.P.δ*w.A c γ + (w.Q.len+1)) := by
  have el : w.Q.len = c.D := hQ.2.2.2.trans e
  have z := BR.cells_card (show 1 ≤ w.Q.len by rw [el];linarith)
  have p := size_vol (BP.sized hQ (e.ge.trans' d))
  rw [e] at p
  refine hu (W:=pay (BR.cellsOf w.Q) (cutoff c)) (fun n ev => prizes_mm _ _ n ev) (witness _ _) ?_
  refine (sumW_value _ _ _ _).trans ?_
  rw [value_bound _ _ _ (Ins.rate_pos _ _).le]
  exact (product_estimate h (by linarith)).trans (E_le (by linarith))

#print axioms exponential
end FH.Sv17
