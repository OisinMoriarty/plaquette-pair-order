/- Sharp exponential tests on every normalized sequence. No diagonal selection is required yet. -/
import FH.V22_Asymptotic
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps C₀ B : ℝ} {b z : Fin 3 → ℝ} {β : Subfield}
variable {Z : Finset Vec} {a : Ix → Vec} {i : Ix} 
open FH.QG.SH.Gauge
variable {H H' : ℝ≥0∞} {g g' : ℝ} {ph : Phase} {v x₃ : V3} {R : Box}

theorem Run.step_tests (hf : X.Ok) (hy : FixOk (XF X Cs ps)) (hm : FH.U.MeasOk rk)
    (hp : ConstantPressure rk X Cs ps) (hd : 8192 ≤ Df0)
    (r : Run rk (XF X Cs ps) Df0 kmax cq Cq cs ws es q q₀ ℓ md gg)
    (mark : MarkedAt rk (XF X Cs ps) cs q) :
    StepTests rk (XF X Cs ps) cs ws q := by
  let Y := XF X Cs ps
  have a := r.normal.sq
  intro Z
  filter_upwards [frames hf hy hp a (by linarith) r.density mark Z] with j h b valid ε e
  let δ := ε/13
  have hδ : 0 < δ := by unfold δ;positivity
  filter_upwards [h δ hδ,broad hf a.old r.normal.lim r.nonzero,
    extra_vanishes hf a.old hδ,a.old.top.eventually_ge_atTop 128,
    a.old.top.eventually_ge_atTop (384 * qSum q j b / δ)] with n frame hc cost d t
  have v : 1 < (cs n).D := by linarith
  have u := a.old.pri n
  have amp := hc.amplitude hf u.same (a.old.rate n) v
  have hw := r.normal.ok n
  have hb : n3 (ws n).b ≤ 1 := ((r.fails n).fld.trans (min_le_left ..)).trans
    (Real.rpow_le_one_of_one_le_of_nonpos v.le (neg_nonpos.mpr (by rw [u.same.2.1];exact hf.gpos.le)))
  refine (history_bound hf hm u (hd.trans (a.pri n).df) hc v (a.old.rate n) hw
    (r.fails n).adm.2.1 hb frame valid).trans <| ENNReal.ofReal_le_ofReal <|
    Real.exp_le_exp.mpr ?_
  have s : 384 * qSum q j b ≤ δ * (cs n).D := ((div_le_iff₀ hδ).mp t).trans_eq (mul_comm ..)
  have y := rate_budget r.density valid frame hw.cube.1 hw.cube.2 d hδ.le amp (cost _ hw) s
  rwa [show 13*δ = ε by unfold δ;ring] at y

#print axioms Run.step_tests
end FH.V22
