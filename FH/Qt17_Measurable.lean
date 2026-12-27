/-
FH.Qt17_Measurable. Joint Borel measurability for both partial failure events. No use of independence between the tests.
-/
import FH.Qt17_Limit
import FH.K_Meas
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Qt17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal

open FH.K
variable {rk : RankRule}

theorem meas_three (hr : RkM rk) (c : Case) : JM (E17.fails rk c) := by
  intro Q lam G k ev ph x
  have y := cand_QM (κ:=Fin k → ℝ) ph x
  obtain ⟨L,h⟩ := cand_RM hr y (T:=fun z : (Fin k → ℝ) × ℝ × V3 => z.1) measurable_fst Q lam G ev
  have a := (test1_ms measurable_fst y h c.H).inter
    ((test2_ms measurable_fst y h c.P (tol₀ c.P)).inter (test3_ms measurable_fst y h c.P))
  exact Measurable.ite ((excl_ms y).compl.inter a.compl) measurable_const measurable_const

theorem meas_four (hr : RkM rk) (c : Case) : JM (fail rk c) := by
  intro Q lam G k ev ph x
  have y := cand_QM (κ:=Fin k → ℝ) ph x
  obtain ⟨L,h⟩ := cand_RM hr y (T:=fun z : (Fin k → ℝ) × ℝ × V3 => z.1) measurable_fst Q lam G ev
  have a := (test1_ms measurable_fst y h c.H).inter
    ((test2_ms measurable_fst y h c.P (tol₀ c.P)).inter (test3_ms measurable_fst y h c.P))
  exact Measurable.ite (a.inter (test4_ms measurable_fst y h c.P (tol₀ c.P) c.H).compl)
    measurable_const measurable_const

def first (rk : RankRule) (c : Case) (h : MHist) (R : Box) :=
  E17.fails rk c h R + fail rk c h R

theorem meas_first (hr : RkM rk) (c : Case) : JM (first rk c) :=
  fun _ _ _ _ _ _ _ => (meas_three hr c ..).add (meas_four hr c ..)

#print axioms meas_first
end FH.Qt17
