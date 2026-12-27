/-
FH.Ts17_Meas. Measurability of the mask and the weighted immobile volume. The set of sites and the temporal word are jointly discrete families.
-/
import FH.Ts17_Events
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ts17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
open FH.K
variable {Z : Type} [MeasurableSpace Z] {k : ℕ} {Q : Z → Box} {T : Z → Fin k → ℝ}
  {R : Z → Record} {L : Z → List (SA k)} {rk : RankRule}

theorem cost_meas (hQ : QM Q) (h : RM T R L) (Pm : Params) :
    Measurable fun z => coldCost Pm (Q z) (R z) := by
  refine all_sum hQ Pm.B (f:=fun P z => ice Pm (Q z) (R z) P) fun P => ?_
  by_cases g : P.f.temporal = true
  · have w : Dm fun z => if P.f = .tlo then (R z).wlo else (R z).whi := by
      split_ifs;exacts [h.lo,h.hi]
    have a := ((tsites_dm hQ g).pair w).pre {q | ¬ Mobile q.1 q.2}
    simp only [ice,frozen,g,true_and]
    refine Measurable.ite a ?_ measurable_const
    exact ((width_meas hQ P).min (hQ.s.pow_const _)).mul ((width_meas hQ P).pow_const _)
  simp only [ice,frozen,g]
  exact measurable_const

theorem prev_meas (hr : RkM rk) (c : Case) : JM (Sv17.last rk c) := by
  intro Q lam G k ev ph x
  have y := cand_QM (κ:=Fin k → ℝ) ph x
  obtain ⟨L,h⟩ := cand_RM hr y (T:=fun z : (Fin k → ℝ) × ℝ × V3 => z.1) measurable_fst Q lam G ev
  have a := (test1_ms measurable_fst y h c.H).inter
    ((test2_ms measurable_fst y h c.P (tol₀ c.P)).inter (test3_ms measurable_fst y h c.P))
  have b := (test7_ms measurable_fst y h c.P (tol₀ c.P) c.H).inter
    (test6_ms measurable_fst y h c.P (tol₀ c.P) c.H).compl
  have d := (test4_ms measurable_fst y h c.P (tol₀ c.P) c.H).inter
    ((scr_ms y c.P c.H).compl.inter b)
  exact Measurable.ite ((excl_ms y).compl.inter (a.inter d)) measurable_const measurable_const

theorem last_meas (hr : RkM rk) (c : Case) : JM (last rk c) := by
  intro Q lam G k ev ph x
  have y := cand_QM (κ:=Fin k → ℝ) ph x
  obtain ⟨L,h⟩ := cand_RM hr y (T:=fun z : (Fin k → ℝ) × ℝ × V3 => z.1) measurable_fst Q lam G ev
  have a := (prev_meas hr c Q lam G k ev ph x) (measurableSet_singleton (1:ℝ≥0∞))
  exact Measurable.ite (a.inter (measurableSet_lt
    (((y.s.pow_const (-10*c.P.σ)).mul (TT_meas y c.P c.H)).div_const 2)
    (cost_meas y h c.P))) measurable_const measurable_const

#print axioms last_meas
end FH.Ts17
