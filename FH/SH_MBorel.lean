/-
  Measurability of general time-dependent tilts follows by comparison with a constant-field kernel.
-/
import FH.SH_MCmp
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {G : Graph} {lam : Record} {ℓ L : List Ev}


theorem base_borel {rk : RankRule} (h : FH.U.MeasOk rk) {c : Case}
    (hΦ : FH.U.PotOkM c.P.ε₀ c.Φ) (E : ExtM) (Q : Box) (lam : Record) (G : Graph)
    (b : Fin 3 → ℝ) : Borel (base c E Q lam G b) := by
  intro n e
  simp only [base_eq]
  exact h.wt c ⟨Q,lam,E,G,[],b,fun _ => 1,0,false⟩ hΦ n e

theorem IsMeas.work_zero {F : Tilt G} (h : IsMeas F) (P : Params) (Q : Box) (lam : Record)
    (n : ℕ) (e : Fin n → FreeEvent) :
    Measurable fun ts : Fin n → ℝ => work P F 0 Q lam (lst ts e) := by
  simp only [work,Pi.zero_apply,zero_mul,sub_zero,lst,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  refine Measurable.add (Finset.measurable_sum _ fun i _ => ?_) (h.vert Q lam n e)
  exact Measurable.sub ((h.mv (e i)).comp (measurable_pi_apply i)) measurable_const

theorem cash_borel {rk : RankRule} (h : FH.U.MeasOk rk) {c : Case}
    (hΦ : FH.U.PotOkM c.P.ε₀ c.Φ) (E : ExtM) (Q : Box) {lam : Record} (hp : plain lam)
    (G : Graph) (Fl : List Flag) {F : Tilt G} (hm : IsMeas F) :
    Borel (cash rk c E Q lam G Fl F) := by
  intro n e
  simp only [cash_eq rk c E Q hp G Fl F 0]
  have h1 := hm.work_zero c.P Q lam n e
  have h2 := base_borel h hΦ E Q lam G 0 n e
  have h3 := odds_borel h c.P c.H Fl Q hp G n e
  exact ((measurable_const.mul (measurable_const.add h1).exp.ennreal_ofReal).mul h2).mul h3

#print axioms cash_borel
end FH.QG.SH.MF
