/- Borel functions for the rectangular moment generating function. -/
import FH.J11_Score
import FH.J9_Collect
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J11
open FH FH.HX.Cu FH.HX.Cu.J9 FH.BR FH.QG.SH.MF Classical
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params}
  {lam : Record} {b h : V3_D} {n : ℕ}
  {ℓ L : List Ev} {u w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}

lemma spatial_formula (B : Box) (h : V3_D) (ℓ : List Ev) :
    spatial h (inside B ℓ) =
      (ℓ.map fun y => if inP B y.1 y.2 then mvE h y.2 else 0).sum := by
  unfold spatial inside
  induction ℓ with
  | nil => rfl
  | cons y ℓ ih =>
    by_cases p : inP B y.1 y.2 <;> simp [p,ih]

lemma score_meas (P : Params) (B : Box) (lam : Record) (h : V3_D) (ev : Fin n → FreeEvent) :
    Measurable fun ts : Fin n → ℝ => score P B lam h (lst ts ev) := by
  have mm (i : Fin n) : MeasurableSet {ts : Fin n → ℝ | inP B (ts i) (ev i)} :=
    MeasurableSet.inter (MeasurableSet.const _)
      ((measurableSet_lt measurable_const (measurable_pi_apply i)).inter
        (measurableSet_lt (measurable_pi_apply i) measurable_const))
  have ht : FH.P.TameA fun ts : Fin n → ℝ => allActs lam.timed ts ev :=
    ((FH.P.TameA.const lam.timed).append (FH.P.TameA.ofFn
      fun i => ((ev i).units, (ev i).isPin))).chron
  have mo : Measurable fun ts : Fin n → ℝ => occupation B lam.wlo (allActs lam.timed ts ev) :=
    ht.occ lam.wlo (fun v => (count B.sites v : ℝ)) B.t0 B.t1
  simp only [score,spatial_formula,lst,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  exact (Finset.measurable_sum _ fun i _ => Measurable.ite (mm i) measurable_const measurable_const).add
    (measurable_const.mul (mo.sub_const _))

lemma pay_meas (hs : FH.KQ.Sup S Φ) (b : V3_D) (Q : Box) (lam : Record) :
    Borel (pay S.P Φ b Q lam) := by
  intro n ev
  simp only [pay_lst]
  exact FH.P.weight_meas hs.2.toPotOkM _ _ _ _ _ _ _ _ _

def raised (P : Params) (Φ : MPot) (b h : V3_D) (Q B : Box) (lam : Record) : Pay :=
  fun ℓ => pay P Φ b Q lam ℓ * er (Real.exp (score P B lam h ℓ))

lemma raised_meas (hs : FH.KQ.Sup S Φ) (b h : V3_D) (Q B : Box) (lam : Record) :
    Borel (raised S.P Φ b h Q B lam) :=
  fun n ev => (pay_meas hs b Q lam n ev).mul
    ((score_meas S.P B lam h ev).exp.ennreal_ofReal)

lemma pay_eq (hs : FH.KQ.Sup S Φ) (b : V3_D) (Q : Box) (lam : Record) :
    mass Q (pay S.P Φ b Q lam) = Zfree S b .open_ Q lam := by
  rw [mass_eq,← J9.hist_one,J9.hist_eq hs]
  simp only [FHG.ZoF,FHG.kernelF,pay_lst,mul_one]

lemma raised_eq (hs : FH.KQ.Sup S Φ) (b h : V3_D) (Q B : Box) (lam : Record) :
    mass Q (raised S.P Φ b h Q B lam) =
      J9.hist S b Q lam (fun ℓ => er (Real.exp (score S.P B lam h ℓ))) := by
  rw [mass_eq,J9.hist_eq hs]
  simp only [FHG.ZoF,FHG.kernelF,raised,pay_lst]

end FH.J11
#print axioms FH.J11.raised_meas
