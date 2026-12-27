/-
Measurability for the spatially periodic open path integral, with support-dependent chart.
-/
import FH.P84A_Charge
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : MPot} {ε : ℝ} {d u v n : ℕ} {X : Finset Cell}
  {a b c j : ℤ} {L : List Ev} {l l' : List Timed} {w y z : Word} {i k m : PA.KT d}

theorem energy_meas (hΦ : FHG.PotOkM ε Φ) {Ω : Type} [MeasurableSpace Ω]
    {A : Ω → List Timed} (h : FH.P.TameA A) (d : ℕ) (a b : ℤ) (w : Word) :
    Measurable fun ω => energy Φ d a b ⟨w,A ω⟩ := by
  refine FH.P.meas_tsum (fun X => ?_) (fun ω => (energy_bound hΦ d a b ⟨w,A ω⟩).1)
  by_cases c : contained d a b X
  · simp only [contribution,if_pos c]
    let e := chart d (X.image Prod.fst)
    exact ((h.shift ((0:ℤ):ℝ) (List.map (R3.umap e.symm))).phi hΦ X
      (fun x => w (e.symm.symm x)) []).const_mul _
  · simp only [contribution,if_neg c]
    exact measurable_const

theorem factor_lst (P : Params) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    factor P (lst ts ev) = ∏ i, amplitude P 0 (ev i) := by
  unfold factor lst
  rw [List.map_ofFn,List.prod_ofFn]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  change ampL P 0 0 (ts j,ev j) = _
  cases ev j <;> simp [ampL,BR.mvE]

theorem legal_lst (d : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    legal d (lst ts ev) ↔ ∀ i, okT d (ev i) :=
  lst_forall (p:=fun y => okT d y.2)

theorem density_meas (hΦ : FHG.PotOkM ε Φ) (P : Params) (a b : ℤ) (i k : PA.KT d)
    (ev : Fin n → FreeEvent) :
    Measurable fun ts : Fin n → ℝ => density P Φ d a b i k (lst ts ev) := by
  have h : FH.P.TameA fun ts : Fin n → ℝ => R4.bT d ts ev :=
    FH.P.TameA.ofFn fun j => (tunits d (ev j),(ev j).isPin)
  simp only [density,factor_lst,legal_lst,acts_lst]
  refine Measurable.ite ?_ (measurable_const.mul (ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp ?_))) measurable_const
  · exact (MeasurableSet.const _).inter (measurableSet_setOf.mpr
      (h.run _ (fun o => o = some (canonicalWord k))))
  · exact ((h.occ (canonicalWord i) (fun v => (count (sites d) v : ℝ)) a b).const_mul
      (P.τ * P.μ)).add (energy_meas hΦ h _ _ _ _)

theorem sample_mm (hΦ : FHG.PotOkM ε Φ) : MM (sample P Φ d a b i k) :=
  up_meas _ (fun _ ev => density_meas hΦ _ _ _ _ _ ev)

#print axioms energy_meas
#print axioms factor_lst
#print axioms density_meas
#print axioms sample_mm
end FH.P84A
