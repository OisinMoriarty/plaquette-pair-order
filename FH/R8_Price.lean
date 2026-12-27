/-
FH.R8_Price. Retain the fixed-potential pressure as a possible datum.
The proof for modelP uses the actual ground pressure of its given layer.
The prefix varies with the working side. No equality of the infinite-volume
pressures of a fixed truncation and the exact model is asserted here.
-/
import FH.DR_Stmt
import FH.P_Model
open MeasureTheory Filter Topology
noncomputable section
namespace FH.DR
open FH FH.HI FH.P

def ModelPrice (P : Params) : Prop :=
  ∃ D : Local, D.Good ∧ P.τ = D.τ ∧ ∃ ε : ℝ, 0 < ε ∧ ε ≤ P.ε₀ ∧
    P.p = 2 * P.τ * FHG.pinf (modelP0 D) ε P.μ

def PriceOk (str : ℝ) (S : State) : Prop := PresOk str S ∨ ModelPrice S.P

theorem PriceOk.fixed {str : ℝ} {S : State} (h : PresOk str S) : PriceOk str S := Or.inl h

theorem ModelPrice.of_modelP {D : Local} (h : D.Good) (pref)
    {F : FHG.Fix3} (hτ : F.X.P₀.τ = D.τ) {q : FHG.Par}
    (hε : 0 < q.ε) (he : q.ε ≤ q.ε₀) (μ m : ℝ) :
    ModelPrice (FHG.prm (modelP D pref) F q μ m) :=
  ⟨D, h, hτ, q.ε, hε, he, rfl⟩

structure WorkingOk (G14 : State → ℝ → Prop) (c : DConst) (Df0 : ℝ) (S : State) (D : ℝ) : Prop where
  pres : PriceOk c.str S
  meas : MeasOk S.Φ
  df : Df0 ≤ S.Df
  g14 : G14 S D

theorem StdOk.working {G14 c Df0 S D} (h : StdOk G14 c Df0 S D) : WorkingOk G14 c Df0 S D :=
  ⟨Or.inl h.pres, h.meas, h.df, h.g14⟩

end FH.DR
#print axioms FH.DR.ModelPrice.of_modelP
