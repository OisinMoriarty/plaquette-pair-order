/-
Finite-size C.13. The prefactor counts all supports through one cell, with no regularity imposed outside those supports.
-/
import FH.CY_Readout
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.HI FH.PA FH.PB FH.R6 FH.C13
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
  {U V : Pot (pmC d J P hor)} {δ g ε μ m B : ℝ} {y : Fld}
  {X : Finset Cell} {A : FHG.Marks} {H : History}
  {D₀ : Local} {b : SBas D₀} {cst : CstF} {F : FHG.Fix3} {q : FHG.Par} {k : ℕ}

local notation "P₁" => Pm' D₀ F q μ m
local notation "c" => cq cst F q
local notation "Ω" => model d J P₁ hor
local notation "Fg" => famC (F0B b q.ε P₁ hor d J (Cst.κ c) g)
local notation "Fz" => famC (F0B b q.ε P₁ hor d J (Cst.κ c) 0)

theorem finite (hd : 16 ≤ d) (hJ : 16 ≤ J) (g0 : 0 ≤ g)
    (f : FHG.Fld) (hf : f.hor = hor)
    (fr : ∀ i < k, Frame Ω g g B (Cst.Rj c q.R₀ i) (Cst.eps c q.R₀ i) (FH.W.cx f))
    (s : ∀ i < k, Ready Ω c q.R₀ B (FH.W.cx f) Fg i)
    (z : ∀ i < k, Ready Ω c q.R₀ B (FH.W.cx f) Fz i) :
    Delta ((d:ℝ)*d*J*fee B g (16*k)) (R6.prefTB D₀ b cst F q μ m d J k f g)
      (R6.prefTB D₀ b cst F q μ m d J k f 0) := by
  obtain ⟨⟨p⟩,_⟩ := iteration g0 (initial b q.ε P₁ hor d J (Cst.κ c) g (FH.W.cx f) g0) fr s z
  exact read_prefix (D₀:=D₀) (b:=b) (cst:=cst) (F:=F) (q:=q) (μ:=μ) (m:=m)
    (k:=k) p hd hJ f hf rfl

#print axioms finite
end FH.CY
