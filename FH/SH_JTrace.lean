/-
  Interface for an unmarked translated patch. All signs use the positive coordinate axis. Set the unused normal length to zero.
-/
import FH.J12_Density
import FH.J12_Cost
import FH.J13_Pressure
import FH.J14_Mean
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Avg
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12
local notation "er" => ENNReal.ofReal

structure Patch where
  dir : Fin 3
  x : ℤ
  y : ℤ
  t : ℝ
  w : ℕ
  h : ℕ
  dt : ℝ

namespace Patch

def move (B : Patch) (V : Box) (p : Ev) : ℝ :=
  match p.2 with
  | .pin .. => 0
  | .move x hor a _ a' _ =>
    if V.t0+B.t ≤ p.1 ∧ p.1 < V.t0+B.t+B.dt ∧
      (if hor then B.dir = 0 ∧ x.1+1 = V.x1+B.x ∧ x.2 ∈ Finset.Ico (V.x2+B.y) (V.x2+B.y+B.h)
       else B.dir = 1 ∧ x.2+1 = V.x2+B.y ∧ x.1 ∈ Finset.Ico (V.x1+B.x) (V.x1+B.x+B.w))
    then ((a.n-a'.n:ℤ):ℝ) else 0

def sites (B : Patch) (V : Box) : Finset Site :=
  Finset.Ico (V.x1+B.x) (V.x1+B.x+B.w) ×ˢ Finset.Ico (V.x2+B.y) (V.x2+B.y+B.h)

def flux (B : Patch) (P : Params) (lam : Record) (V : Box) (ℓ : List Ev) : ℝ :=
  if B.dir = 2 then
    let w := wordAt lam.wlo (chron (lam.timed ++ ℓ.map tmE)) (V.t0+B.t)
    (count (B.sites V) w:ℝ) - P.ν*(B.sites V).card
  else (ℓ.map (B.move V)).sum

def Sized (B : Patch) (r : ℝ) : Prop :=
  0 ≤ B.dt ∧ (B.dir ≠ 0 → r/2 ≤ B.w ∧ B.w ≤ 2*r) ∧
    (B.dir ≠ 1 → r/2 ≤ B.h ∧ B.h ≤ 2*r) ∧ (B.dir ≠ 2 → r/2 ≤ B.dt ∧ B.dt ≤ 2*r)

def Inside (B : Patch) (V : Box) (d margin : ℝ) : Prop :=
  margin ≤ V.x1+(B.x:ℝ) ∧ V.x1+(B.x:ℝ)+B.w+margin ≤ d ∧
  margin ≤ V.x2+(B.y:ℝ) ∧ V.x2+(B.y:ℝ)+B.h+margin ≤ d ∧
  margin ≤ V.t0+B.t ∧ V.t0+B.t+B.dt+margin ≤ d

end Patch

def FreeTrace (P₀ : Params) (c : DConst) : Prop :=
  ∀ (k cp : ℕ) (ξ Cb Ca Cp : ℝ), 0 < ξ → 0 ≤ Cb → 0 ≤ Ca → 0 ≤ Cp →
  ∃ C > 0, ∃ d₀, ∀ (S : State) (Q : Box) (D : ℝ) (b : V3_D) (lam : Record),
    let a := aR S.P D
    J14.Sample P₀ c S Q a b lam Ca → J13.Press S D Cp →
    d₀ ≤ Q.s → Q.s ≤ D → n3 b ≤ Cb*a → n3 b ≤ 1/2 → Room Q.s k cp →
    ∀ (r : ℝ) (o : Site) (B : Patch), 1 ≤ r → r ≤ Q.s → B.Sized r →
      (∀ i : Draw Q.s k cp, ∀ θ ∈ phases, B.Inside (plot Q k cp o i θ) Q.s (ξ*Q.s)) →
      FH.J12.Cost S b Q lam (fun i θ ℓ =>
        er (hfun (B.flux S.P lam (plot Q k cp o i θ) ℓ / r^2)))
        (er (C * (a^2 + r^(S.P.σ-1))))

#print axioms FreeTrace
end FH.QG.SH.Avg
