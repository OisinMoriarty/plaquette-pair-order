/-
Regularity on all six faces of a child in D.7(2).
-/
import FH.L8_Wall
import FH.SH_Node
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.L8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 750000
variable {Pal : Palette} {P : Params} {c : DConst} {Q : Box} {lam : Record} {J : ℕ} {D : PD} {s : D.K → ℝ} {a : Face → ℝ}

def anchors (a : Face → ℝ) (u : E12 → ℝ) (v : V8) (g : Face) : ℝ :=
  if g ∈ IF v then a g else uF u v g

theorem anchors_abs {u : E12 → ℝ} {X : ℝ} (ha : ∀ g, |a g| ≤ X) (hu : ∀ e, |u e| ≤ X)
    (v : V8) (g : Face) : |anchors a u v g| ≤ X := by
  unfold anchors
  split
  · exact ha g
  · exact uF_abs hu v g

theorem child_regular {f : E12 → ℤ} {N : QG.LE → ℕ → ℕ × ℕ → ℤ}
    {M : Fin 2 × Fin 2 → ℕ → ℕ × ℕ → ℤ} {u : E12 → ℝ} {Y : ℝ} {b : E12 → ZMod 2}
    {s : (mkD J N b).K → ℝ} {m : ℕ} (eq : Fin m ≃ (mkD J N b).K)
    (S : St Pal P Q lam J f N M u Y b s (lK Q s eq)) (reg : Regular Pal P Q lam a) (v : V8) :
    Regular Pal P (QG.ch Q v) (rq Pal Q lam J M b (lK Q s eq) v) (anchors a u v) := by
  refine ⟨S.wf v, S.half v, fun g => ?_, spacing S.big S.wid S.rok reg S.tim eq _ v, S.net v, S.even v⟩
  unfold anchors
  split
  · next hg => exact SH.reg_ch S.big S.hB S.s2 hg (reg.face g) (S.raw v)
  · next hg => exact S.reg v hg

end FH.L8
