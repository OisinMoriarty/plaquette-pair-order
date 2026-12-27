/-
Every outer half of the core belongs only to a shell cell touching the core on that very face. The two tangent indices lie in the central band.
-/
import FH.C8_Position
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
open Classical
variable {f : Face} {w r : Record} {W : Box} {a ω : ℝ} {v : V3_D} {T : Tile} {j : ℕ} {hk : 5 ≤ k}
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile)
variable {y : N3}
variable {d : CoreDatum} {ts : Fin d.n → ℝ} {lam : Record} {Qc : Box} {b : Action}
  {L L' : List Action} {t : ℝ}
open FH.QG.SH.B (old layer)
variable {x : Site} {E : List Ev} {W₀ : ℝ → Word}

namespace Fit
variable (g : Fit c Q V k)
local notation "C" => (coreBox V k g.big)
local notation "Wo" => (cell Q V k u)
include g

theorem touch_of (hu : ∀ i, u i < 2^k) (ho : Outside C b)
    (ht : (C).t0 < b.t ∧ b.t < (C).t1) (hm : inB Wo b) : Touch k u b.f := by
  obtain ⟨⟨x1,x2⟩,y1,y2⟩ := (g.cell_x hu).mp hm.1
  have z := g.touch_time hu hm.2.1.le hm.2.2 ⟨ht.1.le,ht.2⟩
  have hn := g.num
  have hx := g.band_x (hu 0) x1 x2
  have hy := g.band_y (hu 1) y1 y2
  unfold Outside at ho
  generalize b.f = f at ho ⊢
  cases f <;> simp only at ho <;> try contradiction
  · have m := locate0 g.x_strict (hu 0) x1 x2 (j:=2^k-2) (by omega) (ho.1.trans g.bounds.1.2)
    have v := hy.mp ho.2
    refine ⟨m,?_⟩
    intro i hi;fin_cases i
    · exact (hi rfl).elim
    · exact v
    · exact z
  · have m := locate1 g.x_strict (hu 0) x1 x2 (j:=2) (by omega) (ho.1.trans g.bounds.1.1)
    have v := hy.mp ho.2
    refine ⟨show u 0 = 1 by omega,?_⟩
    intro i hi;fin_cases i
    · exact (hi rfl).elim
    · exact v
    · exact z
  · have m := locate0 g.y_strict (hu 1) y1 y2 (j:=2^k-2) (by omega) (ho.1.trans g.bounds.2.1.2)
    have v := hx.mp ho.2
    refine ⟨m,?_⟩
    intro i hi;fin_cases i
    · exact v
    · exact (hi rfl).elim
    · exact z
  · have m := locate1 g.y_strict (hu 1) y1 y2 (j:=2) (by omega) (ho.1.trans g.bounds.2.1.1)
    have v := hx.mp ho.2
    refine ⟨show u 1 = 1 by omega,?_⟩
    intro i hi;fin_cases i
    · exact v
    · exact (hi rfl).elim
    · exact z

theorem touch_old (hu : u ∈ skin (2^k)) (hd : Hops C d) (hw : WellFormed C (d.rcd ts))
    (hb : b ∈ old Wo (C8.outer d ts)) : Touch k u b.f := by
  obtain ⟨hb,hm⟩ := QG.SH.B.mem_old.mp hb
  obtain ⟨ho,hl,hr,-⟩ := out_data hd hw hb
  exact g.touch_of (mem_skin.mp hu).1 ho ⟨hl,hr⟩ hm

end Fit
end FH.C8
#print axioms FH.C8.Fit.touch_old
