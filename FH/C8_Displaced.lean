/-
The pinned outer wall, with arbitrary phase and regular data, differs from its target by the inherited area discrepancy plus the anchor error.
-/
import FH.C8_Sample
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
open FH.QG.SH.B (Good amount mem_layer mem_old)
variable {Pal : Palette} {l : Face → ℝ}
open FH.QG.SH.B (diff)
variable {G : Type} [AddCommGroup G] {e : Letter → G}
open FH.QG.SH.B (plane side)
variable {F : Fin 3 → N3 → G} {z : Fin 3}
variable {M ε δ A : ℝ}
namespace Scene
variable (g : Scene Pal P c Q V k hk lam l a ω v d ts)
local notation "Wo" => (cell Q V k u)
local notation "C" => (coreBox V k hk)
local notation "rr" => (inherited lam d ts)
include g


theorem size_pos : 0 < size V k := by linarith [g.b8,g.bs]

theorem small10 (f : Face) : |l f| ≤ 1/100 := by
  have hm : (100:ℝ) ≤ (2*P.B)^2 := by nlinarith [g.b8]
  linarith [g.smallF f,mul_le_mul_of_nonneg_left hm (abs_nonneg (l f))]

theorem outer_flux (hu : u ∈ skin (2^k)) (hw : Ends Q C lam d W₀)
    (hf : Rim (2^k) u f) :
    |flux P Wo (blank Wo rr W₀) (top f) - l f * size V k^2| ≤
      rimErr (lastLevel P.B Q.s) c.k₀ P.B (size V k) := by
  have hc : CopyR Q lam Wo (blank Wo rr W₀) (top f).f :=
    g.copies hu hw hf (by simp [Moves,hv])
  have h₁ : |l (top f).f| ≤ 1 := by change |l f| ≤ _; linarith [g.small10 f]
  obtain ⟨m,hm⟩ := hc.sample (top_at f) g.root rfl g.reg g.d1.nu h₁
  have s := g.small (mem_skin.mp hu).1
  have j := g.toFit.clip hu s.lat (top_at f) (lastLevel P.B Q.s)
  have wp : 0 ≤ (top f).width Wo := by rw [top_width];exact g.size_pos.le
  have h' := m.err g.root g.unit_bound.2.le h₁ j (shape s (top_at f)) wp
  rw [hm];rw [top_width] at h'
  exact h'

theorem outside_error (hu : u ∈ skin (2^k)) (hw : Ends Q C lam d W₀)
    (hf : Rim (2^k) u f) (hl : |l f - a * f.dot v| ≤ ε*a)
    (hs : rimErr (lastLevel P.B Q.s) c.k₀ P.B (size V k) ≤ ε * a * size V k^2) :
    |flux P Wo (blank Wo rr W₀) (top f) - a * f.dot v * size V k ^ 2| ≤
      2 * ε * a * size V k^2 := by
  refine (abs_sub_le _ (l f * size V k^2) _).trans ?_
  rw [← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg (size V k))]
  linarith [g.outer_flux hu hw hf,mul_le_mul_of_nonneg_right hl (sq_nonneg (size V k))]

end Scene
end FH.C8
#print axioms FH.C8.Scene.outside_error
