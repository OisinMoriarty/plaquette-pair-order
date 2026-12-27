/-
The fixed shell data extend to exactly balanced integer counts and parity, with a common amplitude bound uniform over all histories.
-/
import FH.C8_Bounds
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
variable {N : Fin 3 → N3 → ℤ} {Np : Fin 3 → N3 → ZMod 2}

theorem coordBound (hv : Real.sqrt (V3_D.sq v) ≤ M) (z : Fin 3) : |v z| ≤ M := by
  have := (abs_dot_le (fh z) v).trans hv
  fin_cases z <;> exact this

theorem model_cost (ha : 0 ≤ a) (hv : Real.sqrt (V3_D.sq v) ≤ M)
    (P : Params) (Q V : Box) (k : ℕ) (u : N3) (f : Face) :
    |model P Q V k a v (axis f) (plane u f) - bg P (cell Q V k u) (axis f)| ≤
      M * a * size V k^2 := by
  rw [level_model,aim,bg,add_sub_cancel_left,abs_mul,abs_mul,
    abs_of_nonneg ha,abs_of_nonneg (sq_nonneg ((cell Q V k u).s)),mul_comm M]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (coordBound hv _) ha) (sq_nonneg _)

theorem Bounds.limit (bnd : Bounds P c Q V k l a ω v ε M A) :
    1 + 72 * (((2:ℕ)^k:ℕ):ℝ)^2 * (margin k ω ε * a * size V k^2) + M*a*size V k^2 ≤
    A * size V k^2 := by
  push_cast
  linarith [bnd.round,mul_le_mul_of_nonneg_right bnd.budget (sq_nonneg (size V k))]

theorem Bounds.nonneg (bnd : Bounds P c Q V k l a ω v ε M A) : 0 ≤ A :=
  le_trans (by positivity) (bnd.tilt .tlo)

namespace Scene
variable (g : Scene Pal P c Q V k hk lam l a ω v d ts)
local notation "Wo" => (cell Q V k u)
local notation "C" => (coreBox V k hk)
local notation "rr" => (inherited lam d ts)
include g

variable (bnd : Bounds P c Q V k l a ω v ε M A)
include bnd

theorem tables (hw : Ends Q C lam d W₀) : ∃ F Fp, Tables P Q V k rr W₀ A F Fp := by
  have bi : ∑ u ∈ skin (2^k), ofl (table Letter.n Q V k rr W₀) u = 0 :=
    (g.table_sum W₀ Letter.n).trans (g.total_int hw)
  have bp : ∑ u ∈ skin (2^k), ofl (table Letter.par Q V k rr W₀) u = 0 :=
    (g.table_sum W₀ Letter.par).trans (g.total_par hw)
  have hn := g.enough
  have hd : 0 ≤ margin k ω ε * a * size V k^2 := by
    unfold margin
    have := traceAmp_pos k
    have := bnd.e
    have := bnd.pos
    positivity
  obtain ⟨F,hf,hb,hc⟩ := skin_int (by omega) (model P Q V k a v)
    (fun u _ => model_flat ..) _ bi hd (g.fixed_bound bnd hw)
  obtain ⟨Fp,hp,hnp⟩ := skin_par (by omega) _ bp
  refine ⟨F,Fp,⟨?_,hf,hp,hb,hnp⟩⟩
  intro u hu f
  exact (abs_sub_le _ (model P Q V k a v (axis f) (plane u f)) _).trans
    ((add_le_add (hc _ _ (incident_plane hu f)) (model_cost bnd.pos.le bnd.vbound ..)).trans bnd.limit)

end Scene
end FH.C8
#print axioms FH.C8.Scene.tables
