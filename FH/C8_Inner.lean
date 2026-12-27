/-
Use the opposite contact tile to control the charge on the shell side, retaining the sign change of both the flux and the normal.
-/
import FH.C8_Trace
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
namespace Scene
variable (g : Scene Pal P c Q V k hk lam l a ω v d ts)
local notation "Wo" => (cell Q V k u)
local notation "C" => (coreBox V k hk)
local notation "rr" => (inherited lam d ts)
include g


theorem inner_error (hu : u ∈ skin (2^k)) (ht : Touch k u f)
    (hw : Ends Q C lam d W₀) (ha : 0 ≤ a) (hω : 0 ≤ ω) (ho : ω ≤ 1)
    (hs : traceAmp k * a ≤ 1) :
    |flux P Wo (blank Wo rr W₀) (top f) - a * f.dot v * size V k ^ 2| ≤
      traceAmp k * Real.sqrt ω * a * size V k^2 := by
  let p := pair V k u (top f)
  have ht' := top_all P (sub V k u) f
  have hp : p ∈ coreTiles P V k := ht.core g.enough ht' rfl
  have hh : charge P a v (d.rcd ts) p ≤ ω * (a^2 * V.s^3) :=
    (single_le_sum (f:=charge P a v (d.rcd ts)) (fun _ h =>
      charge_nn g.toMesh _ _ _ h) hp).trans g.hr.2.2.2.trace
  have e : p.2.width p.1 = size V k := by
    unfold p;rw [flip_width,top_width];rfl
  have en : 0 < size V k := by linarith [g.b8,g.bs]
  have eq : V.s = size V k * 2 ^ k := (div_mul_cancel₀ V.s (by positivity : (2:ℝ)^k ≠ 0)).symm
  have hd : p.2.f.dot v = -(f.dot v) := dot_flip f v
  unfold charge at hh
  rw [e,hd] at hh
  have H := g.blank_shared hu ht hw
  have hf := H.fl _ ht' rfl
  have F : flux P Wo (blank Wo rr W₀) (top f) = -flux P p.1 (d.rcd ts) p.2 := by
    conv => lhs; arg 2; rw [(ht.mid g.enough).box Q V]
    exact hf
  have hh' := trace_small (x:=flux P p.1 (d.rcd ts) p.2) (y:=a * -f.dot v)
    en ha hω ho hs (by rw [← eq];exact hh)
  rw [F,← abs_neg]
  refine le_trans (le_of_eq ?_) hh'
  congr 1;ring

theorem table_error (hu : u ∈ skin (2^k)) (w : ℝ → Word) (f : Face) :
    |((table Letter.n Q V k rr w (axis f) (plane u f) : ℤ) : ℝ) -
      model P Q V k a v (axis f) (plane u f)| =
    |flux P Wo (blank Wo rr w) (top f) - a * f.dot v * size V k ^ 2| := by
  have h := g.blank_ok hu w
  rw [← g.value hu f,level_model]
  exact aim_flux h.1 h.2 _ _ _ _
end Scene
end FH.C8
#print axioms FH.C8.Scene.inner_error
