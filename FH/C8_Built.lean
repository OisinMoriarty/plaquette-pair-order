/-
Realization of a geometric shell for every admissible core datum, with the required volume and price.
-/
import FH.C8_Choose
import FH.C8_Apply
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
namespace Wall
open Finset Classical
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile
  old layer Good amount mem_layer mem_old diff plane side Port xp yp tile_box tile_card
  oriented paint child paint_children child_bounds valAt val_root val_children actual_flux add_down)
variable {Q V W : Box} {k m n b : ℕ} {P : Params} {c : DConst} {Pal : Palette}
    {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2} {A : ℝ} {u y : N3} {f : Face}
    {p : ZMod 2} {N : ℤ} {l r : Record} {x : Site} {t : ℝ} {T : Tile} {E : List Ev}
    {w : ℝ → Word}
open FH.QG.SH.B (InSlot Through event)
variable {i j : Entry k n F Fp} {t' : ℝ} {a : Action} {hk : 5 ≤ k}
open FH.QG.SH.B (Play mem_side tile_side)
variable {s : Entry k (dep P V k) F Fp → ℝ} {lam : Record} {L : List Ev}
    {x : Tag k (dep P V k)} {z : Fin 2}

open FH.QG.SH.B (Pick hv_time)
variable {r₀ : Record} {Cm δ : ℝ}
variable {w₀ : ℝ → Word} {v : V3_D} {ω a₀ ε M : ℝ}
    {d : CoreDatum} {ts : Fin d.n → ℝ} {l₀ : Face → ℝ}

open FH.QG.SH.B (play_of ordered_slots)
variable {C₅ : ℝ}

namespace Schedule
variable (g : Scene Pal P c Q V k hk lam l₀ a₀ ω v d ts)
local notation "rr" => (inherited lam d ts)
local notation "Wo" => (cell Q V k u)
local notation "dd" => (delta V.s)
include g

variable {Z₀ : ℕ} {Sl : Set (Fin Z₀ → ℝ)}
    {e : Fin Z₀ ≃ Entry k (dep P V k) F Fp}

variable (bnd : Bounds P c Q V k l₀ a₀ ω v ε M A)
    (hc : keep P c ≤ Cm) (hs : ((2:ℝ)^k)^3 ≤ size V k)
include bnd hc hs
theorem pieces (h₀ : Ends Q (coreBox V k hk) lam d w₀)
    (h : Tables P Q V k rr w₀ A F Fp)
    (law : Law Pal P c Q V k F A) (ne : Sl.Nonempty) (o : Order Q V Pal lam d ts e Sl)
    (i : Jx k) :
    LocalOK Pal P Q V k (ix _ i)
      (shellRc (boxes Q V k hk) lam (words Pal P Q V k F Fp w₀) d ts (events Q V Pal e) i)
      Sl (d.rcd ts) Cm 6 A := by
  have hu := ix_mem (2^k) i
  have h₁ : Ends Q (coreBox V k hk) lam d (words Pal P Q V k F Fp w₀) := Sites.fixed g.toFit h₀
  have hfun : shellRc (boxes Q V k hk) lam (words Pal P Q V k F Fp w₀) d ts (events Q V Pal e) i =
      fun t => layer (cell Q V k (ix _ i)) rr (words Pal P Q V k F Fp w₀) (lst t (events Q V Pal e)) :=
    funext fun _ => g.toFit.endpoint hu g.hd g.hr.2.2.2.wf
  rw [hfun]
  exact g.local_ok hu h₀ h₁ h bnd ne hc
    (fun _ ht => (realize g law o ht).ready hu)
    (fun _ ht => timed g hu (realize g law o ht) (o _ ht).2 hs hc _)

theorem plan (ex : ExpOk P) (ha : roomCost k ≤ Pal.len * V.s^3)
    (hb : 3*V.s^P.ζ ≤ size V k) (h5 : c5Cost M ≤ C₅) :
    Nonempty (Plan Pal P c Q V k hk lam d ts Cm 6 A (a₀^2 * V.s^3)
      (C₅ * (ω + 1/2^k) * (a₀^2 * V.s^3)) (budget k)) := by
  let w₀ := initial Q (coreBox V k hk) lam d
  have h₀ : Ends Q (coreBox V k hk) lam d w₀ := Sites.init g.toFit
  obtain ⟨F,Fp,h⟩ := g.tables bnd h₀
  have law : Law Pal P c Q V k F A := ⟨g.toMesh,g.fit,g.slots,bnd.nonneg,bnd.small,h.bound⟩
  obtain ⟨b,e,Sl,nb,ne,me,hv,o⟩ := choose g ex law ha Fp
  let W₁ := words Pal P Q V k F Fp w₀
  have h₁ : Ends Q (coreBox V k hk) lam d W₁ := Sites.fixed g.toFit h₀
  obtain ⟨parts⟩ := make_parts g.toMesh g.hr hb ex.σpos.le bnd.vbound bnd.o h5 ne
    (pieces g bnd hc hs h₀ h law ne o)
  exact ⟨⟨W₁,b,events Q V Pal e,Sl,ne,me,hv,nb,h₁.w0,h₁.w1,h₁.lo,h₁.hi,
    fun _ ht => passes_free g law o ht,parts⟩⟩

end Schedule

theorem built (g : Frame Pal P c Q V k lam l₀)
    (bnd : Bounds P c Q V k l₀ a₀ ω v ε M A)
    (hc : keep P c ≤ Cm) (hs : ((2:ℝ)^k)^3 ≤ size V k)
    (ex : ExpOk P) (ha : roomCost k ≤ Pal.len * V.s^3)
    (hb : 3*V.s^P.ζ ≤ size V k) (h5 : c5Cost M ≤ C₅) :
    Built Pal P c Q V k hk lam a₀ ω v Cm 6 A (a₀^2 * V.s^3)
      (C₅ * (ω + 1/2^k) * (a₀^2 * V.s^3)) (budget k) :=
  fun _ _ hd hr => Schedule.plan ⟨g,hd,hr⟩ bnd hc hs ex ha hb h5
end Wall
end FH.C8
#print axioms FH.C8.Wall.built
