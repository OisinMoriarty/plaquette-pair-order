/-
The single-patch flux error follows from the actual trace budget on all walls. The smallness condition only asks for small amplitude after k is fixed.
-/
import FH.C8_Aim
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

def traceAmp (k : ℕ) := Real.sqrt (((2:ℝ)^k)^3)
theorem traceAmp_pos (k : ℕ) : 0 < traceAmp k := by unfold traceAmp; positivity

theorem trace_small {s x y : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (ho : 0 ≤ ω) (ho1 : ω ≤ 1)
    (ht : traceAmp k * a ≤ 1) (h : s^3 * hfun (x / s^2 - y) ≤ ω * (a^2 * (s * 2^k)^3)) :
    |x - y * s^2| ≤ traceAmp k * Real.sqrt ω * a * s^2 := by
  let u := x / s^2 - y
  let t := traceAmp k * Real.sqrt ω * a
  have hp : 0 ≤ t := by unfold t;have := traceAmp_pos k;positivity
  have he : t ≤ 1 := by
    have hz : Real.sqrt ω ≤ 1 := Real.sqrt_le_one.mpr ho1
    have b := mul_le_mul_of_nonneg_left hz (mul_nonneg (traceAmp_pos k).le ha)
    unfold t
    nlinarith
  have hh : hfun u ≤ t^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hs 3)
    refine h.trans (le_of_eq ?_)
    dsimp only [t,traceAmp]
    simp only [mul_pow,Real.sq_sqrt ho,Real.sq_sqrt (show 0 ≤ ((2:ℝ)^k)^3 by positivity)]
    ring
  have h1 : |u| ≤ t := by
    rcases min_le_iff.mp hh with h2|h2
    · nlinarith [sq_abs u,abs_nonneg u]
    · nlinarith
  have b : x - y * s^2 = u * s^2 := by unfold u;field_simp
  rw [b,abs_mul,abs_of_nonneg (sq_nonneg s)]
  exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

theorem dot_flip (f : Face) (v : V3_D) : f.opp.dot v = -(f.dot v) := by
  cases f <;> simp [Face.opp,Face.dot]

namespace Scene
variable (g : Scene Pal P c Q V k hk lam l a ω v d ts)
local notation "Wo" => (cell Q V k u)
local notation "C" => (coreBox V k hk)
local notation "rr" => (inherited lam d ts)
include g


theorem blank_ok (hu : u ∈ skin (2^k)) (w : ℝ → Word) :
    WellFormed Wo (blank Wo rr w) ∧ ∀ b ∈ (blank Wo rr w).acts, b.kind = .half := by
  apply QG.SH.B.good_rec
  rw [blank_acts]
  exact fun b hb => (g.inherited_good hu hb).1

theorem blank_shared (hu : u ∈ skin (2^k)) (ht : Touch k u f)
    (hw : Ends Q C lam d W₀) : Shared P V k u (blank Wo rr W₀) (d.rcd ts) f := by
  obtain ⟨a,b⟩ := g.blank_ok hu W₀
  have m : Moves k u Wo [] := by simp [Moves,hv]
  have h : Reads Wo (blank Wo rr W₀) f d ts := g.reads m ht hw
  rw [(ht.mid g.enough).box Q V] at a b h ⊢
  exact h.shared g.toMesh ht g.hd a b

end Scene
end FH.C8
#print axioms FH.C8.trace_small
#print axioms FH.C8.Scene.blank_shared
