/-
The inherited-data alternative on a non-raw cell can be checked one face at a time. This includes standard faces adjoining a shifted outer wall.
-/
import FH.C8_Kids
import FH.C8_RegTile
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
variable {J : ℕ} {κ R A U : ℝ}
variable {Cm U₀ w₁ : ℝ}
variable {y₁ : ℝ}
variable {z : ℝ} {p : ℕ × ℕ}


structure MeasureTile (P : Params) (W : Box) (w : Record) (T : Tile) (Cm A : ℝ) : Prop where
  flux : |FH.flux P W w T| ≤ A*T.width W^2 + Cm*(1 + T.width W*Real.log (2+T.width W))
  count : T.f.temporal = false → (KP W w T : ℝ) ≤ (A+6*((P.B:ℝ)^2)⁻¹)*T.width W^2 +
    Cm*(1 + T.width W*Real.log (2+T.width W))
  mob : Cm ≤ T.width W → T.f.temporal = true → Mobile (T.sites W) (QF.wf T.f w)

theorem regular_tile (h : RegFace Pal P W w T.f z)
    (hl : ∀ b ∈ w.acts, b.f.temporal = false) (hT : T ∈ allTiles P.B W)
    (hb : 0 < P.B) (hs : (P.B:ℝ) ≤ W.s) (ha : |z| ≤ A)
    (hn : NQ W κ J R) (hj : J = lastLevel P.B W.s) (hν : |P.ν-1| ≤ 1/400)
    (hz : |z| ≤ 1/100) (hc : 4 ≤ Cm) : MeasureTile P W w T Cm A := by
  obtain ⟨hj',ht⟩ := mem_allTiles hT
  have h1 : 1 ≤ T.width W := le_trans (by exact_mod_cast hb : (1:ℝ) ≤ P.B) (all_mem hb hs hT).2.2.2
  have h0 : 4 ≤ Cm * (1 + T.width W*Real.log (2+T.width W)) := by
    refine hc.trans (le_mul_of_one_le_right (by linarith) ?_)
    exact le_add_of_nonneg_right (by have := QF.log2 h1;positivity)
  refine ⟨(flux_abs h hT ha).trans (by linarith),?_,?_⟩
  · intro hf
    refine le_trans ?_ (le_add_of_nonneg_right (by linarith))
    refine count_up (f:=T.f) hn.lat ?_ hj' ht rfl
    exact fun p hp => elementary (T:=mk T.f (lastLevel P.B W.s) p) h hs hb
      (mem_tilesAt_D.mpr ⟨rfl,hp⟩) hf ha
  · intro _ hf
    rw [← hj] at hj'
    refine mobile_up (f:=T.f) hn.lat ?_ hj' ht rfl
    exact fun p hp => mobile_base hn hj hl hν hz h hf hp.1 hp.2

theorem CopyR.measured (h : CopyR Q lam W w T.f) (ht : T ∈ tilesAt T.j)
    (nq : NQ Q κ J R) (hj : J = lastLevel P.B Q.s) (hr : Regular Pal P Q lam l)
    (hv : ∀ f, |l f| ≤ 1/100) (hν : |P.ν-1| ≤ 1/400) (rate : Rate P κ R (l T.f) Cm A)
    (hc : Clip Q W T J) (hs : Shape W κ T) (hw : 1 ≤ T.width W) :
    MeasureTile P W w T Cm A := by
  obtain ⟨m,hm⟩ := h.sample ht nq hj hr hν (by linarith [hv T.f])
  exact ⟨(congrArg (fun x : ℝ => |x|) hm).trans_le (m.fl rate hc hs hw),fun hf => h.sharp ht hf nq hj hr rate hc hs hw,
    fun hh hf => h.mob ht hf nq hj hr hv hν rate hc hs hh⟩
end FH.C8
#print axioms FH.C8.regular_tile
#print axioms FH.C8.CopyR.measured
