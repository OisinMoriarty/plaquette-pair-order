/-
A contact uses the virtual cube as its root. The root record retains exactly the chosen wall, including its ordering, while the opposite cell words are fixed over the time windows.
-/
import FH.C8_Account
import FH.C8_Plan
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
variable {M C₅ : ℝ} {p : Box × Tile}
variable {Pal : Palette} {Csep A Cm : ℝ} {b : Face → ℝ}

structure Plain (Pal : Palette) (P : Params) (V : Box) (k : ℕ) (u : N3)
    (w r : Record) (f : Face) (Csep : ℝ) (b : Face → ℝ) : Prop where
  net : netCount (sub V k u) w = 0
  par : netParity (sub V k u) w = 0
  std : ∀ t ≠ f, RegFace Pal P (sub V k u) w t (b t)
  site : X.SiteGap Pal w {f}
  sep : SepStd P Csep V r (sub V k u) w {f}

namespace Shared
variable (d : Shared P V k u w r f) (g : Mesh P c Q V k)
    (h : Plain Pal P V k u w r f Csep b)
local notation "C" => (sub V k u)
include d g h

theorem sep : X.SepC Pal P Csep V (raw w f) C w {f} := by
  have hn : 5 ≤ 2^k := by have := g.toFit.num;omega
  have hm := d.touch.mid hn
  have e := QG.SH.B.no_add d.half
  have ef := QG.SH.B.no_add (QG.SH.B.raw_half d.half f)
  refine ⟨?_,by simp [ef],fun a ha _ => d.half a ha,?_,?_,by simp [e],by simp [e],
    by simp [e],by simp [e],by simp [e],by simp [e],h.site⟩
  · have hr := h.sep.new
    exact ⟨fun a ha hf =>
      ⟨fun t ht => (hr.1 a ha hf).1 t (d.clock.subset ht),(hr.1 a ha hf).2⟩,hr.2⟩
  · intro i hi
    refine ⟨2^(dep P V k) * u 2 + i, ?_, ?_⟩
    · change i ≤ 2 ^ dep P V k at hi
      have he := Nat.mul_le_mul_left (2 ^ dep P V k) (hm.lt 2)
      rw [Nat.mul_succ] at he
      rw [g.last,add_comm k (dep P V k),pow_add];omega
    · rw [g.last];exact Mid.tp_eq V k u (dep P V k) i
  · intro a ha hk
    rw [d.half a ha] at hk
    contradiction

theorem box (hr : X.CoreRec P a ω v V k hk r) (hs : 3 * V.s ^ P.ζ ≤ size V k) :
    RawBox Pal P P.h₀ C w {f} b := by
  refine ⟨d.wf,fun t ht => h.std t (by simpa using ht),h.net,h.par,?_,?_⟩
  · cases f <;> simp
  · intro T hT hf
    exact d.good g hr hs hT (mem_singleton.mp hf)
end Shared
end FH.C8
#print axioms FH.C8.Shared.sep
