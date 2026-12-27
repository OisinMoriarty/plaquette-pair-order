/-
Assemble the local estimates over a common family of new time windows. Raw cells use one fixed half-record throughout the entire family.
-/
import FH.C8_Leaf
import FH.C8_Reduce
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
variable {N : ℕ} {Sl : Set (Fin N → ℝ)} {wr : (Fin N → ℝ) → Record} {s : Fin N → ℝ}

def Leaf (Pal : Palette) (P : Params) (V : Box) (k : ℕ) (u : N3)
    (wr : (Fin N → ℝ) → Record) (Sl : Set (Fin N → ℝ)) (r : Record) (f : Face)
    (Csep A : ℝ) (b : Face → ℝ) : Prop :=
  (∀ g ≠ f, |b g| ≤ A) ∧ (∀ t ∈ Sl, ∀ t' ∈ Sl, raw (wr t) f = raw (wr t') f) ∧
    ∀ t ∈ Sl, Shared P V k u (wr t) r f ∧ Plain Pal P V k u (wr t) r f Csep b

theorem contact (g : Mesh P c Q V k) (hr : X.CoreRec P a ω v V k hk r)
    (hs : 3 * V.s ^ P.ζ ≤ size V k) (hσ : 0 ≤ P.σ)
    (hv : Real.sqrt (V3_D.sq v) ≤ M) (h : Leaf Pal P V k u wr Sl r f Csep A b)
    (hs' : s ∈ Sl) :
    Contact Pal P Csep V.s A (a^2*V.s^3) (cell Q V k u) wr Sl f b
      V (raw (wr s) f) (reserve P V k u a M v r) := by
  have x := (h.2.2 _ hs').1
  have m := x.touch.mid (show 5 ≤ 2^k by have := g.toFit.num;omega)
  rw [m.box Q V]
  refine ⟨fun i hi => h.1 i (by simpa using hi),rfl,x.root g hr hs hσ,
    QG.SH.B.no_add_Q (QG.SH.B.raw_half x.half f) g.d1.h0pos.le V,?_⟩
  intro t ht
  rw [h.2.1 _ hs' _ ht]
  obtain ⟨d,p⟩ := h.2.2 t ht
  exact ⟨m.rawFrom g _ _,by simp [QG.SH.B.no_add d.half],d.sep g p,d.box g p hr hs,
    fun _ hT hf hb => (d.small g hr hT (mem_singleton.mp hf) hb).le,d.sum g a hv,d.bads g hr hσ⟩

def LocalOK (Pal : Palette) (P : Params) (Q V : Box) (k : ℕ) (u : N3)
    (wr : (Fin N → ℝ) → Record) (Sl : Set (Fin N → ℝ)) (r : Record)
    (Cm Csep A : ℝ) : Prop :=
  (∀ t ∈ Sl, InhPorts P Cm A (cell Q V k u) (wr t)) ∨
    ∃ f b, Leaf Pal P V k u wr Sl r f Csep A b

theorem make_parts (g : Mesh P c Q V k) (hr : X.CoreRec P a ω v V k hk r)
    (hs : 3 * V.s ^ P.ζ ≤ size V k) (hσ : 0 ≤ P.σ)
    (hv : Real.sqrt (V3_D.sq v) ≤ M) (hω : 0 ≤ ω) (hc : c5Cost M ≤ C₅)
    {ww : Jx k → (Fin N → ℝ) → Record} (ne : Sl.Nonempty)
    (hl : ∀ i, LocalOK Pal P Q V k (ix _ i) (ww i) Sl r Cm Csep A) :
    Nonempty (Parts Pal P Cm Csep V.s A (a^2*V.s^3)
      (C₅ * (ω + 1/2^k) * (a^2*V.s^3)) (boxes Q V k hk) ww Sl) := by
  obtain ⟨s,hs'⟩ := ne
  let inh := fun i => ∀ t ∈ Sl, InhPorts P Cm A (cell Q V k (ix _ i)) (ww i t)
  have pick : ∀ i : Jx k, ∃ f b, ¬ inh i → Leaf Pal P V k (ix _ i) (ww i) Sl r f Csep A b := by
    intro i
    rcases hl i with hi | ⟨f,b,h⟩
    · exact ⟨.thi,fun _ => 0,fun hn => (hn hi).elim⟩
    · exact ⟨f,b,fun _ => h⟩
  choose f b hb using pick
  exact ⟨⟨inh,f,b,fun _ => V,fun i => raw (ww i s) (f i),
    fun i => reserve P V k (ix _ i) a M v r,fun _ h => h,
    fun i hi => contact g hr hs hσ hv (hb i hi) hs',fun _ => reserve_nn g ..,reserve_le g hr hω hc⟩⟩
end FH.C8
#print axioms FH.C8.make_parts
