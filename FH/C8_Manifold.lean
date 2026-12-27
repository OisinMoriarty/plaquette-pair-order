/-
From the simultaneous tables and the local separation inequalities to all shell-cell tests.
-/
import FH.C8_Ordinary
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
variable {W₁ : ℝ → Word} {Cm Csep : ℝ} {anc : N3 → Face → ℝ}
open FH.QG.SH.B (Port)

structure Timed (Pal : Palette) (P : Params) (V W : Box) (k : ℕ) (u : N3)
    (w r : Record) (Cm Csep : ℝ) : Prop where
  ordinary : (∀ f, ¬ Touch k u f) → Ordinary P Cm W w
  separate : ∀ f, Touch k u f → SiteGap Pal w {f} ∧ SepStd P Csep V r W w {f}
namespace Scene
variable (g : Scene Pal P c Q V k hk lam l a ω v d ts)
local notation "Wo" => (cell Q V k u)
local notation "C" => (coreBox V k hk)
local notation "rr" => (inherited lam d ts)
include g


local notation "wr" => (layer (cell Q V k u) (inherited lam d ts) W₁ E)
variable (hu : u ∈ skin (2^k)) (h₀ : Ends Q (coreBox V k hk) lam d W₀) (h₁ : Ends Q (coreBox V k hk) lam d W₁)
    (h : Tables P Q V k (inherited lam d ts) W₀ A N Np) (tmt : Ready Pal P Q V k (inherited lam d ts) W₁ A N Np anc u E)

include hu
theorem elsewhere (ht : Touch k u f) (j : Face) (hj : j ≠ f) : Loose k u j := by
  rcases which_face g.enough hu j with h|h|h
  · exact ((ht.mid g.enough).no_rim _ h).elim
  · exact (hj (ht.unique g.enough h)).elim
  · exact h

include h₀ h₁ h
theorem contact_form (ht : Touch k u f)
    (tm : Timed Pal P V Wo k u wr (d.rcd ts) Cm Csep)
    (hrd : Ready Pal P Q V k rr W₁ A N Np anc u E) :
    Shared P V k u wr (d.rcd ts) f ∧ Plain Pal P V k u wr (d.rcd ts) f Csep (anc u) := by
  have hw := hrd.wf
  have ha := hrd.half
  have hr := g.reads hrd.moves ht h₁
  obtain ⟨zn,zp⟩ := g.balanced hu h₀ h₁ hrd.moves h hrd.ports
  have he := fun j hj => (hrd.ports j (g.elsewhere hu ht j hj)).reg
  obtain ⟨s,t⟩ := tm.separate f ht
  rw [(ht.mid g.enough).box Q V] at hw ha hr zn zp he s t ⊢
  exact ⟨hr.shared g.toMesh ht g.hd hw ha,zn,zp,he,s,t⟩

variable (bnd : Bounds P c Q V k l a ω v ε M A)
include bnd

theorem local_ok {m : ℕ} {Sl : Set (Fin m → ℝ)} {F : (Fin m → ℝ) → List Ev}
    (ne : Sl.Nonempty) (hc : keep P c ≤ Cm)
    (hrd : ∀ t ∈ Sl, Ready Pal P Q V k rr W₁ A N Np anc u (F t))
    (tm : ∀ t ∈ Sl, Timed Pal P V Wo k u (layer Wo rr W₁ (F t)) (d.rcd ts) Cm Csep) :
    LocalOK Pal P Q V k u (fun t => layer Wo rr W₁ (F t)) Sl (d.rcd ts) Cm Csep A := by
  by_cases hf : ∃ f, Touch k u f
  · obtain ⟨f,ht⟩ := hf
    obtain ⟨w,hw⟩ := ne
    refine Or.inr ⟨f,anc u,fun j hj => (hrd _ hw).anchor _ (g.elsewhere hu ht j hj),?_,?_⟩
    · intro t ht' s hs
      exact ((hrd t ht').moves.raw_fixed (ht.fixed g.enough) W₁).trans
        ((hrd s hs).moves.raw_fixed (ht.fixed g.enough) W₁).symm
    · exact fun t ht' => g.contact_form hu h₀ h₁ h ht (tm t ht') (hrd t ht')
  · have ht := not_exists.mp hf
    exact Or.inl fun t ht' => g.ordinary hu h₀ h₁ h (hrd t ht') bnd ht hc ((tm t ht').ordinary ht)
end Scene
end FH.C8
#print axioms FH.C8.Scene.local_ok
