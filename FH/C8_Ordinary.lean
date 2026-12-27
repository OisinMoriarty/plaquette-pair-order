/-
Every non-contact cell has inherited ports at the allowed amplitude, including displaced old tiles, under the fresh scheduling requirements.
-/
import FH.C8_Lock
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

structure Ready (Pal : Palette) (P : Params) (Q V : Box) (k : ℕ) (r : Record)
    (W₁ : ℝ → Word) (A : ℝ) (N : Fin 3 → N3 → ℤ) (Np : Fin 3 → N3 → ZMod 2)
    (anc : N3 → Face → ℝ) (u : N3) (E : List Ev) : Prop where
  moves : Moves k u (cell Q V k u) E
  wf : WellFormed (cell Q V k u) (layer (cell Q V k u) r W₁ E)
  half : ∀ b ∈ (layer (cell Q V k u) r W₁ E).acts, b.kind = .half
  anchor : ∀ f, Loose k u f → |anc u f| ≤ A
  ports : ∀ f, Loose k u f →
    Port Pal P (cell Q V k u) (layer (cell Q V k u) r W₁ E) u f (anc u f) N Np

structure Ordinary (P : Params) (Cm : ℝ) (W : Box) (w : Record) : Prop where
  planes : ∀ b ∈ w.acts, ∀ i ≤ 2 ^ lastLevel P.B W.s, W.s ^ (-Cm) ≤ |b.t - tplane W (lastLevel P.B W.s) i|
  sites : w.acts.Pairwise fun b b' => b.u.x = b'.u.x → W.s ^ (-Cm) ≤ |b.t - b'.t|
namespace Scene
variable (g : Scene Pal P c Q V k hk lam l a ω v d ts)
local notation "Wo" => (cell Q V k u)
local notation "C" => (coreBox V k hk)
local notation "rr" => (inherited lam d ts)
include g


local notation "wr" => (layer (cell Q V k u) (inherited lam d ts) W₁ E)
variable (hu : u ∈ skin (2^k)) (h₀ : Ends Q (coreBox V k hk) lam d W₀) (h₁ : Ends Q (coreBox V k hk) lam d W₁)
    (h : Tables P Q V k (inherited lam d ts) W₀ A N Np) (tmt : Ready Pal P Q V k (inherited lam d ts) W₁ A N Np anc u E)
variable (bnd : Bounds P c Q V k l a ω v ε M A)
include bnd

theorem rate (f : Face) (hc : keep P c ≤ Cm) :
    Rate P c.k₀ (unit P V k) (l f) Cm A := by
  obtain ⟨i,hi⟩ := g.d1.Bdy
  have b : b₀ ∣ P.B := ⟨2^i,hi⟩
  simp only [keep,max_le_iff] at hc
  exact ⟨g.b8,b,g.unit_bound.1,g.unit_bound.2.le,g.root.k0,g.smallF f,bnd.tilt f,
    hc.2.1,hc.2.2.1,hc.2.2.2⟩

theorem tiny : A ≤ 1/100 := by
  have h : (100:ℝ) ≤ (2*P.B)^2 := by nlinarith [g.b8]
  linarith [bnd.small,mul_le_mul_of_nonneg_left h bnd.nonneg]

include hu h₁ tmt
theorem checks (ht : ∀ f, ¬ Touch k u f) (hc : keep P c ≤ Cm)
    (hT : T ∈ allTiles P.B Wo) : MeasureTile P Wo wr T Cm A := by
  have m := g.small (mem_skin.mp hu).1
  have z := (mem_allTiles hT).2
  have hz : (P.B:ℝ) ≤ (Wo).s := g.bs
  have hw : 1 ≤ T.width Wo := le_trans (by linarith [g.b8] : (1:ℝ)≤P.B) (all_mem g.bpos hz hT).2.2.2
  rcases which_face g.enough hu T.f with h|h|h
  · exact (g.copies hu h₁ h tmt.moves).measured z g.root rfl g.reg g.small10 g.d1.nu
      (g.rate bnd T.f hc) (g.toFit.clip hu m.lat z _) (shape m z) hw
  · exact (ht _ h).elim
  · exact regular_tile (tmt.ports _ h).reg (fun _ hb => g.layer_lat hu hb)
      hT g.bpos hz (tmt.anchor _ h) m rfl g.d1.nu ((tmt.anchor _ h).trans (g.tiny bnd))
      (le_trans (by linarith [keep8 P c]) hc)

include h₀ h
theorem ordinary (ht : ∀ f, ¬ Touch k u f) (hc : keep P c ≤ Cm) (ho : Ordinary P Cm Wo wr) :
    InhPorts P Cm A Wo wr := by
  obtain ⟨n,p⟩ := g.balanced hu h₀ h₁ tmt.moves h tmt.ports
  have HH := fun T (hT : T ∈ allTiles P.B Wo) => g.checks hu h₁ tmt bnd ht hc hT
  exact ⟨tmt.wf,tmt.half,n,p,fun T hT => (HH T hT).flux,fun T hT => (HH T hT).count,
    fun T hT => (HH T hT).mob,ho.planes,ho.sites⟩

end Scene
end FH.C8
#print axioms FH.C8.Scene.ordinary

