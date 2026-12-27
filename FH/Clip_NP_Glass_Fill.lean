/-
The limit is taken through the two original, fully weighted, conditional
laws. No conditioning on a probability-zero subfamily is performed.
-/
import FH.Clip_NP_Glass_Density
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Lens
open FH.RiskH.Lens
open Classical
open FH.R5 (TC TCl)
open FHG (er)

open General
open FH.R6.CN (Data)
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {hor : Bool} {k : ℕ}
  {a : Ret s.g d J} {b : ℕ → Ret s.g d J} {Y : ℕ → Set ℝ}
  {X : Finset (RC d J)} {G : Finset (MkB d J)}

variable {V : CbB d J} {e : ExB d J} {n : ℕ} {x : Fin n → FHG.V3} {ρ : Fin n → ℝ}
variable {W : HB d J → ℝ≥0∞}

def fill (s : Data) (k : ℕ) (hor : Bool) (V : CbB d J) (G : Finset (MkB d J))
    (W : HB d J → ℝ≥0∞) (e : ExB d J) :=
  ∫⁻ ω, Marked.dens s k hor V G ω * W ω ∂kerC s.P s.g V.1 G e

theorem retained (s : Data) (k : ℕ) (hor : Bool) (V : CbB d J) (G G₁ : Finset (MkB d J))
    (W : HB d J → ℝ≥0∞) (a : Ret s.g d J) :
    fill s k hor V G W (extC V.1 a.1.1 G₁) =
      ∫⁻ ω, observed s k hor V G W ω ∂cond s.P s.g V.1 G G₁ a :=
  ((cover s.g d J s.P hor).ker_lint (e:=extC V.1 a.1.1 G₁) (Fine.ext a.2 _ _) V G
    (fun ω => Marked.dens s k hor V G ω * W ω)).symm

theorem converge (hv : s.Valid) (hp : s.Period k d J) (hor : Bool)
    (prev : ∀ i < k, General.Good s i) (h : Watch V W)
    (hc : (Tail Y)ᶜ.Countable) (hl : Clear J V.1 (Tail Y))
    (hG : ∀ z ∈ G, 0 < dep V.1 z.cell)
    (H : Approx Finset.univ Y a b) (G₁ : Finset (MkB d J)) :
    Tendsto (fun m => fill s k hor V G W (extC V.1 (b m).1.1 G₁)) atTop
      (𝓝 (fill s k hor V G W (extC V.1 a.1.1 G₁))) := by
  have m := (Inset.ctx hv hp hor false prev (Inset.all hv hp hor false prev)).kept
  haveI : IsFiniteMeasure (cond s.P s.g V.1 G G₁ a) :=
    m.mx.kfin V G (extC V.1 a.1.1 G₁)
  simp_rw [retained]
  exact exchange s.P s.g (cb_len V) hl hG (Finset.subset_univ _) H G₁ _
    (measured hv hp hor prev h G) (C:=volumeCap d J V.1) ENNReal.ofReal_ne_top
    (bounded hv hp hor prev h G) (fun _ _ u => limit hv hp hor prev h G hc u)
end FH.RiskH.NP.Lens
#print axioms FH.RiskH.NP.Lens.converge
