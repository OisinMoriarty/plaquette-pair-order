/-
FH.W16_Meet. The meeting point of the operator side (W15_) and the path side (W16_) of Lemma H.7 at stage 0:
ONE weighted word expansion with a diagonal base, valued in jets, coefficient by coefficient. DEFINITIONS ONLY, except `vtx_one`.

`wmat`: weight of a word `l` at times `u` along the states `γ`: diagonal decay `exp(-∫ a(γ))` times the matrix entries.
`wordF`: the same times the probed factor `eventJ (w0 i) (c s i)` of every letter `i` at its time `s` and the density
exposure `N x (state at the readout time)`. `wordJ`: sum over the lengths, the words and the closed state paths, integral over ordered times.
`matW`, `w0W`, `slW`, `diW`, `nuW`: the letters of the model (ordinary events and vertices), in rescaled time and in the site basis.
Base weight 0: skew letters (they have only a slope) and pin letters (absent at zero source).
OPERATOR side: `zex (model …) = pathW …`. PATH side: `allJ … 0 = pathW …`. NEITHER IS PROVED HERE.
`NoPin`: hypothesis that is missing in `W14.Reduce.Data`: no slope on a pin letter.
-/
import FH.W16_Word
import FH.W14_Reduce
open MeasureTheory Matrix FH.AR FH.HI FH.PA FH.PD FH.C86Z FH.C86Z.Physical FH.W13
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W16
open Classical

section model
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
/-- letters of the words: ordinary events and vertices -/
abbrev Itm := EvT d ⊕ (Ysy b ε hor d).V
/-- entries of the letters, times D.τ -/
def matW : Itm b ε hor d → Matrix (Sl d → b.Λ) (Sl d → b.Λ) ℂ
  | .inl e => fun β α => if stL b (Sum.inl e : Ac d) α = some β then (rt P 0 FHG.Fld.zero e.1 : ℂ) else 0
  | .inr v => fun β α => if W14.vtx b ε hor d v.1 β α = v then (D.τ : ℂ) * sit b (FHG.tor d) (v.1.mat D ε hor) β α else 0
def w0W : Itm b ε hor d → ℂ
  | .inl _ => 1
  | .inr v => if v.1.skew = true ∨ Lt.src v.1 ≠ 0 then 0 else 1
def slW (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (s : ℝ) : Itm b ε hor d → E → ℂ
  | .inl e => ρ s (.inl e)
  | .inr v => τ s v
/-- diagonal rate, all labels -/
def diW (α : Sl d → b.Λ) : ℝ := aL b P.μ FHG.Fld.zero α + rf b ε d P.μ FHG.Fld.zero (mk (Y := Ysy b ε hor d) α)
/-- occupation of a site -/
def nuW (x : Pl d) (α : Sl d → b.Λ) : ℝ := b.q (α x)
/-- **the meeting point** -/
def pathW (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (u : T → ℝ) : Jet (Coord T (Pl d) E) :=
  wordJ (J:ℝ) (diW b ε P hor d) (matW b ε P hor d) (w0W b ε hor d) (slW b ε hor d ρ τ) (nuW b d) u
/-- no slope on a pin letter -/
def NoPin (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) : Prop := ∀ s v e, Lt.src v.1 ≠ 0 → τ s v e = 0
/-- one vertex for each letter and entry -/
theorem vtx_one (l : Lt (FHG.tor d)) (β α : Sl d → b.Λ) (v : (Ysy b ε hor d).V) (hv : v.1 = l) :
    W14.vtx b ε hor d v.1 β α = v ↔ v = W14.vtx b ε hor d l β α := by subst hv; exact eq_comm
end model
end FH.W16
#print axioms FH.W16.vtx_one
