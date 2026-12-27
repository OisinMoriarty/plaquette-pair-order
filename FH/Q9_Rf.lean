/-
Q9_Rf. **`Asm.RfP` is proved** (`rfP`): along the strengths `chg ζ z`, the coefficient of a probed primary label has the jet `primaryJ`.
`leg_chg` : the strength lam and the phases ζ disappear in the linear form. `leg_dens`, `leg_ev`, `tj_dens`, `tj_ev`: the density
factor and one affine event factor; common to RwP, RdP, RfP. True for all slopes (no measurability, bound or NoPin), for repeated
coordinates, and vacuous or trivial for empty S, E. Only lam ≠ 0 and 0 < r are used.
-/
import FH.W14_Asm
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.Q9
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.C86Z FH.C86Z.Physical FH.W13 FH.W14 FH.W14.Probe FH.W14.Rel FH.W14.Asm

variable {d J : ℕ} [NeZero d] [NeZero J] {S E : Type} [Fintype S] [Fintype E] {lam r : ℝ} {u : S → ℝ} {ζ : E → ℂ}
  {x : Fin 4 → Coord S (Pl d) E}

/-- lam and the phases disappear -/
theorem leg_chg (hl : lam ≠ 0) (z : C.Fld) (f : Coord S (Pl d) E → ℂ) :
    leg d x lam (chg d lam x ζ z) f = ∑ i, z i * (zc d ζ (x i) * f (x i)) := by
  have : (lam:ℂ) ≠ 0 := by exact_mod_cast hl
  unfold leg chg
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

/-- a linear form with the phases -/
theorem tj_leg (h0 : 0 < r) (hl : lam ≠ 0) (f g : Coord S (Pl d) E → ℂ) (h : ∀ a, zc d ζ a * f a = g a) :
    Tj x r (fun z => leg d x lam (chg d lam x ζ z) f) (linear g) :=
  (Tj.lin h0 g).congr h0 fun z _ => by
    show _ = leg d x lam (chg d lam x ζ z) f
    rw [leg_chg hl]; exact Finset.sum_congr rfl fun i _ => by rw [h]

/-- one affine factor -/
theorem tj_ev (h0 : 0 < r) (hl : lam ≠ 0) (a : ℂ) (f : E → ℝ) :
    Tj x r (fun z => a + leg d x lam (chg d lam x ζ z) (eventOnly fun e => (f e : ℂ))) (eventJ a (fun e => ζ e * f e) 0) := by
  have h := (Tj.const (x := x) h0 a).add h0 (tj_leg (x := x) (ζ := ζ) h0 hl (eventOnly fun e => (f e : ℂ)) (eventOnly fun e => ζ e * f e)
    fun c => by rcases c with c | e <;> simp [zc, eventOnly])
  simpa [eventJ] using h

/-- the density factor -/
theorem tj_dens (h0 : 0 < r) (hl : lam ≠ 0) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (h : Pl d → ℝ → ℝ) :
    Tj x r (fun z => Probe.dens d u x lam (chg d lam x ζ z) h) (FH.C86Z.weight (exposure fun t p => (Readout.sample u hu).read t (h p)) (0 : Coord S (Pl d) E → ℂ)) := by
  have k := (tj_leg (x := x) (ζ := ζ) h0 hl (exposure fun t p => (h p (u t) : ℂ)) (exposure fun t p => (Readout.sample u hu).read t (h p))
    fun c => by rcases c with ⟨t, p⟩ | e <;> simp [zc, FH.C86Z.exposure, Readout.sample]).expZ h0
  have one : (Jet.base 1 : Jet (Coord S (Pl d) E)) = 1 := map_one Jet.scalar
  simpa [FH.C86Z.weight, Probe.dens, one] using k

/-- **the jets of the start family** -/
theorem rfP : Asm.RfP := by
  intro D b ε P hor d J _ _ S E _ _ c lam r u hu ρ' τ' ζ x hl h0 Z γ G θ s
  exact (Tj.const h0 _).mul h0 ((tj_dens h0 hl.ne' hu _).mul h0 (Tj.prod h0 Finset.univ fun i _ => tj_ev h0 hl.ne' _ _))
end FH.Q9
#print axioms FH.Q9.rfP
