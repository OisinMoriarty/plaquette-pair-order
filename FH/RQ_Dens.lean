/-
RQ_Dens. `W14.Asm.RwP` and `W14.Asm.RdP`: the jets of the inner density and of the whole density on the retained histories.
* `leg_chg`  the change of variables `chg` cancels lam and puts the phase ζ on the event slopes;
* `path_tj`  the jet of `pathJ` at zero background with all constants 1;
* `mv`       a retained history (`chosen 0`) has no pin event. This is needed: `evw` has no slope on a pin, `ordinary` and `wholeJ`
             have one, and pins do occur in `EvT d`. On ALL histories the two statements would be false.
-/
import FH.W14_Asm
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.RQ
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.C86Z FH.C86Z.Physical FH.W13 FH.W14 FH.W14.Probe FH.W14.Rel FH.W14.Asm
open FH.RiskH.NP.General (chosen)

section
variable {d J : ℕ} [NeZero d] [NeZero J] {S E : Type} [Fintype S] [Fintype E] {lam r : ℝ} {u : S → ℝ}
  {ρ' : ℝ → Ac d → E → ℝ} {ζ : E → ℂ} {x : Fin 4 → Coord S (Pl d) E}

theorem leg_chg (hl : 0 < lam) (f : Coord S (Pl d) E → ℂ) (z : C.Fld) :
    leg d x lam (chg d lam x ζ z) f = ∑ i, z i * (zc d ζ (x i) * f (x i)) := by
  have h : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  unfold leg chg
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

theorem dens_tj (hl : 0 < lam) (hr : 0 < r) (h : Pl d → ℝ → ℝ) :
    Tj x r (fun z => dens d u x lam (chg d lam x ζ z) h) (FH.C86Z.weight (exposure fun t p => (h p (u t) : ℂ)) (0 : Coord S (Pl d) E → ℂ)) := by
  have e : (fun a => zc d ζ a * (exposure fun t p => (h p (u t) : ℂ)) a) = (exposure fun t p => (h p (u t) : ℂ) : Coord S (Pl d) E → ℂ) := by
    funext a; rcases a with ⟨t, p⟩ | e <;> simp [zc, exposure]
  have w : FH.C86Z.weight (exposure fun t p => (h p (u t) : ℂ)) (0 : Coord S (Pl d) E → ℂ) = expJ (linear (exposure fun t p => (h p (u t) : ℂ))) := by
    have b : (Jet.base 1 : Jet (Coord S (Pl d) E)) = 1 := map_one Jet.scalar
    simp [FH.C86Z.weight, b]
  rw [w, ← e]
  exact ((Tj.lin hr _).expZ hr).congr hr fun z _ => by unfold Probe.dens; rw [leg_chg hl]

theorem ev_tj (hl : 0 < lam) (hr : 0 < r) (s : ℝ) (a : EvT d) (ha : a.1.isPin = false) :
    Tj x r (fun z => evw d ρ' x lam (chg d lam x ζ z) s (.inl a)) (eventJ 1 (FH.W14.Asm.cx ζ ρ' s (.inl a)) (0 : Coord S (Pl d) E → ℂ)) := by
  have m : isMv (.inl a : Ac d) = true := by simp [isMv, ha]
  have e : (fun i => zc d ζ i * (eventOnly fun e => (ρ' s (.inl a) e : ℂ)) i) = (eventOnly (FH.W14.Asm.cx ζ ρ' s (.inl a)) : Coord S (Pl d) E → ℂ) := by
    funext i; rcases i with i | e <;> simp [zc, eventOnly, FH.W14.Asm.cx]
  have w : eventJ 1 (FH.W14.Asm.cx ζ ρ' s (.inl a)) (0 : Coord S (Pl d) E → ℂ) = Jet.base 1 + linear (eventOnly (FH.W14.Asm.cx ζ ρ' s (.inl a))) := by simp [eventJ]
  rw [w, ← e]
  exact ((Tj.const hr 1).add hr (Tj.lin hr _)).congr hr fun z _ => by simp only [evw, if_pos m]; rw [leg_chg hl]

theorem one_tj (hr : 0 < r) : Tj x r (fun _ => 1) (eventJ 1 (0 : E → ℂ) (0 : Coord S (Pl d) E → ℂ)) := by
  have z : linear (eventOnly (0 : E → ℂ)) = (0 : Jet (Coord S (Pl d) E)) := by
    have : (eventOnly (0 : E → ℂ) : Coord S (Pl d) E → ℂ) = fun _ => 0 := by funext i; rcases i with i | e <;> rfl
    rw [this]; ext v; simp [linear, atom, Jet.sum_cf]
  have w : eventJ 1 (0 : E → ℂ) (0 : Coord S (Pl d) E → ℂ) = Jet.base 1 := by simp [eventJ, z]
  rw [w]; exact Tj.const hr 1

/-- the common form of the two densities -/
theorem path_tj (hr : 0 < r) {ι : Type} [Fintype ι] {A : C.Fld → ℂ} {B : ι → C.Fld → ℂ} {f : S → Pl d → ℂ} {g : ι → E → ℂ}
    (hA : Tj x r A (FH.C86Z.weight (exposure f) (0 : Coord S (Pl d) E → ℂ))) (hB : ∀ i, Tj x r (B i) (eventJ 1 (g i) (0 : Coord S (Pl d) E → ℂ))) :
    Tj x r (fun z => A z * ∏ i, B i z) (pathJ 1 f (fun _ => 1) g 0) := by
  have b : (Jet.base 1 : Jet (Coord S (Pl d) E)) = 1 := map_one Jet.scalar
  unfold pathJ
  rw [b, one_mul]
  exact hA.mul hr (Tj.prod hr _ fun i _ => hB i)

/-- no pin event on a retained history -/
theorem mv {γ : HB d J} (h : γ ∈ chosen 0 d J) (i : Fin γ.1.1.1) (a : EvT d) (e : γ.1.1.2.2 i = .inl a) : a.1.isPin = false :=
  h.2 rfl (γ.1.2 i) a (by unfold acs; exact List.mem_ofFn.2 ⟨i, by rw [e]⟩)
end

/-- the jets of the inner density -/
theorem rwP : RwP := by
  intro P hor d J _ _ S E _ _ lam r u hu ρ' ζ x hl hr Q ω
  refine path_tj hr (dens_tj hl hr (C86B.proxy Q.1 J ω.1.1)) fun i => ?_
  unfold ordinary
  by_cases q : inA Q.1 J (ω.1.1.2 i, ω.1.1.1.2.2 i)
  · simp only [if_pos q]
    cases e : ω.1.1.1.2.2 i with
    | inl a => exact ev_tj hl hr _ a (mv ω.2 i a e)
    | inr p => exact one_tj hr
  · simp only [if_neg q]
    exact one_tj hr

/-- the jets of the whole density -/
theorem rdP : RdP := by
  intro P hor d J _ _ S E _ _ lam r u hu ρ' ζ x hl hr γ
  refine path_tj hr (dens_tj hl hr fun p t => ((vl γ.1.1 p t).n : ℝ)) fun i => ?_
  dsimp only
  cases e : γ.1.1.1.2.2 i with
  | inl a => exact ev_tj hl hr _ a (mv γ.2 i a e)
  | inr p => exact one_tj hr

#print axioms rwP
#print axioms rdP
end FH.RQ
