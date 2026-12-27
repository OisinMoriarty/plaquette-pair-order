/-
FH.S8_Final. The screened finite-price extension of an arbitrary
inner history, with the full relative loss in Lemma B.12.
-/
import FH.S8_MWeight
import FH.X_F1
open scoped ENNReal
noncomputable section
namespace FH.S8
open FH

theorem b12 {X : Fixd} (hX : FixOk X) (hB : 8192 ≤ (X.P₀.B:ℝ)) :
    FH.U.X.Need_B_12 X := by
  have m := hX.pos.2.2.2.2.2.2.2.1
  have t := X.P₀.hτ
  obtain ⟨s₀,hl⟩ := R7.lg_ev X.P₀.τ hX.g11.1
  refine ⟨frameC X.P₀.τ (3*X.P₀.B) X.Cst + 144,by unfold frameC slabC; positivity,
    max s₀ (4*W8.tol X.P₀.B),?_⟩
  intro P Φ Q H Ha lam ext w w' same _ sm hm hp hc hs _ hsH hHa g tests he h1 h2 x low
  have hbe := same.2.2.2.2.2.2.2.2.1
  have hℓ : R7.Lg P.τ P.σ Q.s := by
    rw [same.1,same.2.2.1];exact hl _ (le_of_max_le_left hs)
  have ha : Ha ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hHa.trans hsH)
  obtain ⟨hi,z⟩ := inset (P:=P) hc (by rw [hbe];exact hB) (by rw [hbe];exact le_of_max_le_right hs)
  obtain ⟨hw,hd,hcap⟩ := g
  obtain ⟨hpar,a₂,a₃,a₄⟩ := tests
  obtain ⟨c,safe'⟩ := schedule hc hw hd hsH a₂ a₃ a₄
  obtain ⟨t0,t1,ta,tb⟩ := safe z safe'
  have r := regular hp (hm.trans (mul_le_of_le_one_right m.le sm))
  obtain ⟨V,D,U,f⟩ := hi.frame
  have wit : Live Q lam := fun a ha => ⟨(hw a ha).1,(hw a ha).2.1,(hw a ha).2.2.1⟩
  rw [open_eq] at low
  have wrap := f.lower (u:=lam.wlo) (v:=lam.whi) r (by positivity) hℓ ha c t0 t1 ta tb wit
    (erase_ok he) hpar.2.2.1 ((even hc hi h1).trans (even hc hi h2).symm) (hi.empty hw hd hcap V) low
  apply lower_mono _ (restore hp he hi.szq (R7.gOf_mem _).1 wrap)
  change _ ≤ x - frameC P.τ (3*P.B) X.Cst * br12 P Ha Q.s - 144 * Q.s^2
  rw [same.1,hbe]
  linarith only [br_le P Ha (show 1 ≤ Q.s by linarith [hℓ.s3])]

#print axioms b12
end FH.S8
