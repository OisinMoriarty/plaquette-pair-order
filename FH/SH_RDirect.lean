/-
  Direct raw-cell estimate. The RootTests parameter contains the
  cap-order condition, and MOk contains the support hypothesis.
  The full one-cell bound therefore holds even with trivial E and O.
-/
import FH.SH_RFinal
import FH.SH_RStatement
noncomputable section
namespace FH.QG.SH
open FH FH.DR FH.X

variable {P₀ : Params} {c : DConst} {Pal : Palette}

set_option maxHeartbeats 800000 in
theorem raw_direct (hfit : Pal.Fits P₀.B) (hnum : 2 * (P₀.B^2 + 16) ≤ Pal.N)
    (hc : A.large ≤ c.Cra) (ht : c.hstar ≤ 1/1024)
    {E : State → Prop} {O : Params → Box → Record → Prop} {cH : ℝ} :
    RawBound E O P₀ c Pal cH R.mainC (R.rhoC P₀) := by
  classical
  intro rs Csep _
  obtain ⟨s₀,hh₀⟩ := R.ready_uniform Pal P₀ c Csep
  refine ⟨R.finalK P₀ c,s₀,R.finalK_nn P₀ c,?_⟩
  intro S L hL hS _ h m Q W lam r I u Ha T N ζ EL t ext
    hh hh2 hm hm' hs hWQ hP hn _ he hi hz ht' hEL _ hroot hraw hcond _ hslot hb hr hv hHa0 hHa ht0 hn0
  have hReady := hh₀ S hS Q.s hs
  have hf : Pal.Fits S.P.B := by rw [hS.same.B];exact hfit
  have hmN : 2 * (S.P.B^2 + 16) ≤ Pal.N := by rw [hS.same.B];exact hnum
  have H := hReady.setup hS.d1 hS.exp hf hmN hc ht hh hh2 hHa0 (hHa.trans (min_le_right _ _))
    hz hroot.2.1.1.2 hcond
  have hu : ∀ f ∉ I, |u f| ≤ R.anchorScale S.P h Ha :=
    fun f h' => (hv f h').trans ((le_add_of_nonneg_right hh.le).trans
      (le_add_of_nonneg_right (by positivity)))
  have hclock := hReady.clock_width hS.exp.σpos
  have n := R.start H hslot.big3 hWQ hS.exp hm' hroot.1 hroot.2.1 hraw hr hslot.sep hu hn
    (hclock.1.trans hclock.2.1) hb
  obtain ⟨d,hd,hle⟩ := R.root_loss H n hS hReady hi hL ht0 hn0 hroot hm hm' hEL ht' rs
  have hg := hReady.lg
  rw [hS.same.τ] at hg
  have hu := H.fill hS (R.incidence_nn hS.d1 hm hReady.pos.le) hd hg hL n hP he
  rw [sub_sub]
  exact A.weaken hle hu

#print axioms raw_direct
end FH.QG.SH
