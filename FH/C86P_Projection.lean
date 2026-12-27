/-
The zeroth component in the C86P construction agrees with the *existing*
complex potential at zero field. This is a coordinate identity, not an
interchange of differentiation with summation or integration.
-/
import FH.C86P_Cube
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Filter FH.C
noncomputable section
namespace FH.C86P.Cube
open Classical
variable {M : PM} {V E : Type} {U : Pot M} {L : Label M 0}
    {P : Old V E U} {A : Coef V E L} {n : ℕ}

def UnitDensity (M : PM) : Prop := ∀ Q ω, M.wi Q 0 ω = 1

def Old.Agrees (P : Old V E U) : Prop :=
  ∀ i ω G, ((P.val i ω G).base : ℂ) = U.val i ω G 0

def Coef.Agrees (A : Coef V E L) : Prop :=
  ∀ ω G θ s, ((A.val ω G θ s).base : ℂ) = L.f ω G θ s 0

theorem Old.Agrees.on (hP : P.Agrees) (X : Finset M.Cell) (ω : M.Hist) (G : ML M) :
    ((P.on X ω G).base : ℂ) = U.on X 0 ω G := by
  rw [Old.on, First.base_total, Complex.ofReal_tsum, Pot.on]
  refine tsum_congr fun i => ?_
  by_cases h : Disjoint (U.sup i) X <;> simp [Old.terms, h, hP i ω G]

theorem Old.Agrees.tot (hP : P.Agrees) (ω : M.Hist) (G : ML M) :
    ((First.total fun i => P.val i ω G).base : ℂ) = U.tot 0 ω G := by
  rw [First.base_total, Complex.ofReal_tsum, Pot.tot]
  exact tsum_congr fun i => hP i ω G

variable (H : Law M V E)

theorem ordinary_base (hw : UnitDensity M) (hP : P.Agrees)
    (Q : M.Cb) (e : M.Ext) (ω : M.Hist) (G : ML M) :
    ((ordinary H P Q e ω G).base : ℂ) =
      M.wi Q 0 ω * Complex.exp (U.on (M.cells Q) 0 ω G) := by
  rw [ordinary, First.base_mul, First.base_weight, First.base_exp,
      Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_exp, hP.on, hw]

theorem dInt_base (hw : UnitDensity M) (hP : P.Agrees) (Q : M.Cb) (e : M.Ext) :
    ((dInt H P Q e).base : ℂ) = Dint (g := 0) U 0 Q e := by
  rw [dInt, First.base_mean, ← integral_complex_ofReal, Dint]
  exact integral_congr_ae (Eventually.of_forall fun ω => ordinary_base H hw hP Q e ω ∅)

theorem nInt_base (hw : UnitDensity M) (hP : P.Agrees) (hA : A.Agrees)
    (q : Tr M n) (i : Fin n) (e : M.Ext) :
    ((nInt H P A q i e).base : ℂ) = Nint U L 0 q i e := by
  rw [nInt, First.base_mean, ← integral_complex_ofReal, Nint]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  dsimp only [inner, First.base_mean]
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only [integrand]
  rw [First.base_mul, First.base_mul, First.base_fixed, Complex.ofReal_mul,
    Complex.ofReal_mul, ordinary_base H hw hP, hA, prior, Complex.ofReal_prod]

theorem trial_base (hw : UnitDensity M) (hP : P.Agrees) (hA : A.Agrees)
    (q : Tr M n) (i : Fin n) (ω : M.Hist) (G : ML M) :
    ((trial H P A q i ω G).base : ℂ) = GAi U L 0 q i ω G := by
  simp only [trial, GAi, First.guarded]
  split
  · rw [First.base_ratio, Complex.ofReal_div, nInt_base H hw hP hA, dInt_base H hw hP]
  · simp

theorem exclude_base (L : Label M 0) (R : ℝ) (ω : M.Hist) (G : ML M) (z : First V E) :
    ((exclude L R G z).base : ℂ) = excl L R ω G z.base := by
  simp only [exclude, excl]
  split <;> simp

theorem gain_base (hw : UnitDensity M) (hP : P.Agrees) (hA : A.Agrees)
    (R : ℝ) (ω : M.Hist) (G : ML M) :
    ((gain H P A R ω G).base : ℂ) = GA U L R 0 ω G := by
  rw [gain, exclude_base L R ω, GA, First.base_mean, ← integral_complex_ofReal]
  apply congrArg (excl L R ω G)
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only
  rw [First.base_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => trial_base H hw hP hA q i ω G

theorem den_ne_zero (hw : UnitDensity M) (hP : P.Agrees) {Q : M.Cb} {e : M.Ext}
    (hd : Dint (g := 0) U 0 Q e ≠ 0) : (dInt H P Q e).base ≠ 0 := by
  rw [← dInt_base H hw hP] at hd
  exact fun h => hd (by rw [h, Complex.ofReal_zero])

#print axioms Old.Agrees.on
#print axioms Old.Agrees.tot
#print axioms ordinary_base
#print axioms dInt_base
#print axioms nInt_base
#print axioms trial_base
#print axioms exclude_base
#print axioms gain_base
#print axioms den_ne_zero
end FH.C86P.Cube
