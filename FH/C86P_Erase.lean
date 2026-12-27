/-
Erasure of all five new label kinds to FH.C.newFam at zero probes.
-/
import FH.C86P_Layers
open MeasureTheory Filter FH.C
noncomputable section
namespace FH.C86P.Cube.Layers
open Classical
variable {M : PM} {V E : Type} {U : Pot M} {L : Label M 0} {F : C.Fam M 0}
  {S : Layers V E U F} (H : Law M V E) (R : ℝ) (W j : ℕ) (c₀ ε : ℝ)

theorem Agrees.extra (hS : S.Agrees) (hw : UnitDensity M) :
    (S.extra H R W j).Agrees :=
  fun a ω G => gain_base H hw hS.1 (hS.2 a.1) R ω G

theorem Agrees.extend (hS : S.Agrees) (hw : UnitDensity M) :
    (S.extend H R W j).Agrees := by
  intro a ω G
  rcases a with a | a
  · exact hS.1 a ω G
  · exact hS.extra H R W j hw a ω G

theorem Agrees.residual (hS : S.Agrees) (hw : UnitDensity M) (Q : M.Cb)
    (ω : M.Hist) (G : ML M) :
    ((S.residual H R W j Q ω G).base : ℂ) = resF U F R W j Q 0 ω G := by
  rw [Layers.residual, First.base_sub, First.base_one, First.base_exp, First.base_neg,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg,
    (hS.extra H R W j hw).on, resF]

theorem Agrees.part (hS : S.Agrees) (hw : UnitDensity M) (p : Particle F W) :
    (S.part H R W c₀ p).Agrees := by
  cases p with
  | inl a => exact hS.2 a
  | inr a =>
    intro ω G θ s
    change ((-gain H S.old (S.lab a.1) R ω G).base : ℂ) =
      -GA U (F.lab a.1) R 0 ω G
    rw [First.base_neg, Complex.ofReal_neg, gain_base H hw hS.1 (hS.2 _)]

theorem Agrees.group (hS : S.Agrees) (hw : UnitDensity M) (a : CIx F R W) :
    (S.group H R W c₀ a).Agrees := by
  intro ω G θ s
  simp only [Layers.group, cluster, First.base_mul, First.base_fixed, First.base_prod,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ => hS.part H R W c₀ hw (a.1.2 i) ω G (θ i)
    (fun k => s ⟨i,k⟩)

theorem agrees_fail {A : Coef V E L} (hA : A.Agrees) :
    (fail R W A).Agrees := by
  intro ω G θ s
  simp only [fail, C.failed, First.base_mul, First.base_fixed, Complex.ofReal_mul,
    hA ω G θ.1 θ.2]

theorem Agrees.realResidual (hS : S.Agrees) (hw : UnitDensity M)
    {A : Coef V E L} (hA : A.Agrees) : (S.realResidual H R W j ε A).Agrees := by
  intro ω G θ s
  simp only [Layers.realResidual, trueRes, First.base_mul, First.base_fixed, First.base_sum,
    Complex.ofReal_mul, Complex.ofReal_sum, prior, Complex.ofReal_prod,
    hA ω G θ.1 s, hS.residual H R W j hw]

theorem Agrees.dummyResidual (hS : S.Agrees) (hw : UnitDensity M)
    {A : Coef V E L} (hA : A.Agrees) :
    (S.dummyResidual H R W j c₀ ε A).Agrees := by
  intro ω G q s
  simp only [Layers.dummyResidual, dumRes, exclude_base L R ω, First.base_neg,
    Complex.ofReal_neg, First.base_sum, Complex.ofReal_sum, First.base_mul,
    Complex.ofReal_mul, trial_base H hw hS.1 hA, hS.residual H R W j hw]

theorem Agrees.step (hS : S.Agrees) (hw : UnitDensity M) :
    (S.step H R W j c₀ ε).Agrees := by
  refine ⟨hS.extend H R W j hw, ?_⟩
  intro a
  rcases a with a | a | ⟨k,a⟩
  · exact hS.group H R W c₀ hw a
  · exact hS.2 a.1
  · fin_cases k
    · exact agrees_fail R W (hS.2 a.1)
    · exact hS.realResidual H R W j ε hw (hS.2 a.1)
    · exact hS.dummyResidual H R W j c₀ ε hw (hS.2 a.1)

#print axioms Agrees.extra
#print axioms Agrees.extend
#print axioms Agrees.residual
#print axioms Agrees.part
#print axioms Agrees.group
#print axioms agrees_fail
#print axioms Agrees.realResidual
#print axioms Agrees.dummyResidual
#print axioms Agrees.step
end FH.C86P.Cube.Layers
