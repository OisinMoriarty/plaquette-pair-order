/-
D.10.3 from the six D.9 moment estimates, the small-tilt upper bound, GP and measurability. No D.10.3 failure estimate remains as a hypothesis.
-/
import FH.DT_Union
import FH.DT_Rates
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Ψ : State → ℕ → History → ℝ}
variable {O : Site → Prop} {cper : ℝ}

/-- The same constants control all positive M and every finite family of directions.
    They work both in D.10.2 and in D.10.3, for any required placement offsets. -/
theorem d10_law (hk : 0 < P₀.K) (gp : GP P₀ c Ψ (GPr G14 c) cper)
    (d2 : D2small A G14 P₀ c Ψ) (ms : Meas10 A G14 P₀ c Ψ)
    (d9 : D9 A G14 P₀ c O Ψ) :
    ∃ cp > 0, ∃ C' > 0, TailLaw A G14 P₀ c Ψ cp C' ∧
      ∀ M > 0, ∀ (N : ℕ) (u : Fin N → V3_D), (∀ k, V3_D.sq (u k) = 1) →
        D_10_3O A G14 P₀ c O Ψ cp C' M N u := by
  obtain ⟨cp,hc,C',hC,tail⟩ := tail_law gp d2 ms
  exact ⟨cp,hc,C',hC,tail,fun M hM N u hu => d103_cond hc tail ms d9 (seam_goal hk) hM hu⟩

/-- The exact D.10.3 field of KQ.In13, with M₁ = 0. -/
theorem d103 (hk : 0 < P₀.K) (gp : GP P₀ c Ψ (GPr G14 c) cper)
    (d2 : D2small A G14 P₀ c Ψ) (ms : Meas10 A G14 P₀ c Ψ)
    (d9 : D9 A G14 P₀ c O Ψ) :
    ∃ cp > 0, ∃ C' M₁ : ℝ, ∀ M ≥ M₁, 0 < M → ∀ (N : ℕ) (u : Fin N → V3_D),
      (∀ k, V3_D.sq (u k) = 1) → D_10_3O A G14 P₀ c O Ψ cp C' M N u := by
  obtain ⟨cp,hc,C',_,_,h⟩ := d10_law hk gp d2 ms d9
  exact ⟨cp,hc,C',0,fun M _ => h M⟩

/-- At offset zero and C₀ ≥ 2, the original D.9 and D.10.3 statements suffice verbatim. -/
theorem d103_zero (hk : 0 < P₀.K) (hC : 2 ≤ P₀.C₀) (gp : GP P₀ c Ψ (GPr G14 c) cper)
    (d2 : D2small A G14 P₀ c Ψ) (ms : Meas10 A G14 P₀ c Ψ)
    (d9 : D_9 A P₀ c Ψ) :
    ∃ cp > 0, ∃ C' > 0, ∀ M > 0, ∀ (N : ℕ) (u : Fin N → V3_D),
      (∀ k, V3_D.sq (u k) = 1) → D_10_3 A G14 P₀ c Ψ cp C' M N u := by
  obtain ⟨cp,hc,C',hC',_,h⟩ := d10_law hk gp d2 ms (d9_zero hC d9)
  exact ⟨cp,hc,C',hC',fun M hM N u hu => (d103_iff A G14 P₀ c Ψ).1 (h M hM N u hu)⟩

end FH.DT
#print axioms FH.DT.d10_law
#print axioms FH.DT.d103
#print axioms FH.DT.d103_zero

