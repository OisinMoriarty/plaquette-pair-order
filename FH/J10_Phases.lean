/- Recover a positive-measure family of phases from the normalized mass
   averaged over one unit interval. Using the lower integral avoids any
   measurable-choice assumption on the selected spatial translation. -/
import FH.J10_AE
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J10
open FH FH.HX.Sh FH.HX.Cu FH.HX.Cu.J9 FH.J8
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}
  {lam : Record} {b : V3_D} {n : ℕ}

open FH.J9
variable {ℓ L : List Ev} {u w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}

open Classical
local notation "tm" => FH.HX.Cu.tmE

variable {V : Box} {k : ℕ} {hk : 5 ≤ k} {a ω : ℝ} {z v : V3_D}


def phases := Set.Ico (0:ℝ) 1
lemma mp : MeasurableSet phases := measurableSet_Ico
lemma v1 : volume phases = 1 := by rw [phases,Real.volume_Ico]; norm_num

lemma extract {f : ℝ → ℝ≥0∞} (h : ∀ t, f t ≤ 1)
    (big : er (1/2) ≤ ∫⁻ t in phases, f t) :
    ∃ Θ, MeasurableSet Θ ∧ Θ ⊆ phases ∧ er (1/4) ≤ volume Θ ∧
      ∀ t ∈ Θ, er (1/4) ≤ f t := by
  obtain ⟨g,mg,le,eq⟩ := exists_measurable_le_lintegral_eq (volume.restrict phases) f
  let Θ := phases ∩ {t | er (1/4) ≤ g t}
  have m : MeasurableSet Θ := mp.inter (measurableSet_le measurable_const mg)
  refine ⟨Θ,m,Set.inter_subset_left,?_,fun t ht => ht.2.trans (le t)⟩
  have bound : (∫⁻ t in phases, g t) ≤ er (1/4) + volume Θ := by
    have a : (∫⁻ t in phases, g t) ≤ ∫⁻ t in phases, er (1/4) + Θ.indicator 1 t := by
      refine setLIntegral_mono' mp fun t ht => ?_
      by_cases hg : er (1/4) ≤ g t
      · rw [Set.indicator_of_mem (show t ∈ Θ from ⟨ht,hg⟩)]
        exact ((le t).trans (h t)).trans (le_add_self)
      · exact (lt_of_not_ge hg).le.trans le_self_add
    refine a.trans ?_
    rw [lintegral_add_left measurable_const,setLIntegral_const,v1,mul_one,
        lintegral_indicator_one m,Measure.restrict_apply m,Set.inter_eq_self_of_subset_left
          (show Θ ⊆ phases from Set.inter_subset_left)]
  refine ENNReal.le_of_add_le_add_left (ENNReal.ofReal_ne_top (r := 1/4)) ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),show (1:ℝ)/4 + 1/4 = 1/2 by norm_num]
  exact big.trans (eq.le.trans bound)

lemma ratio_mul {x y : ℝ≥0∞} (h : er (1/4) ≤ x / y) : y ≤ er (Real.exp 4) * x := by
  by_cases hy : y = 0
  · rw [hy]; exact zero_le _
  by_cases ht : y = ⊤
  · rw [ht,ENNReal.div_top] at h
    exact absurd h (not_le_of_gt (ENNReal.ofReal_pos.2 (by norm_num)))
  have e : 1 ≤ er (Real.exp 4) * er (1/4) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_one.symm.le.trans (ENNReal.ofReal_le_ofReal
      (by linarith [Real.add_one_le_exp (4:ℝ)])))
  have k := mul_le_mul_right' h y
  rw [ENNReal.div_mul_cancel hy ht] at k
  calc y = 1*y := (one_mul _).symm
    _ ≤ er (Real.exp 4) * er (1/4) * y := mul_le_mul_right' e _
    _ ≤ er (Real.exp 4) * x := by rw [mul_assoc]; exact mul_le_mul_left' k _

end FH.J10
#print axioms FH.J10.extract
#print axioms FH.J10.ratio_mul
