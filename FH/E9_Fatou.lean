/-
FH.E9_Fatou. Fourth moment bounds pass from the smooth sequence to the weak function by Fatou's lemma.
-/
import FH.E9_Sobolev
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}
variable {φ ψ : ℕ → V → ℝ} {S T : ℕ → V → V} {g w₀ : V → ℝ}
variable {D B : Tensor} {Y Z' : V → Tensor} {m : ℕ → ℕ} {d : ℕ → V}

structure Four (U : Set V) (f : V → ℝ) : Prop where
  meas : Measurable f
  int : IntegrableOn (fun y => f y ^ 4) U

theorem Four.mono (h : Four U f) (e : W ⊆ U) : Four W f :=
  ⟨h.meas,h.int.mono_set e⟩

theorem Four.mono_mass (h : Four U f) (e : W ⊆ U) : mass₄ W f ≤ mass₄ U f :=
  setIntegral_mono_set h.int (Eventually.of_forall fun _ => fourth_nn _) e.eventuallyLE

theorem Four.square (h : Four U f) : L2s U (fun y => f y ^ 2) :=
  L2s.of_sq (h.meas.pow_const _) (by simpa only [← pow_mul] using h.int)

theorem nn₄ (U : Set V) (f : V → ℝ) : 0 ≤ mass₄ U f :=
  integral_nonneg fun _ => fourth_nn _

theorem cont_four (h : Continuous f) (s : ℝ) (x : V) : Four (Qs s x) f :=
  ⟨h.measurable,int_cont_box (h.pow 4) _ _⟩

theorem Two.extract (h : Two U φ f) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ᵐ y ∂volume.restrict U,
      Tendsto (fun n => φ (m n) y) atTop (𝓝 (f y)) := by
  have a : Vanish U (fun n y => (φ n y - f y)^2) :=
    ⟨fun _ _ => sq_nonneg _,Eventually.of_forall fun n => ((h.seq n).sub h.lim).isq,h.tv⟩
  obtain ⟨m,d,z⟩ := ae_zero_subseq a (fun n => ((h.seq n).sub h.lim).isq)
  refine ⟨m,d,?_⟩
  filter_upwards [z] with y hy
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using hy.sqrt

theorem Two.retain {b : ℕ → ℝ} (h : Two U φ f) (g : ∀ n, Four U (φ n))
    (k : ∀ n, mass₄ U (φ n) ≤ b n) (t : Tendsto b atTop (𝓝 C)) (hc : 0 ≤ C) :
    Four U f ∧ mass₄ U f ≤ C := by
  obtain ⟨m,d,z⟩ := h.extract
  have a := lintegral_liminf_le (μ:=volume.restrict U)
    (f:=fun n y => er (φ (m n) y ^ 4))
    (fun n => ENNReal.measurable_ofReal.comp ((g _).meas.pow_const _))
  have e : (∫⁻ y in U, er (f y ^4)) ≤ er C := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (a.trans ?_)
    · filter_upwards [z] with y hy
      exact (ENNReal.tendsto_ofReal (hy.pow 4)).liminf_eq.symm
    · refine liminf_le_of_le (h:=fun r hr => ?_)
      refine ge_of_tendsto (ENNReal.tendsto_ofReal (t.comp d.tendsto_atTop)) ?_
      filter_upwards [hr] with n hn
      refine hn.trans ?_
      rw [←eL_four,fourth_er (g _).int]
      exact ENNReal.ofReal_le_ofReal (k _)
  have b : IntegrableOn (fun y => f y^4) U := by
    refine ⟨(h.lim.1.pow_const _).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => fourth_nn _)]
    exact e.trans_lt ENNReal.ofReal_lt_top
  rw [←eL_four,fourth_er b] at e
  exact ⟨⟨h.lim.1,b⟩,(ENNReal.ofReal_le_ofReal_iff hc).mp e⟩

#print axioms Two.retain
end FHE.Interior
