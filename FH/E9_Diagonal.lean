/-
FH.E9_Diagonal. An almost-everywhere subsequence for a countable collection of errors.
-/
import FH.E9_StrongDiff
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

theorem Vanish.sum {ι : Type} {G : ι → ℕ → V → ℝ}
    (h : ∀ i, Vanish U (G i)) (s : Finset ι) :
    Vanish U (fun n y => ∑ i ∈ s, G i n y) := by
  have a : ∀ᶠ n in atTop, ∀ i ∈ s, IntegrableOn (G i n) U :=
    (s.eventually_all).mpr fun i _ => (h i).integrable
  refine ⟨fun n y => Finset.sum_nonneg (fun i _ => (h i).nonneg n y),?_,?_⟩
  · filter_upwards [a] with n hn using integrable_finset_sum s hn
  · have z := tendsto_finset_sum s fun i _ => (h i).tend
    rw [Finset.sum_const_zero] at z
    apply z.congr'
    filter_upwards [a] with n hn using (integral_finset_sum s hn).symm

theorem ae_zero_subseq (h : Vanish U φ) (i : ∀ n, IntegrableOn (φ n) U) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ y ∂volume.restrict U, Tendsto (fun n => φ (ns n) y) atTop (𝓝 0) := by
  have t := ENNReal.tendsto_ofReal h.tend
  rw [ENNReal.ofReal_zero] at t
  have c : TendstoInMeasure (volume.restrict U) φ atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      (fun n => (i n).aestronglyMeasurable) aestronglyMeasurable_const
    apply t.congr
    intro n
    rw [ofReal_integral_eq_lintegral_ofReal (i n) (Eventually.of_forall (h.nonneg n)),
      eLpNorm_one_eq_lintegral_enorm]
    exact lintegral_congr fun y => by
      rw [Pi.sub_apply,sub_zero,Real.enorm_of_nonneg (h.nonneg _ _)]
  exact c.exists_seq_tendsto_ae

theorem diagonal {G : ℕ → ℕ → V → ℝ} (h : ∀ k, Vanish U (G k)) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      ∀ᵐ y ∂volume.restrict U, ∀ k, Tendsto (fun n => G k (m n) y) atTop (𝓝 0) := by
  let e := fun k n y => ∑ j ∈ Finset.range (k+1), G j n y
  have b : ∀ k, Vanish U (e k) := fun k => Vanish.sum h _
  have w : ∀ k, ∃ n, k ≤ n ∧ IntegrableOn (e k n) U ∧ (∫ y in U, e k n y) < tick k :=
    fun k => ((eventually_ge_atTop k).and
      ((b k).integrable.and ((b k).tend.eventually (gt_mem_nhds (tick_pos k))))).exists
  choose r hr i s using w
  have a : Vanish U (fun k => e k (r k)) := by
    refine ⟨fun k => (b k).nonneg (r k),Eventually.of_forall i,?_⟩
    exact squeeze_zero (fun k => integral_nonneg ((b k).nonneg (r k))) (fun k => (s k).le) tick_tend
  obtain ⟨ns,p,t⟩ := ae_zero_subseq a i
  refine ⟨fun n => r (ns n),tendsto_atTop_mono' _ (Eventually.of_forall fun n => hr (ns n))
    p.tendsto_atTop,?_⟩
  filter_upwards [t] with y hy k
  refine squeeze_zero' (Eventually.of_forall fun n => (h k).nonneg _ _) ?_ hy
  filter_upwards [p.tendsto_atTop.eventually_ge_atTop k] with n hn
  exact Finset.single_le_sum (f:=fun j => G j (r (ns n)) y)
    (fun j _ => (h j).nonneg _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

#print axioms diagonal
end FHE.Interior
