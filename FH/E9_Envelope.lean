/-
FH.E9_Envelope. A single integrable error bound for a subsequence.
-/
import FH.E9_Morrey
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

theorem Vanish.envelope (h : Vanish U φ) :
    ∃ (m : ℕ → ℕ) (b : V → ℝ), Tendsto m atTop atTop ∧ IntegrableOn b U ∧
      (∀ᵐ x ∂volume.restrict U, ∀ n, φ (m n) x ≤ b x) ∧
      ∀ᵐ x ∂volume.restrict U, Tendsto (fun n => φ (m n) x) atTop (𝓝 0) := by
  have w : ∀ k : ℕ, ∃ n, k ≤ n ∧ IntegrableOn (φ n) U ∧ (∫ y in U, φ n y) < (1/2)^k :=
    fun k => ((eventually_ge_atTop k).and
      (h.integrable.and (h.tend.eventually (gt_mem_nhds (by positivity : (0:ℝ) < (1/2)^k))))).exists
  choose r hr i e using w
  let g := fun k y => ENNReal.ofReal (φ (r k) y)
  have j (k : ℕ) : AEMeasurable (g k) (volume.restrict U) :=
    (i k).aemeasurable.ennreal_ofReal
  let b := fun y => ∑' k, g k y
  have a : AEMeasurable b (volume.restrict U) := AEMeasurable.ennreal_tsum j
  have t : (∫⁻ y in U, b y) ≠ ⊤ := by
    apply ne_of_lt
    unfold b
    rw [lintegral_tsum j]
    refine lt_of_le_of_lt (b:=(2:ℝ≥0∞)) ?_ (by finiteness)
    rw [← ENNReal.tsum_geometric_two]
    refine ENNReal.tsum_le_tsum fun k => ?_
    have c := ENNReal.ofReal_le_ofReal (e k).le
    rw [ofReal_integral_eq_lintegral_ofReal (i k) (Eventually.of_forall (h.nonneg _)),
      ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_one,ENNReal.ofReal_ofNat,one_div] at c
    exact c
  have l := tendsto_atTop_mono' _ (Eventually.of_forall hr) tendsto_id
  have v : Vanish U (fun k => φ (r k)) :=
    ⟨fun k => h.nonneg _,Eventually.of_forall i,h.tend.comp l⟩
  obtain ⟨ns,p,d⟩ := ae_zero_subseq v i
  refine ⟨fun n => r (ns n),fun y => (b y).toReal,l.comp p.tendsto_atTop,
    integrable_toReal_of_lintegral_ne_top a t,?_,d⟩
  filter_upwards [ae_lt_top' a t] with y hy n
  have e := ENNReal.toReal_mono hy.ne (ENNReal.le_tsum (f:=fun k => g k y) (ns n))
  simpa only [g,ENNReal.toReal_ofReal (h.nonneg _ _)] using e

#print axioms Vanish.envelope
end FHE.Interior
