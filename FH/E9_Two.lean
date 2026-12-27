/-
FH.E9_Two. A square-integrable convergence calculus on arbitrary measurable sets.
-/
import FH.E9_Region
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

def mass₂ (U : Set V) (f : V → ℝ) := ∫ x in U, f x ^ 2
theorem nn₂ (U : Set V) (f : V → ℝ) : 0 ≤ mass₂ U f :=
  integral_nonneg fun _ => sq_nonneg _

structure Two (U : Set V) (φ : ℕ → V → ℝ) (f : V → ℝ) : Prop where
  seq : ∀ n, L2s U (φ n)
  lim : L2s U f
  tv : Tendsto (fun n => mass₂ U fun x => φ n x - f x) atTop (𝓝 0)

theorem mass₂_le (hf : L2s U f) (h : W ⊆ U) : mass₂ W f ≤ mass₂ U f :=
  setIntegral_mono_set hf.isq (Eventually.of_forall fun _ => sq_nonneg _) h.eventuallyLE

theorem mass₂_smul (U : Set V) (k : ℝ) (f : V → ℝ) :
    mass₂ U (fun x => k*f x) = k^2*mass₂ U f := by
  simp only [mass₂,mul_pow, integral_const_mul]

theorem mass₂_add (hf : L2s U f) (hg : L2s U g) :
    mass₂ U (fun x => f x + g x) ≤ 2*(mass₂ U f + mass₂ U g) := by
  unfold mass₂
  rw [← integral_add hf.isq hg.isq, ← integral_const_mul]
  exact integral_mono (hf.add hg).isq ((hf.isq.add hg.isq).const_mul _)
    fun x => by nlinarith [sq_nonneg (f x - g x)]

namespace Two

theorem const (h : L2s U f) : Two U (fun _ => f) f :=
  ⟨fun _ => h,h,by simp [mass₂]⟩

theorem mono (h : Two U φ f) (e : W ⊆ U) : Two W φ f :=
  ⟨fun n => (h.seq n).mono e, h.lim.mono e,
    squeeze_zero (fun _ => nn₂ _ _)
      (fun n => mass₂_le ((h.seq n).sub h.lim) e) h.tv⟩

theorem add (h : Two U φ f) (k : Two U ψ g) :
    Two U (fun n x => φ n x + ψ n x) (fun x => f x + g x) := by
  refine ⟨fun n => (h.seq n).add (k.seq n),h.lim.add k.lim,?_⟩
  have b := (h.tv.add k.tv).const_mul 2
  rw [add_zero,mul_zero] at b
  refine squeeze_zero (fun _ => nn₂ _ _) (fun n => ?_) b
  simp only [add_sub_add_comm]
  exact mass₂_add ((h.seq n).sub h.lim) ((k.seq n).sub k.lim)

theorem scale (h : Two U φ f) (c : ℝ) :
    Two U (fun n x => c * φ n x) (fun x => c * f x) := by
  refine ⟨fun n => (h.seq n).smul _, h.lim.smul _, ?_⟩
  simp only [←mul_sub, mass₂_smul]
  simpa only [mul_zero] using h.tv.const_mul (c^2)

theorem sub (h : Two U φ f) (k : Two U ψ g) :
    Two U (fun n x => φ n x - ψ n x) (fun x => f x - g x) := by
  simpa only [neg_one_mul,←sub_eq_add_neg] using h.add (k.scale (-1))

theorem inner (h : Two U φ f) (k : L2s U g) :
    Tendsto (fun n => ∫ x in U, φ n x * g x) atTop (𝓝 (∫ x in U, f x * g x)) := by
  have d := h.tv.sqrt.mul_const (Real.sqrt (mass₂ U g))
  rw [Real.sqrt_zero,zero_mul] at d
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) d
  rw [Real.norm_eq_abs,← integral_sub ((h.seq n).pair k) (h.lim.pair k)]
  simp only [←sub_mul]
  exact css_u ((h.seq n).sub h.lim) k

theorem mass (h : Two U φ f) :
    Tendsto (fun n => mass₂ U (φ n)) atTop (𝓝 (mass₂ U f)) := by
  have b := (h.tv.add ((h.inner h.lim).const_mul 2)).sub_const (mass₂ U f)
  have e : (∫ x in U, f x * f x) = mass₂ U f := by simp only [mass₂,pow_two]
  rw [e,show (0:ℝ) + 2 * mass₂ U f - mass₂ U f = mass₂ U f by ring] at b
  apply b.congr
  intro n
  unfold mass₂
  have k := ((h.seq n).sub h.lim).isq
  have l := ((h.seq n).pair h.lim).const_mul 2
  have ab : IntegrableOn (fun x => (φ n x - f x)^2 + 2 * (φ n x * f x)) U := k.add l
  rw [←integral_const_mul,←integral_add k l,←integral_sub ab h.lim.isq]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by ring

theorem pair (h : Two U φ f) (k : Two U ψ g) :
    Tendsto (fun n => ∫ x in U, φ n x * ψ n x) atTop (𝓝 (∫ x in U, f x * g x)) := by
  have d := h.tv.sqrt.mul k.mass.sqrt
  rw [Real.sqrt_zero,zero_mul] at d
  have b : Tendsto (fun n => ∫ x in U, (φ n x - f x) * ψ n x) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => css_u ((h.seq n).sub h.lim) (k.seq n)) d
  have l := b.add (k.inner h.lim)
  rw [zero_add] at l
  simp only [mul_comm _ (f _)] at l
  exact l.congr (fun n => by
    simp only [sub_mul]
    rw [integral_sub ((h.seq n).pair (k.seq n)) (h.lim.pair (k.seq n)),sub_add_cancel])

end Two
#print axioms Two.pair
end FHE.Interior
