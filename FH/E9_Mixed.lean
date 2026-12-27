/-
FH.E9_Mixed. Symmetric mixed weak derivatives on interior cubes.
-/
import FH.E9_Trace
import FH.E9M.Analysis.Calculus.FDeriv.Symmetric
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

theorem second_formula (hf : Smooth f) (x : V) (i j : Fin 3) :
    second f x i j = fderiv ℝ (fderiv ℝ f) x (basis j) (basis i) := by
  have a := (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) x
  have b := fderiv_clm_apply a (differentiableAt_const (c := basis i))
  change fderiv ℝ (fun y => fderiv ℝ f y (basis i)) x (basis j) = _
  rw [b]
  simp

theorem second_symm (hf : Smooth f) (x : V) (i j : Fin 3) :
    second f x i j = second f x j i := by
  rw [second_formula hf,second_formula hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) _ _

theorem ae_of_mass (h : L2s U f) (b : mass₂ U f = 0) :
    ∀ᵐ y ∂volume.restrict U, f y = 0 := by
  have a := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) h.isq).mp b
  exact a.mono fun _ e => (pow_eq_zero_iff (two_ne_zero)).mp e

theorem fund_inner (h : L2s (Qs R x) f) (hs : s < R)
    (z : ∀ η, Test (Qs R x) η → (∫ y in Qs R x, f y * η y) = 0) :
    ∀ᵐ y ∂volume.restrict (Qs s x), f y = 0 := by
  have d := sub_pos.mpr hs
  have a := moll_two d (meas_Qs R x) h (box_sub hs.le x)
  apply ae_of_mass a.lim
  apply tendsto_nhds_unique a.mass
  refine tendsto_const_nhds.congr fun n => ?_
  have k := good d n
  have b (y : V) (hy : y ∈ Qs s x) : moll (R-s) (Qs R x) f n y = 0 := by
    have sub := (Metric.closedBall_subset_closedBall (min_le_left (R-s) ((1:ℝ)/(n+1)))).trans
      (thicker hs x y hy)
    have w := z _ (k.refl_test y sub)
    rw [←integral_indicator (meas_Qs R x)] at w
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t => ?_)) w
    by_cases ht : t ∈ Qs R x <;> simp [ht]
  rw [mass₂]
  exact (show (∫ _ in Qs s x, (0:ℝ)) = 0 by simp).symm.trans
    (setIntegral_congr_fun (meas_Qs s x) fun y hy => by simp [b y hy])

theorem hess_entry (h : W12 (Qs R x) u P) (p : Jac (Qs R x) P Y) (hs : s < R)
    (i j : Fin 3) : ∀ᵐ y ∂volume.restrict (Qs s x), Y y i j = Y y j i := by
  have e := ((p i).gr.comp j).sub ((p j).gr.comp i)
  suffices a : ∀ᵐ y ∂volume.restrict (Qs s x), Y y i j - Y y j i = 0 from
    a.mono fun _ b => sub_eq_zero.mp b
  apply fund_inner e hs
  intro η hη
  have b := h.weak _ (hη.der j) i
  have c := h.weak _ (hη.der i) j
  have d := (p i).weak η hη j
  have f := (p j).weak η hη i
  change (∫ y in Qs R x, u y * second η y j i) = _ at b
  change (∫ y in Qs R x, u y * second η y i j) = _ at c
  simp only [sub_mul]
  rw [integral_sub (((p i).gr.comp j).pair hη.fun₂) (((p j).gr.comp i).pair hη.fun₂)]
  simp only [second_symm hη.1 _ j i] at b
  linarith only [b,c,d,f]

#print axioms hess_entry
end FHE.Interior
