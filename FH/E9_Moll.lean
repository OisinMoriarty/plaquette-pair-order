/-
FH.E9_Moll. Simultaneous smooth approximation of functions and their weak gradients on inner cubes.
-/
import FH.E9_Two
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

theorem ind₂ (m : MeasurableSet U) (h : L2s U f) : N2 Set.univ (U.indicator f) < ⊤ := by
  refine lt_of_eq_of_lt ?_ h.2
  unfold N2
  rw [Measure.restrict_univ, ← lintegral_indicator m]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ U <;> simp [hx, er]

theorem ind_loc (m : MeasurableSet U) (h : L2s U f) :
    LocallyIntegrable (U.indicator f) := locI (h.1.indicator m) (ind₂ m h)

theorem mass₂_of (h : L2s U f) (ha : 0 ≤ c) (hb : N2 U f ≤ er c) : mass₂ U f ≤ c := by
  have := ofReal_integral_eq_lintegral_ofReal h.isq (Eventually.of_forall fun _ => sq_nonneg _)
  unfold N2 er at hb
  rw [← this] at hb
  exact (ENNReal.ofReal_le_ofReal_iff ha).1 hb

def rad (δ : ℝ) (n : ℕ) := min δ ((1:ℝ)/(n+1))
theorem rad_pos (hδ : 0 < δ) (n : ℕ) : 0 < rad δ n := lt_min hδ (by positivity)

def kernel (δ : ℝ) (n : ℕ) : V → ℝ :=
  if p : 0 < δ then (Kr.ex (rad_pos p n)).choose else 0
theorem good (hd : 0 < δ) (n : ℕ) : Kr (kernel δ n) (rad δ n) := by
  rw [kernel,dif_pos hd]
  exact (Kr.ex (rad_pos hd n)).choose_spec

def moll (δ : ℝ) (U : Set V) (f : V → ℝ) (n : ℕ) := mo (kernel δ n) (U.indicator f)

theorem moll_sm (hd : 0 < δ) (mu : MeasurableSet U) (h : L2s U f) (n : ℕ) :
    Smooth (moll δ U f n) := mo_smooth (good hd n) (ind_loc mu h)

theorem moll_grad (hd : 0 < δ) (mu : MeasurableSet U) (hu : W12 U u P)
    (hx : Metric.closedBall x δ ⊆ U) (n : ℕ) (i : Fin 3) :
    grad (moll δ U u n) x i = moll δ U (fun y => P y i) n x :=
  mo_weak (good hd n) mu (ind_loc mu hu.fn) hu.weak
    ((Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hx) i

theorem Two.congr (h : Two U φ f) (m : MeasurableSet U) (s : ∀ n, L2s U (ψ n))
    (e : ∀ n x, x ∈ U → ψ n x = φ n x) : Two U ψ f := by
  refine ⟨s,h.lim,h.tv.congr fun n => ?_⟩
  exact setIntegral_congr_fun m fun x hx => by dsimp only; rw [e n x hx]

theorem moll_two (hd : 0 < δ) (mu : MeasurableSet U) (h : L2s U f)
    (sub : Qs R x ⊆ U) : Two (Qs R x) (moll δ U f) f := by
  have s := fun n => cont_box (moll_sm hd mu h n).continuous R x
  have a := h.mono sub
  refine ⟨s,a,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨r,hr,k⟩ := mo_conv (h.1.indicator mu) (ind₂ mu h) (meas_Qs R x)
    (box_fin R x).ne (ENNReal.ofReal_pos.mpr (half_pos he)).ne'
  have t : Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [t.eventually (gt_mem_nhds hr)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (nn₂ _ _)]
  refine lt_of_le_of_lt (mass₂_of ((s n).sub a) (half_pos he).le ?_) (half_lt_self he)
  refine le_trans (le_of_eq ?_) (k _ ((min_le_right δ _).trans hn.le) _ (good hd n))
  exact lintegral_congr_ae ((ae_restrict_mem (meas_Qs R x)).mono fun y hy => by
    dsimp only; rw [Set.indicator_of_mem (sub hy)]; rfl)

theorem moll_dtwo (hd : 0 < δ) (mu : MeasurableSet U) (hu : W12 U u P)
    (sub : Qs R x ⊆ U) (inside : ∀ y ∈ Qs R x, Metric.closedBall y δ ⊆ U) (i : Fin 3) :
    Two (Qs R x) (fun n y => grad (moll δ U u n) y i) (fun y => P y i) :=
  (moll_two hd mu (hu.gr.comp i) sub).congr (meas_Qs R x)
    (fun n => cont_box ((continuous_apply i).comp
      (grad_cont' (moll_sm hd mu hu.fn n))) _ _)
    (fun n y hy => moll_grad hd mu hu (inside y hy) n i)

#print axioms moll_dtwo
end FHE.Interior
