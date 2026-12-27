/-
FH.E9_Pass. Choice of continuous representative and a dominated approximation.
-/
import FH.E9_Uniform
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

theorem _root_.FHE.W12.replace (h : W12 U u P) (g : Measurable f)
    (e : f =ᵐ[volume.restrict U] u) : W12 U f P := by
  refine ⟨L2s.of_sq g (h.fn.isq.congr ?_),h.gr,fun η p i => ?_⟩
  · exact e.mono fun y hy => by simp only [hy]
  · rw [← h.weak η p i]
    exact integral_congr_ae (e.mono fun y hy => by simp only [hy])

theorem uniform_rep (h : ∀ n, Smooth (φ n)) (hp : UniformCauchySeqOn φ atTop U)
    (mu : MeasurableSet U) (a : W12 U u P)
    (k : ∀ᵐ y ∂volume.restrict U, Tendsto (fun n => φ n y) atTop (𝓝 (u y))) :
    ∃ f, TendstoUniformlyOn φ f atTop U ∧ W12 U f P := by
  let g := fun y => limUnder atTop (fun n => φ n y)
  have t : TendstoUniformlyOn φ g atTop U :=
    hp.tendstoUniformlyOn_of_tendsto fun _ hy =>
      tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hp.cauchySeq hy))
  have c := t.continuousOn (Eventually.of_forall fun n => (h n).continuous.continuousOn)
  let f := U.piecewise g (fun _ => 0)
  have e : Set.EqOn g f U := fun y hy => (Set.piecewise_eq_of_mem _ _ _ hy).symm
  refine ⟨f,t.congr_right e,a.replace
    (c.measurable_piecewise continuousOn_const mu) ?_⟩
  filter_upwards [k,ae_restrict_mem mu] with y hy ey
  exact tendsto_nhds_unique ((t.congr_right e).tendsto_at ey) hy

structure Pass (U : Set V) (φ : ℕ → V → ℝ) (u : V → ℝ)
    (P : V → V) (Y : V → Tensor) : Prop where
  sm : ∀ n, Smooth (φ n)
  weak : W12 U u P
  close : TendstoUniformlyOn φ u atTop U
  strong : L4v U P
  jac : Jac U P Y
  ae : ∀ᵐ y ∂volume.restrict U, Tendsto (fun n => grad (φ n) y) atTop (𝓝 (P y)) ∧
    Tendsto (fun n => hess (φ n) y) atTop (𝓝 (Y y))
  dom : ∃ b : V → ℝ, IntegrableOn b U ∧ ∀ᵐ y ∂volume.restrict U, ∀ n,
    fourth (grad (φ n)) y + hh (hess (φ n) y) ≤ b y

theorem Pass.cont (h : Pass U φ u P Y) : ContinuousOn u U :=
  h.close.continuousOn (Eventually.of_forall fun n => (h.sm n).continuous.continuousOn)

theorem err_dom (a : err₂t f u P Y y ≤ C) :
    fourth (grad f) y + hh (hess f y) ≤
      8*(C+fourth P y)+2*hh (Y y) := by
  unfold fourth
  unfold err₂t at a
  linarith only [a,sq_nonneg (f y-u y),hh_nn (hess f y-Y y),sq_move (grad f y) (P y),
    hh_move (hess f y) (Y y)]

#print axioms uniform_rep
end FHE.Interior
