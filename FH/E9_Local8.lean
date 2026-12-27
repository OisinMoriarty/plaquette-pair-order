/-
FH.E9_Local8. Integrated fourth moment bound on two concentric cubes.
-/
import FH.E9_Point8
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

theorem Pass.mono (a : Pass U φ u P Y) (m : MeasurableSet U) (e : W ⊆ U) :
    Pass W φ u P Y := by
  refine ⟨a.sm,a.weak.mono m e,a.close.mono e,a.strong.mono e,a.jac.mono m e,
    ae_restrict_of_ae_restrict_of_subset e a.ae,?_⟩
  obtain ⟨b,i,k⟩ := a.dom
  exact ⟨b,i.mono_set e,ae_restrict_of_ae_restrict_of_subset e k⟩

theorem Balance.ineq (h : Balance U f)
    (a : IntegrableOn u U) (b : IntegrableOn g U)
    (e : ∀ᵐ y ∂volume.restrict U, u y + f y ≤ g y) :
    (∫ y in U, u y) ≤ ∫ y in U, g y := by
  have z := integral_mono_ae (a.add h.int) b e
  rwa [integral_add' a h.int,h.zero,add_zero] at z

theorem local₈ (hr : ρ < s) (hs : s < R)
    (hk : 0 < K) (a : Profile (s-ρ) K (cutoff ρ s x))
    (h : Law C F A t L) (u₀ : Pass (Qs R x) φ u P Y)
    (p : Jac (Qs R x) (fun y => A (P y)) Z') (d : DivFree (Qs R x) (fun y => A (P y)))
    (b : ∀ y ∈ Qs s x, |u y-c| ≤ M) :
    (32*C)⁻¹ * en₄ (Qs ρ x) P ≤
      M^2*(∫ y in Qs s x, mu (Z' y)) + cost₈ C K * M^2 / (s-ρ)^2 * en (Qs s x) P := by
  let U := Qs s x
  let W := Qs ρ x
  have sub : W ⊆ U := box_sub hr.le x
  have e := box_sub hs.le x
  have r := p.mono (meas_Qs R x) e
  have i := (u₀.strong.mono e).int.indicator (meas_Qs ρ x)
  have j := (u₀.weak.gr.mono e).isq
  have eq : (∫ y in U, W.indicator (fourth P) y) = ∫ y in W, fourth P y := by
    rw [integral_indicator (meas_Qs ρ x),Measure.restrict_restrict (meas_Qs ρ x),
      Set.inter_eq_left.mpr sub]
  have bal := balance8 hs ((cutoff_test hr x).prod a.sm) (Profile.prod
    (sub_pos.mpr hr) hk a a) h u₀ p d b
  have hc := h.data.Cpos
  rw [en₄,←eq,en,←integral_const_mul,←integral_const_mul,←integral_const_mul,
    ←integral_add (r.int_mu.const_mul _) (j.const_mul _)]
  refine bal.ineq (i.const_mul _) ((r.int_mu.const_mul _).add (j.const_mul _)) ?_
  filter_upwards [ae_restrict_mem (meas_Qs s x),ae_mu u₀.weak h u₀.jac p hs] with y hy hn
  have z := h.point₈ a (sub_pos.mpr hr) hk y (P y) hn (b y hy)
  refine le_trans (add_le_add ?_ le_rfl) z
  by_cases v : y ∈ W
  · rw [Set.indicator_of_mem v,cutoff_one hr v,one_pow,mul_one,fourth]
  · rw [Set.indicator_of_notMem v,mul_zero]
    positivity

#print axioms local₈
end FHE.Interior
