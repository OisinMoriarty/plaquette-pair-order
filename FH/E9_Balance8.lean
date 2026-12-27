/-
FH.E9_Balance8. Identity (E8) in the interior with arbitrary additive shift.
-/
import FH.E9_Limit8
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

theorem smooth8_shift (hs : s < R) (a : Test (Qs s x) f) (b : Smooth u)
    (h : Law C F A t L) (p : Jac (Qs R x) J Y) (d : DivFree (Qs R x) J) (c : ℝ) :
    Balance (Qs s x) (fun y => smooth8 F A f y (mu (Y y)) (u y-c)
      (grad u y) (J y) (hess u y)) := by
  have e : grad (fun y => u y-c) = grad u := by
    funext y
    rw [grad_minus b (contDiff_const (c:=c))]
    simp [show grad (fun _ => c) y = 0 by funext i;simp [grad]]
  have g : hess (fun y => u y-c) = hess u := by
    funext y i j
    rw [hess,second,e]; rfl
  have w : Smooth (fun y => u y-c) := b.sub contDiff_const
  have r := smooth8_balance hs a w h p d
  rw [g,e] at r
  exact r

theorem balance8 (hs : s < R) (a : Test (Qs s x) f) (k : Profile δ K f)
    (h : Law C F A t L) (u₀ : Pass (Qs R x) φ u P Y)
    (p : Jac (Qs R x) (fun y => A (P y)) Z') (d : DivFree (Qs R x) (fun y => A (P y)))
    (b : ∀ y ∈ Qs s x, |u y-c| ≤ M) :
    Balance (Qs s x) (fun y => E8 F f y (mu (Z' y)) (u y-c) (P y) (A (P y))) := by
  obtain ⟨g,i,e⟩ := u₀.dom
  have sub := box_sub hs.le x
  have w := price8_int i (h.apply₄ u₀.strong) p K δ (M+1) C
  refine Balance.limit (fun n => smooth8_shift hs a (u₀.sm n) h p d c) (w.mono_set sub) ?_ ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp u₀.close 1 one_pos] with n hn
    filter_upwards [ae_restrict_mem (meas_Qs s x),ae_restrict_of_ae_restrict_of_subset sub e]
      with y hy ey
    have r := hn y (sub hy)
    rw [dist_comm,Real.dist_eq] at r
    have v : |φ n y - c| ≤ M+1 := by
      linarith only [r,b y hy,abs_sub_le (φ n y) (u y) c]
    rw [Real.norm_eq_abs]
    exact bound8 h k y _ _ _ _ _ _ v (ey n)
  · filter_upwards [ae_restrict_mem (meas_Qs s x),ae_restrict_of_ae_restrict_of_subset sub u₀.ae]
      with y hy ey
    have r := ((u₀.close.tendsto_at (sub hy)).sub_const c).prodMk_nhds
      (ey.1.prodMk_nhds ey.2)
    have l := ((smooth8_cont h f y (mu (Z' y)) (A (P y))).tendsto _).comp r
    have z : smooth8 F A f y (mu (Z' y)) (u y-c) (P y) (A (P y)) (Y y) =
        E8 F f y (mu (Z' y)) (u y-c) (P y) (A (P y)) := by simp [smooth8,dot]
    rw [←z]
    exact l

#print axioms balance8
end FHE.Interior
