/-
An absolute bound for all torus histories, independent of the symmetry of the tilted potential.
-/
import FH.CY_PComparison
import FH.F4_Press
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.R4 FH.C13
variable {X : Finset Cell} {H : History} {w : Word} {x : Site} {g : ℝ}
  {l l' : List Timed} {a b : Timed} {u v : Unit1} {d J n : ℕ}
  {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
open FHG
variable {i k : Fin n} {p q : ℤ × ℤ × ℤ}
open FH.RiskC
variable {P : Params} {Φ Ψ Υ : FHG.MPot} {ε δ E r : ℝ} {z : Fin 3 → ℝ}

theorem per_crude (p : Weak ε Φ) (d J : ℕ) (w : Word) (l : List Timed) :
    |PhiT Φ d J w l []| ≤ ((tcells d J).card:ℝ)*ε := by
  obtain ⟨A,hA,r⟩ := C13.weighted p
  rw [PhiT_TT]
  unfold FH.R4.TT
  let f := fun X => kap d J (tcells d J) X * Φ X (liftH d J w l) []
  have u : ∀ X, |f X| ≤ load (tcells d J) A X := by
    intro X
    by_cases hk : kap d J (tcells d J) X = 0
    · simpa only [f,hk,zero_mul,abs_zero] using hA.load_nn (tcells d J) X
    rw [load,if_pos (show hits (tcells d J) X from (kap_mem hk).2)]
    exact per_term (r _ _ _)
  have h : ∀ X, ‖f X‖ ≤ load (tcells d J) A X := fun X => by rw [Real.norm_eq_abs];exact u X
  have v := hA.hit (tcells d J)
  have q : Summable f := Summable.of_norm_bounded v.1 h
  change |∑' X, f X| ≤ _
  rw [←Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm q.norm).trans ((q.norm.tsum_le_tsum h v.1).trans v.2)

theorem paid_equal (P : Params) (g : ℝ) (g0 : 0 ≤ g)
    (bias E W C : ℝ) (ev : Fin n → FreeEvent) (he : E-W ≤ C) :
    FHG.er ((∏ i, amplitude P g (ev i)) * Real.exp (bias+E)) ≤
      FHG.er (Real.exp C) * FHG.er ((∏ i, amplitude P g (ev i)) * Real.exp (bias+W)) := by
  have a : 0 ≤ ∏ i, amplitude P g (ev i) := by
    refine Finset.prod_nonneg fun i _ => ?_
    have := P.hτ
    cases ev i <;> simp only [amplitude] <;> positivity
  unfold FHG.er
  rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,mul_left_comm,←Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) a)

#print axioms per_crude
end FH.CY
