/-
  The optimal tilt earns a fixed fraction of the truncated quadratic energy of any current.
-/
import FH.SH_ZRound
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}
variable {ι : Type} {P : Params} {σ : ℝ}
variable {β : Site → ℝ → Fin 3 → ℝ} {l : List Timed} {a : Word}
variable {I : Finset ι} {N : ℕ} {A C V R₀ L W U q ε τ : ℝ} {f g : FreeList → ℝ≥0∞}

structure Strong (A ε : ℝ) : Prop where
  nn : 0 ≤ A
  pos : 0 < ε
  small : ε ≤ 1/2
  quad : 4*A*ε ≤ 1

theorem strong {A : ℝ} (hA : 0 ≤ A) : ∃ ε, Strong A ε := by
  refine ⟨1/(4*A+2),hA,by positivity,?_,?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
    linarith

def gain (V x : ℝ) := V * hfun (|x|/V)

theorem gain_nn (hV : 0 ≤ V) (x : ℝ) : 0 ≤ gain V x := by
  exact mul_nonneg hV (le_min (sq_nonneg _) (abs_nonneg _))

theorem gain_eq (hV : 0 < V) (x : ℝ) : gain V x = min (|x|/V) 1 * |x| := by
  rw [gain,hfun,abs_of_nonneg (by positivity : 0 ≤ |x|/V),mul_min_of_nonneg _ _ hV.le,
    min_mul_of_nonneg _ _ (abs_nonneg _)]
  congr 1 <;> field_simp

theorem gain_sq (hV : 0 < V) (x : ℝ) : min (|x|/V) 1 ^ 2 * V ≤ gain V x := by
  have h₁ := (min_le_left (|x|/V) (1:ℝ))
  have h₂ := le_min (by positivity : 0 ≤ |x|/V) zero_le_one
  rw [gain_eq hV, pow_two,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hV).mp h₁) h₂

theorem Strong.gain (h : Strong A ε) (hN : 0 < N) (hV : 0 < V) (hu : U ≤ V) (x : ℝ) :
    ∃ k ∈ angles N, ε/2 * gain V x - V/(N:ℝ)^2 ≤
      angle ε N k*x - A*angle ε N k^2*U := by
  obtain ⟨k,hk,hx,hz⟩ := angle_round h.pos.le hN x (min (|x|/V) 1)
    (le_min (by positivity) zero_le_one) (min_le_right _ _)
  refine ⟨k,hk,?_⟩
  have h₁ := mul_le_mul_of_nonneg_right (angle_quad h.pos.le h.small h.nn h.quad hz) hV.le
  have h₂ := mul_le_mul_of_nonneg_left hu (mul_nonneg h.nn (sq_nonneg (angle ε N k)))
  have h₃ := mul_le_mul_of_nonneg_left (gain_sq hV x) (half_pos h.pos).le
  rw [mul_assoc,← gain_eq hV] at hx
  rw [div_pow,one_pow] at h₁
  rw [div_eq_mul_one_div V]
  linarith only [hx,h₁,h₂,h₃]

#print axioms strong
#print axioms Strong.gain
end FH.QG.SH.MF
