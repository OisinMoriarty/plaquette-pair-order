/-
  A finite set of tilt strengths. Rounding up preserves the linear gain and costs a quadratic error.
-/
import FH.SH_ZObserve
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

def angles (N : ℕ) := Finset.Icc (-(N : ℤ)) (N : ℤ)

def angle (ε : ℝ) (N : ℕ) (k : ℤ) := ε * ((k:ℝ)/N)

theorem angles_card (N : ℕ) : (angles N).card = 2*N+1 := by
  rw [angles,Int.card_Icc]
  omega

theorem angle_le (he : 0 ≤ ε) (hN : 0 < N) {k : ℤ} (hk : k ∈ angles N) :
    |angle ε N k| ≤ ε := by
  have ht : 0 < (N:ℝ) := by exact_mod_cast hN
  have h := show |k| ≤ (N:ℤ) by rw [abs_le]; exact Finset.mem_Icc.1 hk
  rw [angle,abs_mul,abs_div,abs_of_nonneg he,abs_of_pos ht]
  exact mul_le_of_le_one_right he ((div_le_one ht).mpr (by exact_mod_cast h))

theorem angle_round (he : 0 ≤ ε) (hN : 0 < N) (x y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    ∃ k ∈ angles N, ε*y*|x| ≤ angle ε N k * x ∧
      |angle ε N k| ≤ ε * (y + 1/N) := by
  let n := ⌈y*N⌉
  have ht : 0 < (N:ℝ) := by exact_mod_cast hN
  have h₀ : 0 ≤ n := Int.ceil_nonneg (by positivity)
  have h₁ : n ≤ (N:ℤ) := Int.ceil_le.mpr (by push_cast; exact mul_le_of_le_one_left ht.le hy')
  have u : y ≤ (n:ℝ)/N := (le_div_iff₀ ht).mpr (Int.le_ceil _)
  have v : (n:ℝ)/N ≤ y + 1/N := by
    rw [div_le_iff₀ ht, add_mul,div_mul_cancel₀ _ ht.ne']
    exact (Int.ceil_lt_add_one _).le
  have q : 0 ≤ ε * ((n:ℝ)/N) := by positivity
  have u' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u he) (abs_nonneg x)
  have v' := mul_le_mul_of_nonneg_left v he
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h] at u'
    refine ⟨n,Finset.mem_Icc.mpr ⟨by omega,h₁⟩,?_,?_⟩
    · rwa [abs_of_nonneg h]
    · rw [angle,abs_of_nonneg q];exact v'
  · rw [abs_of_neg (lt_of_not_ge h)] at u' ⊢
    refine ⟨-n,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_,?_⟩
    · simpa [angle,neg_div] using u'
    · simpa [angle,neg_div,abs_of_nonneg q] using v'

theorem angle_quad {y z : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (hA : 0 ≤ A) (hA' : 4*A*ε ≤ 1) (hz : |z| ≤ ε * (y + 1/N)) :
    A*z^2 ≤ ε/2*y^2 + (1/(N:ℝ))^2 := by
  have h₀ := pow_le_pow_left₀ (abs_nonneg z) hz 2
  rw [sq_abs, mul_pow] at h₀
  have h₁ : (y + 1/N)^2 ≤ 2*(y^2 + (1/(N:ℝ))^2) :=
    by nlinarith [sq_nonneg (y - 1/N)]
  have h₂ : 2*A*ε^2 ≤ ε/2 := by nlinarith [mul_le_mul_of_nonneg_right hA' he]
  calc
    _ ≤ A*(ε^2 * (2*(y^2 + (1/(N:ℝ))^2))) := mul_le_mul_of_nonneg_left
      (h₀.trans (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))) hA
    _ = 2*A*ε^2*y^2 + 2*A*ε^2 * (1/(N:ℝ))^2 := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))
      (mul_le_of_le_one_left (sq_nonneg _) (by linarith))

#print axioms angle_round
#print axioms angle_quad
end FH.QG.SH.MF
