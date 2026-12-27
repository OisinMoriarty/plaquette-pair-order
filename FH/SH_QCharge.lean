/-
  At scale n the per-box entropy and rounding corrections fit into the same n^(2+σ) term as the area price.
-/
import FH.SH_QAllBricks
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

variable {H : Observer} {o : Fin 3} {Q : Box} {c : ℝ}

def per (C σ x : ℝ) := (12 + C*262^2) * (x^2 * x^σ)
def factor (C ε : ℝ) := (32 + C*262^2)/(ε/2)

theorem factor_pos (hc : 0 ≤ C) (he : 0 < ε) : 0 < factor C ε := by
  unfold factor; positivity

theorem mono_n (hn : 0 < n) (hs : 0 ≤ σ) :
    (n:ℝ) ≤ (n:ℝ)^2 * (n:ℝ)^σ := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact (le_self_pow₀ h (by decide : (2:ℕ) ≠ 0)).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h hs))

theorem per_le (hs : 0 ≤ σ) (hc : 0 ≤ C) (hn : 0 < n)
    (ht : 0 ≤ t) (hw : t ≤ 256*n)
    (hb : 0 < b) (hd : d ≤ 2*n) (ha : a ≤ 2*n) (hu : b ≤ 2*n) (p : Pos) :
    8*(n:ℝ)^3/n^2 + C*(n:ℝ)^σ*wide (brick p d a b hb) t^2 + (2*n+1) ≤ per C σ n := by
  have e : 8*(n:ℝ)^3/n^2 = 8*n := by field_simp
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have w := mul_le_mul_of_nonneg_left (brick_wide p hb hd ha hu ht hw)
    (show 0 ≤ C*(n:ℝ)^σ by positivity)
  unfold per
  linarith only [e,w,h,mono_n hn hs]

theorem per_total (hs : 0 ≤ σ) (hc : 0 ≤ C) (he : 0 < ε) (hn : 0 < n)
    (ha : 1 ≤ A) (hb : (S.card:ℝ) ≤ B) :
    (8*(n:ℝ)^3*(Patch.rate A B σ n + 1)+S.card*(per C σ n+1))/(ε/2) ≤
      (n:ℝ)^3 * Patch.rate (factor C ε*A) (factor C ε*B) σ n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by positivity
  have ha' := zero_le_one.trans ha
  have hb' := (Nat.cast_nonneg _).trans hb
  let y := (n:ℝ)^2*(n:ℝ)^σ
  have hy : 1 ≤ y := h.trans (mono_n hn hs)
  have hk : per C σ n + 1 ≤ (13+C*262^2)*y := by unfold per;unfold y at *;linarith
  have h₁ := mul_le_mul hb hk (by unfold per;positivity) hb'
  have h₂ : (n:ℝ)^3 * Patch.rate A B σ n = n^3 * A + B*y := by
    rw [Patch.rate,Real.rpow_sub_one hn'.ne']
    unfold y;field_simp
  have h₃ : (n:ℝ)^3 * Patch.rate (factor C ε*A) (factor C ε*B) σ n =
      ((32+C*262^2)*(n^3*A + B*y))/(ε/2) := by
    rw [←h₂]
    unfold Patch.rate factor
    ring
  rw [h₃]
  refine div_le_div_of_nonneg_right ?_ (half_pos he).le
  have hy' := zero_le_one.trans hy
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left ha (pow_nonneg hn'.le 3),
    show 0 ≤ C*(n:ℝ)^3*A by positivity, show 0 ≤ B*y by positivity,show 0 ≤ (n:ℝ)^3*A by positivity]

#print axioms per_le
#print axioms per_total
end FH.QG.SH.MF.Tr
