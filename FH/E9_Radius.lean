/-
FH.E9_Radius. The first low eightfold enlargement above a prescribed radius.
-/
import FH.E9_Cover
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
variable {N : ℕ} {D₀ : ℝ} {o : Fin N → V} {B₀ : Fin N → ℝ}
variable {r₁ r₂ : Fin N → ℝ} {I I' : Finset (Fin N)} {a₁ a₂ : ℝ}

def high (P : V → V) (R : ℝ) (y : V) (k r : ℝ) :=
  r ≤ R/4 ∧ k^2 * r^3 < en₄ (Qs r y) P

def span8 (s : ℝ) (n : ℕ) := 8^n*(3*s)
theorem span8_next (s : ℝ) (n : ℕ) : span8 s (n+1) = 8 * span8 s n := by
  rw [span8,span8,pow_succ]; ring

theorem span8_low (P : V → V) (R : ℝ) (y : V) (k : ℝ) (hs : 0 < s) :
    ∃ n, ¬ high P R y k (span8 s (n+1)) := by
  obtain ⟨n,a⟩ := pow_unbounded_of_one_lt (R/4/(3*s)) (by norm_num : (1:ℝ) < 8)
  have z := (div_lt_iff₀ (by positivity : 0 < 3*s)).mp
    (a.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) (Nat.le_succ _)))
  exact ⟨n,fun h => z.not_ge h.1⟩

def chosen (P : V → V) (R : ℝ) (y : V) (k : ℝ) (hs : 0 < s) :=
  span8 s (Nat.find (span8_low P R y k hs))

theorem chosen_start (P : V → V) (R : ℝ) (y : V) (k : ℝ) (hs : 0 < s) :
    3*s ≤ chosen P R y k hs := by
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8) (n:=Nat.find (span8_low P R y k hs)))
    (by positivity : 0 ≤ 3*s)

theorem chosen_dec (P : V → V) (R : ℝ) (y : V) (hs : 0 < s) (k : 0 ≤ a₁) (a : a₁ ≤ a₂) :
    chosen P R y a₂ hs ≤ chosen P R y a₁ hs := by
  apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ 3*s)
  apply pow_le_pow_right₀ (by norm_num)
  apply Nat.find_mono
  intro n h₁ h₂
  apply h₁
  exact ⟨h₂.1,lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ k a 2)
    (by unfold span8;positivity)) h₂.2⟩

theorem chosen_high (hs : 0 < s) (h : high P R y K (3*s)) :
    high P R y K (chosen P R y K hs) := by
  let n := Nat.find (span8_low P R y K hs)
  change high _ _ _ _ (span8 s n)
  cases a : n with
  | zero => simpa only [span8,pow_zero,one_mul] using h
  | succ m =>
    have b : m < n := by omega
    exact not_not.mp (Nat.find_min (span8_low P R y K hs) b)

theorem chosen_low (P : V → V) (R : ℝ) (y : V) (k : ℝ) (hs : 0 < s) :
    ¬ high P R y k (8*chosen P R y k hs) := by
  unfold chosen
  rw [← span8_next]
  exact Nat.find_spec (span8_low P R y k hs)

#print axioms chosen_dec
#print axioms chosen_high
end FHE.Interior
