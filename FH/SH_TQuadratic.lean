/-
  Conversion from rectangular truncated quadratic estimates to the absolute-value tests used by the transfer.
-/
import FH.SH_TFlux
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

def Unit (e : Sheet) : Prop := ∀ fl p, |e fl p| ≤ 1

theorem Unit.masked (h : Unit e) (t : Test) : Unit (mask t e) := by
  intro fl p
  unfold mask
  split
  · exact h _ _
  · simp

def Energy (μ : Mean) (S : Finset Pos) (f : Sheet) (V C : ℝ) :=
  ∀ x, Paid μ (fun fl => ∑ p ∈ S, gain V (f fl (p+x))) C

theorem gain_young (hV : 0 < V) (hd : 0 < δ) {u : ℝ} (hu : |u| ≤ 1) (z : ℝ) :
    |u| * |z| - δ*V*u^2 ≤ (1 + 1/δ) * gain V z := by
  by_cases hz : V ≤ |z|
  · rw [gain_eq hV,min_eq_right ((le_div_iff₀ hV).2 (by simpa using hz)),one_mul]
    have h₁ := mul_le_of_le_one_left (abs_nonneg z) hu
    exact (sub_le_self _ (by positivity)).trans (h₁.trans
      (le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (by positivity))))
  · have hz' := (div_le_one hV).2 (le_of_not_ge hz)
    rw [gain_eq hV,min_eq_left hz',add_mul,one_mul]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have h₁ := sq_nonneg (δ * V * |u| - |z|)
    have h₂ := mul_nonneg (by positivity : 0 ≤ δ*V) (mul_nonneg (abs_nonneg u) (abs_nonneg z))
    rw [sub_sq,mul_pow,sq_abs] at h₁
    field_simp
    nlinarith only [h₁,h₂]

theorem Energy.test (h : Energy μ S f V C) (hV : 0 < V) (hd : 0 < δ) (he : Unit e) :
    Uniform μ S e f (δ*V) ((1+1/δ)*C) := by
  intro x
  refine ((h x).mul (show 0 ≤ 1 + 1/δ by positivity)).shrink fun fl _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => gain_young hV hd (he _ _) _

def Small (μ : Mean) (S : Finset Pos) (f : Sheet) (r A B σ : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → (n:ℝ) ≤ 2*r →
    ∀ d a b : ℕ, d ≤ 2*n → a ≤ 2*n → b ≤ 2*n →
      Energy μ S (roll X d (plate a b f)) (8*(n:ℝ)^3) (n^3 * Patch.rate A B σ n)

def Linear (μ : Mean) (S : Finset Pos) (f : Sheet) (r δ A B σ : ℝ) : Prop :=
  ∀ e, Unit e → ∀ n : ℕ, 0 < n → (n:ℝ) ≤ 2*r →
    ∀ d a b : ℕ, d ≤ 2*n → a ≤ 2*n → b ≤ 2*n →
      Uniform μ S e (roll X d (plate a b f)) (δ*n^3) (n^3 * Patch.rate A B σ n)

theorem Small.linear (h : Small μ S f r A B σ) (hd : 0 < δ) :
    Linear μ S f r δ ((1+8/δ)*A) ((1+8/δ)*B) σ := by
  intro e he n hn hr d a b hl ha hb
  have t := (h n hn hr d a b hl ha hb).test (by positivity) (show 0 < δ/8 by positivity) he
  unfold Patch.rate at *
  exact t.bound (le_of_eq (by ring)) (le_of_eq (by ring))

#print axioms Energy.test
#print axioms Small.linear
end FH.QG.SH.MF.Tr
