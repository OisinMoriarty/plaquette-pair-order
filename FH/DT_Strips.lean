/-
Subdivision of an arbitrary long rectangular strip into pieces of dyadic scale n. The two short directions are kept disjoint from the long direction.
-/
import FH.DT_Bands
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Mesh
open Classical
variable {M : Type} [AddCommGroup M] [Fintype M]
variable {f g : M → ℝ} {a b c : M} {n p q j N : ℕ} {r k l u v t : ℝ}


def Pack (a b c : M) (f : M → ℝ) (n : ℕ) (u : ℝ) : Prop :=
  ∀ i j k : ℕ, i ≤ 4*n → j ≤ 4*n → k ≤ 4*n →
    gauge (band a i (band b j (band c k f))) ((n:ℝ)^3) ≤ u

theorem Pack.ab (h : Pack a b c f n u) : Pack b a c f n u := by
  intro i j k hi hj hk
  rw [band_comm b]
  exact h _ _ _ hj hi hk
theorem Pack.bc (h : Pack a b c f n u) : Pack a c b f n u := by
  intro i j k hi hj hk
  rw [band_comm c]
  exact h _ _ _ hi hk hj

theorem Pack.pay (h : Pack a b c f n u) (hn : 0 < n)
    {i j k : ℕ} (hi : i ≤ 4*n) (hj : j ≤ 4*n) (hk : k ≤ 4*n) :
    Pay (band a i (band b j (band c k f))) ((n:ℝ)^3) (2*(n:ℝ)^3*u) :=
  (basic _ (by positivity)).mono le_rfl (mul_le_mul_of_nonneg_left (h i j k hi hj hk) (by positivity))

theorem Pack.long (h : Pack a b c f n u) (hn : 0 < n) (hu : 0 ≤ u) (q : ℕ) :
    Pay (band a q (band b n (band c n f))) (((q:ℝ)+n)*(n:ℝ)^2)
      (2*((q:ℝ)+n)*(n:ℝ)^2*u) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases z : q ≤ n
    · have k := h.pay hn (show q ≤ 4*n by omega) (show n ≤ 4*n by omega) (show n ≤ 4*n by omega)
      refine k.mono ?_ ?_
      · linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (sq_nonneg (n:ℝ))]
      · linarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (sq_nonneg (n:ℝ))) hu]
    · have k := h.pay hn (show n ≤ 4*n by omega) (show n ≤ 4*n by omega) (show n ≤ 4*n by omega)
      have y := k.add ((ih (q-n) (by omega)).sh (n • a))
      rw [← band_append,Nat.add_sub_of_le (by omega : n ≤ q),Nat.cast_sub (by omega : n ≤ q)] at y
      exact y.mono (le_of_eq (by ring)) (le_of_eq (by ring))

theorem Pack.strip (h : Pack a b c f n u) (hn : 0 < n) (hu : 0 ≤ u) (q : ℕ)
    (hq : (q:ℝ) ≤ 2*r) (nr : (n:ℝ) ≤ r) :
    Pay (avg a n (band b n (band c q f))) (3*r*n) (6*r*n*u) := by
  have e := (h.bc.ab.long hn hu q).smul (show 0 ≤ (n:ℝ)⁻¹ by positivity)
  rw [band_comm c q a,band_comm c q b] at e
  refine e.mono ?_ ?_
  · field_simp
    nlinarith
  · have t : (q:ℝ)+n ≤ 3*r := by linarith
    rw [show (n:ℝ)⁻¹ * (2*((q:ℝ)+n)*(n:ℝ)^2*u) = 2*((q:ℝ)+n)*n*u by field_simp]
    linarith [mul_le_mul_of_nonneg_right t (show 0 ≤ (n:ℝ)*u by positivity)]

theorem Pack.cap (h : Pack a b c f n u) (hn : 0 < n) (hp : p ≤ 4*n) (hq : q ≤ 4*n) :
    Pay (avg a n (band b p (band c q f))) ((n:ℝ)^2) (2*(n:ℝ)^2*u) := by
  have e := (h.pay hn (show n ≤ 4*n by omega) hp hq).smul (show 0 ≤ (n:ℝ)⁻¹ by positivity)
  exact e.mono (le_of_eq (by field_simp)) (le_of_eq (by field_simp))

end Mesh
end FH.DT
#print axioms FH.DT.Mesh.Pack.strip
#print axioms FH.DT.Mesh.Pack.cap

