/-
FH.E9_Gap. Defect estimates for a nonsmooth limiting integrand.
-/
import FH.E9_Solve
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}

/-- Nonnegative defect measured with the old supporting plane. -/
def gap (q : V → ℝ) (t : ℝ) (p z r : V) :=
  energy q t⁻¹ t r + t * sq z - q p - dot z (r-p)

theorem gap_nonneg (ht : 0 < t) (h : Sub q p z) (r : V) : 0 ≤ gap q t p z r := by
  let b := closeAt q t⁻¹ r
  have e := h b
  rw [dot_sub] at e
  have a := cross ht z (r-b)
  rw [dot_sub] at a
  change 0 ≤ q b + t⁻¹*sq (r-b) + t*sq r + t*sq z - q p - dot z (r-p)
  rw [dot_sub]
  linarith only [e,a,mul_nonneg ht.le (sq_nn r)]

theorem gap_cost (hq : E1 q 1 ω) (ht : 0 < t) (p : V) :
    energy q t⁻¹ t p ≤ q p + t*sq p := by
  have e := least hq (inv_pos.mpr ht).le p p
  rw [obj,sub_self,sq_zero',mul_zero,add_zero] at e
  exact add_le_add e le_rfl

theorem gap_size (hq : E1 q 1 ω) (ht : 0 < t) (hl : t ≤ 1) (h : Sub q p z) (r : V) :
    sq z ≤ 8*ω*gap q t p z r + 64*ω^2*sq r := by
  have hω := hq.Cpos
  have k := conj_lo hq z
  rw [←fenchel hq h,div_le_iff₀ (by positivity)] at k
  have a := cross (show 0 < (8*ω)⁻¹ by positivity) z r
  rw [inv_inv,inv_mul_eq_div] at a
  have m : dot z r - 8*ω*sq r ≤ sq z/(8*ω) := by linarith only [a]
  rw [le_div_iff₀ (by positivity)] at m
  have z₀ := (envelope hq (one_le_inv₀ ht |>.mpr hl) ht hl).data.nn r
  have y := mul_nonneg hω.le (add_nonneg z₀ (mul_nonneg ht.le (sq_nn z)))
  rw [gap,dot_sub]
  linarith only [k,m,y]

theorem gap_int (hq : E1 q 1 ω) (ht : 0 < t) (hl : t ≤ 1)
    (hp : L2v U P) (hj : L2v U J) (hg : L2v U G) :
    IntegrableOn (fun x => gap q t (P x) (J x) (G x)) U :=
  (((evaluate (envelope hq ((one_le_inv₀ ht).mpr hl) ht hl).data hg).add
    (hj.isq.const_mul _)).sub (evaluate hq hp)).sub (hj.dot (hg.sub hp))

#print axioms gap_nonneg
#print axioms gap_size
end FHE.Interior
