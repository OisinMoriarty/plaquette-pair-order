/-
FH.E9_RayFour. Fourth powers along line segments with a rescaled parameter.
-/
import FH.E9_Ray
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

def fourth (P : V → V) (x : V) := sq (P x)^2
def en₄ (U : Set V) (P : V → V) := ∫ x in U, fourth P x

theorem fourth_pos (P : V → V) (x : V) : 0 ≤ fourth P x := sq_nonneg _
theorem en₄_nn (U : Set V) (P : V → V) : 0 ≤ en₄ U P := integral_nonneg (fourth_pos _)
theorem fourth_cont (hp : Continuous P) : Continuous (fourth P) := (sq_cont.comp hp).pow 2

theorem along_four (hf : Smooth f) (y v : V) :
    (f (y+v)-f y)^4 ≤ sq v^2 * (∫ t in unitI, fourth (grad f) (y+t • v)) := by
  have b := pow_le_pow_left₀ (sq_nonneg _) (along_sq hf y v) 2
  rw [←pow_mul,mul_pow] at b
  have c : Continuous fun t : ℝ => sq (grad f (y+t • v)) :=
    sq_cont.comp ((grad_cont' hf).comp (continuous_const.add (continuous_id.smul continuous_const)))
  exact b.trans (mul_le_mul_of_nonneg_left (unit_jensen c) (sq_nonneg _))

def betweenR (a b r : ℝ) := a + r*(b-a)
theorem betweenR_range (h : α ≤ β) {r : ℝ} (hr : r ∈ unitI) :
    α ≤ betweenR α β r ∧ betweenR α β r ≤ β := by
  unfold betweenR
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hr.1 (sub_nonneg.mpr h))
  · linarith only [mul_le_mul_of_nonneg_right hr.2 (sub_nonneg.mpr h)]

theorem ray_shift (y z : V) (α β t : ℝ) :
    ray y α z + t • ((β-α) • (z-y)) = ray y (betweenR α β t) z := by
  rw [ray,ray,betweenR,add_smul,mul_smul,add_assoc]


theorem ray_four (hf : Smooth f) (hy : y ∈ Qs R x) (hz : z ∈ Qs R x)
    (ha : 0 ≤ α) (hb : α ≤ β) :
    (f (ray y β z)-f (ray y α z))^4 ≤
      (12*R^2*β^2)^2 * ∫ t in unitI, fourth (grad f) (ray y (betweenR α β t) z) := by
  have k := along_four hf (ray y α z) ((β-α) • (z-y))
  have e : ray y α z + (β-α) • (z-y) = ray y β z := by
    rw [ray,ray,sub_smul]; abel
  rw [e] at k
  simp only [ray_shift] at k
  apply k.trans
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg (fun _ => fourth_pos _ _))
  apply pow_le_pow_left₀ (sq_nn _)
  rw [sq_smul]
  calc
    _ ≤ β^2 * (3*(2*R)^2) :=
      mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hb) (sub_le_self β ha) 2)
        ((sq_n _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (ray_near hy hz) 2) (by norm_num)))
        (sq_nn _) (sq_nonneg _)
    _ = _ := by ring

theorem ray_product (hf : Continuous f) (x y : V) (R α β : ℝ) :
    Integrable (Function.uncurry (fun (z : V) (t : ℝ) => f (ray y (betweenR α β t) z)))
    ((volume.restrict (Qs R x)).prod (volume.restrict unitI)) := by
  apply int_prod_box (D:=unitI) isCompact_Icc
  exact hf.comp (continuous_const.add ((continuous_const.add
    (continuous_snd.mul continuous_const)).smul (continuous_fst.sub continuous_const)))

#print axioms ray_four
end FHE.Interior
