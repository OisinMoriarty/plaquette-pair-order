/-
FH.E9_Morrey. An explicit Morrey estimate in the open sup-norm cube.
-/
import FH.E9_RayFinal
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

def Morrey (U : Set V) (f : V → ℝ) (P : V → V) :=
  ∀ {R : ℝ} {x : V}, Qs R x ⊆ U → ∀ {y z : V}, y ∈ Qs R x → z ∈ Qs R x →
    (f y - f z)^4 ≤ 18874368 * R * en₄ (Qs R x) P

theorem smooth_morrey (hf : Smooth f) (U : Set V) : Morrey U f (grad f) := by
  intro R x _ y z hy hz
  have hr : 0 < R := (dist_nonneg.trans_lt (box_mem.mp hy))
  have b (w : V) : (f y-f z)^4 ≤ 8*((f w-f y)^4 + (f w-f z)^4) := by
    have d := four_add (f y-f w) (f w-f z)
    rwa [sub_add_sub_cancel,show (f y-f w)^4 = (f w-f y)^4 by ring] at d
  have i (y : V) := int_cont_box ((hf.continuous.sub
    (continuous_const (y:=f y))).pow 4) R x
  have ii : IntegrableOn (fun _ => (f y-f z)^4) (Qs R x) := integrableOn_const (box_fin R x).ne
  have e := integral_mono ii
    (((i y).add (i z)).const_mul 8) b
  rw [setIntegral_const,smul_eq_mul,box_vol x hr,integral_const_mul,integral_add' (i y) (i z)] at e
  apply le_of_mul_le_mul_left _ (show 0 < 8*R^3 by positivity)
  linarith only [e,ray_final hf hy,ray_final hf hz]

#print axioms smooth_morrey
end FHE.Interior
