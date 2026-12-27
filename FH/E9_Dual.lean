/-
FH.E9_Dual. A uniform translation estimate controls weak differentiation against compact tests.
-/
import FH.E9_SmoothDiff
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

theorem test_shift (h : Test (Qs s x) f) (v : V) :
    Test (Qs s (x + -v)) (fun y => f (y+v)) := by
  simpa only [sub_neg_eq_add] using h.translate (-v)

theorem shift_pair (hf : Test (Qs s x) f) (h : L2s (Qs R x) u)
    (hv : ‖v‖ + s ≤ R) :
    (∫ y in Qs R x, diff f v y * u y) = ∫ y in Qs s x, diff u (-v) y * f y := by
  have hs : s ≤ R := by linarith [norm_nonneg v]
  have hn : ‖-v‖ + s ≤ R := by rwa [norm_neg]
  have a := move_sub hn x
  have b := box_sub hs x
  have i := ((test_shift hf v).mono a).fun₂.pair h
  have j := (hf.mono b).fun₂.pair h
  have p := (h.move hn).pair hf.fun₂
  have q := (h.mono b).pair hf.fun₂
  simp only [diff,sub_mul]
  rw [integral_sub i j,integral_sub p q,setInt_eq (meas_Qs R x) a
    (fun y hy => by rw [test_out (test_shift hf v) hy,zero_mul]),
    setInt_eq (meas_Qs R x) b (fun y hy => by rw [test_out hf hy,zero_mul]),
    ←translate_int]
  simp only [←sub_eq_add_neg,sub_add_cancel,mul_comm (f _)]

theorem dq_pair (hf : Test (Qs s x) f) (h : L2s (Qs R x) u)
    (hv : ‖tick n • v‖ + s ≤ R) :
    (∫ y in Qs R x, dq f v n y * u y) = ∫ y in Qs s x, dq u (-v) n y * f y := by
  simp only [dq,mul_assoc,integral_const_mul,smul_neg,shift_pair hf h hv]

theorem dq_dual (hf : Test (Qs s x) f) (h : L2s (Qs R x) u) (hs : s < R) (i : Fin 3) :
    Tendsto (fun n => ∫ y in Qs s x, dq u (-(basis i)) n y * f y) atTop
      (𝓝 (∫ y in Qs s x, u y * grad f y i)) := by
  have z := (coordinate_dq hf.1 i R x).inner h
  rw [setInt_eq (meas_Qs R x) (box_sub hs.le x)
    (fun y hy => by rw [test_grad_out hf hy i,zero_mul])] at z
  simp only [mul_comm (grad f _ i)] at z
  apply z.congr'
  filter_upwards [tick_small (basis i) (sub_pos.mpr hs)] with n hn
  exact dq_pair hf h (by linarith)

theorem dq_bound_dual (hf : Test (Qs s x) f) (h : L2s (Qs R x) u)
    (hs : s < R) (hd : 0 < δ)
    (b : ∀ v : V, ‖v‖ < δ → mass₂ (Qs s x) (diff u v) ≤ M * sq v) (i : Fin 3) :
    |∫ y in Qs s x, u y * grad f y i| ≤ Real.sqrt M * Real.sqrt (mass₂ (Qs s x) f) := by
  apply le_of_tendsto (dq_dual hf h hs i).abs
  filter_upwards [tick_small (-(basis i)) (lt_min hd (sub_pos.mpr hs))] with n hn
  obtain ⟨d,k⟩ := lt_min_iff.mp hn
  have a := b _ d
  have w : L2s (Qs s x) (dq u (-(basis i)) n) :=
    (h.delta (v:=tick n • -(basis i)) (by linarith)).smul _
  refine (css_u w hf.fun₂).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_)
    (Real.sqrt_nonneg _))
  change mass₂ _ _ ≤ _
  unfold dq
  rw [mass₂_smul]
  rw [sq_smul,sq_neg',basis_sq,mul_one] at a
  have t := tick_pos n
  exact (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans_eq (by field_simp)

#print axioms dq_bound_dual
end FHE.Interior
