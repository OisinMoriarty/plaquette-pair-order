/-
FH.E9_Caccioppoli. The energy estimate for original solutions and their increments uses the same cutoff test.
-/
import FH.E9_Cut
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

theorem point_cacc (hc : 0 < c) (hl : 0 < L) (h : c*sq p ≤ dot z p)
    (b : sq z ≤ L*sq p) (α β : ℝ) (w : V) :
    (c/2)*sq (α • p) ≤ dot z ((α * α) • p + β • (α • w + α • w))
      + (8*L/c) * (β^2*sq w) := by
  have t : 0 < c/(8*L) := by positivity
  have a := cross t ((-2*α) • z) (β • w)
  rw [dot_smul_left,dot_smul,sq_smul,sq_smul, inv_div] at a
  have d := mul_le_mul_of_nonneg_left b (mul_nonneg t.le (sq_nonneg (-2*α)))
  have e : c/(8*L) * (-2*α)^2 * (L*sq p) = c/2 * α^2 * sq p := by field_simp;ring
  rw [e] at d
  simp only [sq_smul,dot_add,dot_smul]
  linarith only [a,d,mul_le_mul_of_nonneg_left h (sq_nonneg α)]

theorem caccioppoli (hc : 0 < c) (hl : 0 < L) (hs : s < R)
    (h : W12 (Qs R x) u P) (hj : L2v (Qs s x) J) (hd : DivFree (Qs s x) J)
    (ha : ∀ y ∈ Qs s x, c * sq (P y) ≤ dot (J y) (P y))
    (hb : ∀ y ∈ Qs s x, sq (J y) ≤ L * sq (P y))
    (hf : Test (Qs s x) f) (hp : ρ ≤ s) (h1 : ∀ y ∈ Qs ρ x, f y = 1)
    (bm : ∀ y ∈ Qs s x, sq (grad f y) ≤ M) :
    en (Qs ρ x) P ≤ 16*L/c^2*M*mass₂ (Qs s x) u := by
  have g := h.mono (meas_Qs R x) (box_sub hs.le x)
  have a := g.gr.coeff hf.bounded
  have z : en (Qs ρ x) P ≤ en (Qs s x) (fun y => f y • P y) := by
    refine le_trans (le_of_eq ?_) (en_mono a (box_sub hp x))
    exact setIntegral_congr_fun (meas_Qs ρ x) fun y hy => by
      dsimp only;rw [h1 y hy,one_smul]
  have ht := hf.prod hf.1
  have w := test_pair hs ht h hj hd
  have b : (c/2)*en (Qs s x) (fun y => f y • P y) ≤
      ip (Qs s x) J (cutgrad (fun y => f y * f y) u P) + (8*L/c*M)*mass₂ (Qs s x) u := by
    unfold en ip mass₂
    have d := hj.dot (prod_cut ht g.fn g.gr)
    have e := g.fn.isq.const_mul (8*L/c*M)
    rw [←integral_const_mul,←integral_const_mul,←integral_add d e]
    refine integral_mono_ae (a.isq.const_mul _) (d.add e) ?_
    filter_upwards [ae_restrict_mem (meas_Qs s x)] with y hy
    dsimp only [cutgrad]
    rw [grad_prod hf.1 hf.1]
    refine (point_cacc hc hl (ha y hy) (hb y hy) (f y) (u y) (grad f y)).trans
      (add_le_add le_rfl ?_)
    rw [mul_assoc (8*L/c),mul_comm M]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bm y hy) (sq_nonneg _))
      (by positivity)
  rw [w,zero_add] at b
  apply le_of_mul_le_mul_left _ (show 0 < c/2 by positivity)
  exact (mul_le_mul_of_nonneg_left z (by positivity)).trans
    (b.trans_eq (by field_simp;ring))

#print axioms caccioppoli
end FHE.Interior
