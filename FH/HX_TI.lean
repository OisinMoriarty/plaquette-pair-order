/-
FH.HX_TI: (H25), (H27), (H28) of Proposition H.15 for bounded letters: energies of filtered letters (`cut_E`, `letter_E`).
-/
import FH.HX_TB
import FH.H_Fin

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

section C
variable {n : Type} [Fintype n] [DecidableEq n]
/-- a pair of filters -/
structure Cut (c κ e : ℝ) (H g g' : Matrix n n ℂ) : Prop where
  c1 : 1 ≤ c
  k0 : 0 ≤ κ
  e0 : 0 ≤ e
  gh : gᴴ = g
  gh' : g'ᴴ = g'
  gg : g * g' = g
  gg' : g' * g = g
  g1 : opN g ≤ 1
  g1' : opN g' ≤ 1
  C : opN (brk H g) ≤ c
  gC : opN (brk g (brk H g)) ≤ c * κ
  s1 : opN ((1 - g') * H * g) ≤ e
  s2 : opN (g * H * (1 - g')) ≤ e
/-- one letter -/
structure Let (c κ e : ℝ) (H g g' A : Matrix n n ℂ) : Prop where
  a1 : opN A ≤ 1
  b1 : opN (brk g A) ≤ c * κ
  b2 : opN (brk Aᴴ (brk g A)) ≤ c * κ^2
  b3 : opN (brk A (brk H g)) ≤ c * κ
  b4 : opN (brk Aᴴ (brk H A)) ≤ c * κ
  s : opN (g * A * (1 - g')) ≤ e
lemma brk_star (A B : Matrix n n ℂ) : (brk A B)ᴴ = brk Bᴴ Aᴴ := by unfold brk; rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul]
lemma mul3 {A B : Matrix n n ℂ} {a b : ℝ} (h : opN A ≤ a) (h' : opN B ≤ b) : opN (A * B) ≤ a * b :=
  (opN_mul _ _).trans (mul_le_mul h h' (opN_nonneg _) ((opN_nonneg _).trans h))
variable {ρ : Matrix n n ℂ}
lemma ex_le (h : IsState ρ) (A : Matrix n n ℂ) : ‖ex ρ A‖ ≤ opN A := by
  have := sn_cs3 h 1 A 1; rwa [conjTranspose_one, one_mul, mul_one, sn_one h, mul_one, mul_one] at this
lemma ex_skew (h : IsState ρ) {X : Matrix n n ℂ} (hX : Xᴴ = -X) : (ex ρ X).re = 0 := by
  have := ex_star' h.herm X; rw [hX] at this
  have e : ex ρ (-X) = - ex ρ X := by unfold ex; rw [mul_neg, trace_neg]
  rw [e] at this; have := congrArg Complex.re this; simp at this; linarith
variable {c κ e : ℝ} {H g g' A : Matrix n n ℂ}
/-- (H25) -/
theorem cut_E (hs : IsState ρ) (hH : Herm H) (K : Cut c κ e H g g') : (ex ρ (brk g (brk H g))).re ≤ c * κ * sn ρ g' ^ 2 + 2 * e := by
  have a : brk g (brk H g) = g'ᴴ * brk g (brk H g) * g' + (-((1 - g') * H * g * g) * g' + -(g * (g * H * (1 - g')))) := by
    have h1 : (1 - g') * g = 0 := by rw [sub_mul, one_mul, K.gg', sub_self]
    have h2 : g * (1 - g') = 0 := by rw [mul_sub, mul_one, K.gg, sub_self]
    have e1 : (1 - g') * brk g (brk H g) = -((1 - g') * H * g * g) := by
      unfold brk
      calc _ = ((1 - g') * g) * (H * g - g * H) - (1 - g') * H * g * g + ((1 - g') * g) * H * g := by noncomm_ring
        _ = _ := by rw [h1]; simp
    have e2 : brk g (brk H g) * (1 - g') = -(g * (g * H * (1 - g'))) := by
      unfold brk
      calc _ = g * H * (g * (1 - g')) - g * (g * H * (1 - g')) - (H * g - g * H) * (g * (1 - g')) := by noncomm_ring
        _ = _ := by rw [h2]; simp
    rw [← e1, ← e2, K.gh']; noncomm_ring
  have b1 : ‖ex ρ (g'ᴴ * brk g (brk H g) * g')‖ ≤ c * κ * sn ρ g' ^ 2 := by
    rw [pow_two]; exact (sn_cs3 hs _ _ _).trans (mul_le_mul_of_nonneg_right K.gC (mul_nonneg (sn_nn _) (sn_nn _)))
  have b2 : ‖ex ρ (-((1 - g') * H * g * g) * g' + -(g * (g * H * (1 - g'))))‖ ≤ 2 * e := by
    refine (ex_le hs _).trans ((opN_add _ _).trans ?_)
    have r1 : opN (-((1 - g') * H * g * g) * g') ≤ e * 1 * 1 := mul3 ((opN_neg _).trans (mul3 K.s1 K.g1)) K.g1'
    have r2 : opN (-(g * (g * H * (1 - g')))) ≤ 1 * e := (opN_neg _).trans (mul3 K.g1 K.s2)
    linarith
  rw [a, ex_add', Complex.add_re]
  have := Complex.re_le_norm (ex ρ (g'ᴴ * brk g (brk H g) * g')); have := Complex.re_le_norm (ex ρ (-((1 - g') * H * g * g) * g' + -(g * (g * H * (1 - g')))))
  linarith
/-- one half of the expansion of `g D C - C D g` -/
def hY (H g A : Matrix n n ℂ) : Matrix n n ℂ := g * Aᴴ * brk A (brk H g) + g * brk Aᴴ (brk H g) * A + brk g (brk H g) * Aᴴ * A + (2:ℂ) • (brk H g * brk g Aᴴ * A) + brk H g * brk A (brk g Aᴴ)
lemma hY_le (hs : IsState ρ) (K : Cut c κ e H g g') (La : Let c κ e H g g' A) (La' : Let c κ e H g g' Aᴴ) :
    ‖ex ρ (g'ᴴ * hY H g A * g')‖ ≤ 5 * c^2 * κ * (sn ρ (A * g') * sn ρ g') + 2 * c^2 * κ^2 * sn ρ g' ^ 2 := by
  have c1 := K.c1; have k0 := K.k0
  have p0 := sn_nn (ρ := ρ) g'; have a0 := sn_nn (ρ := ρ) (A * g')
  have ck : 0 ≤ c * κ := by positivity
  have cc : c ≤ c^2 := by nlinarith
  have e : g'ᴴ * hY H g A * g' = (A * g)ᴴ * brk A (brk H g) * g' + g'ᴴ * (g * brk Aᴴ (brk H g)) * (A * g') + g'ᴴ * (brk g (brk H g) * Aᴴ) * (A * g') + (2:ℂ) • (g'ᴴ * (brk H g * brk g Aᴴ) * (A * g')) + g'ᴴ * (brk H g * brk A (brk g Aᴴ)) * g' := by
    have : (A * g)ᴴ = g'ᴴ * g * Aᴴ := by rw [conjTranspose_mul, K.gh, K.gh', K.gg']
    rw [this]; unfold hY; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have ag : sn ρ (A * g) ≤ sn ρ (A * g') + c * κ * sn ρ g' := by
    have : A * g = g * (A * g') - brk g A * g' := by unfold brk; rw [sub_mul, mul_assoc A g g', K.gg, mul_assoc g A g']; abel
    rw [this]; refine (sn_sub hs _ _).trans (add_le_add ?_ ?_)
    · exact (sn_mul hs _ _).trans (mul_le_of_le_one_left a0 K.g1)
    · exact (sn_mul hs _ _).trans (mul_le_mul_of_nonneg_right La.b1 p0)
  have t1 := (sn_cs3 hs (A * g) (brk A (brk H g)) g').trans (mul_le_mul La.b3 (mul_le_mul_of_nonneg_right ag p0) (mul_nonneg (sn_nn _) p0) ck)
  have g2 : ∀ {M : Matrix n n ℂ} {m : ℝ}, opN M ≤ m → ‖ex ρ (g'ᴴ * M * (A * g'))‖ ≤ m * (sn ρ g' * sn ρ (A * g')) := fun h => (sn_cs3 hs _ _ _).trans (mul_le_mul_of_nonneg_right h (mul_nonneg p0 a0))
  have t2 := g2 (mul3 K.g1 La'.b3)
  have t3 := g2 (mul3 K.gC La'.a1)
  have t4 := g2 (mul3 K.C La'.b1)
  have b2 := La'.b2; rw [conjTranspose_conjTranspose] at b2
  have t5 := (sn_cs3 hs g' (brk H g * brk A (brk g Aᴴ)) g').trans (mul_le_mul_of_nonneg_right (mul3 K.C b2) (mul_nonneg p0 p0))
  rw [e, ex_add', ex_add', ex_add', ex_add', ex_smul']
  have t4' : ‖(2:ℂ) * ex ρ (g'ᴴ * (brk H g * brk g Aᴴ) * (A * g'))‖ ≤ 2 * (c * (c * κ) * (sn ρ g' * sn ρ (A * g'))) := by
    rw [norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num]; linarith
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)) t4')) t5).trans ?_)
  have z : 0 ≤ κ * (sn ρ (A * g') * sn ρ g') := by positivity
  have := mul_le_mul_of_nonneg_right cc z
  have h3 : c * κ * ((sn ρ (A * g') + c * κ * sn ρ g') * sn ρ g') = c * (κ * (sn ρ (A * g') * sn ρ g')) + c^2 * κ^2 * sn ρ g'^2 := by ring
  rw [h3]; linarith
/-- (H27), upper half of (H28) -/
theorem letter_E (hs : IsState ρ) (hH : Herm H) (K : Cut c κ e H g g') (La : Let c κ e H g g' A) (La' : Let c κ e H g g' Aᴴ) :
    (ex ρ ((A * g)ᴴ * brk H (A * g))).re + (ex ρ ((Aᴴ * g)ᴴ * brk H (Aᴴ * g))).re ≤
      c * κ * sn ρ g ^ 2 + 5/2 * c^2 * κ * ((sn ρ (A * g') + sn ρ (Aᴴ * g')) * sn ρ g') + 2 * c^2 * κ^2 * sn ρ g' ^ 2 + 4 * e := by
  set D := Aᴴ * A + A * Aᴴ with hD
  set C := brk H g with hC
  have hCs : Cᴴ = -C := by rw [hC, brk_star, K.gh, show Hᴴ = H from hH]; unfold brk; abel
  have hDs : Dᴴ = D := by rw [hD, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  have e1 : (A * g)ᴴ * brk H (A * g) + (Aᴴ * g)ᴴ * brk H (Aᴴ * g) = gᴴ * brk Aᴴ (brk H A) * g + g * brk H (A * Aᴴ) * g + g * D * C := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, K.gh, hD, hC]; unfold brk; noncomm_ring
  have z1 : (ex ρ (g * brk H (A * Aᴴ) * g)).re = 0 := ex_skew hs (by
    rw [conjTranspose_mul, conjTranspose_mul, brk_star, K.gh, show Hᴴ = H from hH, conjTranspose_mul, conjTranspose_conjTranspose]; unfold brk; noncomm_ring)
  have z2 : 2 * (ex ρ (g * D * C)).re = (ex ρ (g * D * C - C * D * g)).re := by
    have : (g * D * C)ᴴ = -(C * D * g) := by rw [conjTranspose_mul, conjTranspose_mul, hCs, hDs, K.gh]; noncomm_ring
    have t := ex_star' hs.herm (g * D * C); rw [this] at t
    rw [sub_eq_add_neg, ex_add', t, Complex.add_re, Complex.conj_re]; ring
  have D2 : opN D ≤ 2 := (opN_add _ _).trans (by linarith [mul3 La'.a1 La.a1, mul3 La.a1 La'.a1])
  have y : g * D * C - C * D * g = hY H g A + hY H g Aᴴ := by
    unfold hY; rw [conjTranspose_conjTranspose, two_smul, two_smul, hD, hC]; unfold brk; noncomm_ring
  have h1 : (1 - g') * g = 0 := by rw [sub_mul, one_mul, K.gg', sub_self]
  have h2 : g * (1 - g') = 0 := by rw [mul_sub, mul_one, K.gg, sub_self]
  set Y := g * D * C - C * D * g with hYd
  have s1 : (1 - g') * Y = -((1 - g') * H * g * (D * g)) := by
    rw [hYd, hC]; unfold brk
    calc _ = ((1 - g') * g) * D * (H * g - g * H) - (1 - g') * H * g * (D * g) + ((1 - g') * g) * H * D * g := by noncomm_ring
      _ = _ := by rw [h1]; simp
  have s2 : Y * (1 - g') = -(g * D * (g * H * (1 - g'))) := by
    rw [hYd, hC]; unfold brk
    calc _ = g * D * H * (g * (1 - g')) - g * D * (g * H * (1 - g')) - (H * g - g * H) * D * (g * (1 - g')) := by noncomm_ring
      _ = _ := by rw [h2]; simp
  have dec : Y = g'ᴴ * hY H g A * g' + g'ᴴ * hY H g Aᴴ * g' + (-((1 - g') * H * g * (D * g)) * g' + -(g * D * (g * H * (1 - g')))) := by
    rw [← s1, ← s2, ← add_mul, ← mul_add, ← y, K.gh']; noncomm_ring
  have b := hY_le hs K La La'
  have b' := hY_le (A := Aᴴ) hs K La' (by rwa [conjTranspose_conjTranspose])
  have sm : ‖ex ρ (-((1 - g') * H * g * (D * g)) * g' + -(g * D * (g * H * (1 - g'))))‖ ≤ 4 * e := by
    refine (ex_le hs _).trans ((opN_add _ _).trans ?_)
    have r1 : opN (-((1 - g') * H * g * (D * g)) * g') ≤ e * (2 * 1) * 1 := mul3 ((opN_neg _).trans (mul3 K.s1 (mul3 D2 K.g1))) K.g1'
    have r2 : opN (-(g * D * (g * H * (1 - g')))) ≤ 1 * 2 * e := (opN_neg _).trans (mul3 (mul3 K.g1 D2) K.s2)
    linarith
  have f1 : (ex ρ (gᴴ * brk Aᴴ (brk H A) * g)).re ≤ c * κ * sn ρ g ^ 2 := by
    rw [pow_two]; exact (Complex.re_le_norm _).trans ((sn_cs3 hs _ _ _).trans (mul_le_mul_of_nonneg_right La.b4 (mul_nonneg (sn_nn _) (sn_nn _))))
  have f2 : (ex ρ Y).re ≤ 5 * c^2 * κ * ((sn ρ (A * g') + sn ρ (Aᴴ * g')) * sn ρ g') + 4 * c^2 * κ^2 * sn ρ g' ^ 2 + 4 * e := by
    refine (Complex.re_le_norm _).trans ?_
    rw [dec, ex_add', ex_add']
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add b b')) sm).trans (le_of_eq (by ring)))
  have := K.e0
  rw [← Complex.add_re, ← ex_add', e1, ex_add', ex_add', Complex.add_re, Complex.add_re, z1]
  linarith
lemma low_sn (hs : IsState ρ) (K : Cut c κ e H g g') (La' : Let c κ e H g g' Aᴴ) : sn ρ (A * g)ᴴ ≤ sn ρ (Aᴴ * g') + e := by
  have : (A * g)ᴴ = g * (Aᴴ * g') + g * Aᴴ * (1 - g') := by rw [conjTranspose_mul, K.gh]; noncomm_ring
  rw [this]; refine (sn_add hs _ _).trans (add_le_add ?_ ((sn_le hs _).trans La'.s))
  exact (sn_mul hs _ _).trans (mul_le_of_le_one_left (sn_nn _) K.g1)
end C
end FH.HX.Pm
#print axioms FH.HX.Pm.cut_E
#print axioms FH.HX.Pm.letter_E
#print axioms FH.HX.Pm.low_sn
