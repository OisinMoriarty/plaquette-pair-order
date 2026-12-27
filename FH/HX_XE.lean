/-
FH.HX_XE: (H25), (H27), (H28) of Proposition H.15 with letters bounded in the seminorm of the state only (`cut_E`, `letter_E`), so that the large links on failures are admitted.
-/
import FH.HX_TI

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX
open FH.HX.Pm (brk_star mul3 ex_le ex_skew hY)

section C
variable {n : Type} [Fintype n] [DecidableEq n]
/-- a pair of filters in a state -/
structure Cut (c κ e : ℝ) (ρ H g g' : Matrix n n ℂ) : Prop where
  c1 : 1 ≤ c
  k0 : 0 ≤ κ
  e0 : 0 ≤ e
  gh : gᴴ = g
  gh' : g'ᴴ = g'
  gg : g * g' = g
  gg' : g' * g = g
  g1 : opN g ≤ 1
  g1' : opN g' ≤ 1
  C : sn ρ (brk H g * g') ≤ c * sn ρ g'
  gC : sn ρ (brk g (brk H g) * g') ≤ c * κ * sn ρ g'
  s1 : sn ρ ((1 - g') * H * g * g) ≤ e
/-- one letter -/
structure Let (c κ e : ℝ) (ρ H g g' A : Matrix n n ℂ) : Prop where
  a1 : opN A ≤ 1
  b1 : opN (brk g A) ≤ c * κ
  b2 : opN (brk Aᴴ (brk g A)) ≤ c * κ^2
  b3 : sn ρ (brk A (brk H g) * g') ≤ c * κ * sn ρ g'
  b3g : sn ρ (brk A (brk H g) * g) ≤ c * κ * sn ρ g'
  b4 : sn ρ (brk Aᴴ (brk H A) * g) ≤ c * κ * sn ρ g
  s : opN (g * A * (1 - g')) ≤ e
  sD : sn ρ ((1 - g') * H * g * ((Aᴴ * A + A * Aᴴ) * g)) ≤ 2 * e
variable {ρ : Matrix n n ℂ}
lemma ex_l (h : IsState ρ) (A : Matrix n n ℂ) : ‖ex ρ A‖ ≤ sn ρ A := by
  have := sn_cs3 h 1 1 A; rw [conjTranspose_one, one_mul, one_mul, sn_one h, one_mul] at this
  exact this.trans (mul_le_of_le_one_left (sn_nn _) opN_one)
lemma ex_l' (h : IsState ρ) (A : Matrix n n ℂ) : ‖ex ρ Aᴴ‖ ≤ sn ρ A := by
  rw [ex_star' h.herm, RCLike.norm_conj]; exact ex_l h A
lemma ex_2 (h : IsState ρ) (A B : Matrix n n ℂ) : ‖ex ρ (Aᴴ * B)‖ ≤ sn ρ A * sn ρ B := by
  have := sn_cs3 h A 1 B; rw [mul_one] at this
  exact this.trans (mul_le_of_le_one_left (mul_nonneg (sn_nn _) (sn_nn _)) opN_one)
variable {c κ e : ℝ} {H g g' A : Matrix n n ℂ}
/-- (H25) -/
theorem cut_E (hs : IsState ρ) (hH : Herm H) (K : Cut c κ e ρ H g g') : (ex ρ (brk g (brk H g))).re ≤ sn ρ g' * sn ρ (brk g (brk H g) * g') + 2 * e := by
  set T := (1 - g') * H * g * g with hT
  have h1 : (1 - g') * g = 0 := by rw [sub_mul, one_mul, K.gg', sub_self]
  have h2 : g * (1 - g') = 0 := by rw [mul_sub, mul_one, K.gg, sub_self]
  have hTs : Tᴴ = g * (g * H * (1 - g')) := by
    rw [hT]; simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, K.gh, K.gh', show Hᴴ = H from hH, mul_assoc]
  have a : brk g (brk H g) = g'ᴴ * (brk g (brk H g) * g') + (-T + -Tᴴ) := by
    have e1 : (1 - g') * brk g (brk H g) = -T := by
      unfold brk
      calc _ = ((1 - g') * g) * (H * g - g * H) - (1 - g') * H * g * g + ((1 - g') * g) * H * g := by noncomm_ring
        _ = _ := by rw [h1]; simp [hT]
    have e2 : brk g (brk H g) * (1 - g') = -(g * (g * H * (1 - g'))) := by
      unfold brk
      calc _ = g * H * (g * (1 - g')) - g * (g * H * (1 - g')) - (H * g - g * H) * (g * (1 - g')) := by noncomm_ring
        _ = _ := by rw [h2]; simp
    have e3 : -T * g' = -T := by rw [neg_mul, hT, mul_assoc _ g g', K.gg]
    calc _ = g' * (brk g (brk H g) * g') + (((1 - g') * brk g (brk H g)) * g' + brk g (brk H g) * (1 - g')) := by noncomm_ring
      _ = _ := by rw [e1, e2, e3, hTs, K.gh']
  have ae := congrArg (ex ρ) a; rw [ae, ex_add', ex_add', Complex.add_re, Complex.add_re]
  have z : ∀ X : Matrix n n ℂ, ex ρ (-X) = - ex ρ X := fun X => by unfold ex; rw [mul_neg, trace_neg]
  rw [z, z]
  have b1 := (Complex.re_le_norm _).trans (ex_2 hs g' (brk g (brk H g) * g'))
  have b2 := (Complex.abs_re_le_norm _).trans ((ex_l hs T).trans K.s1)
  have b3 := (Complex.abs_re_le_norm _).trans ((ex_l' hs T).trans K.s1)
  rw [Complex.neg_re, Complex.neg_re]
  linarith [neg_abs_le (ex ρ T).re, neg_abs_le (ex ρ Tᴴ).re]
lemma hY_le (hs : IsState ρ) (hH : Herm H) (K : Cut c κ e ρ H g g') (La : Let c κ e ρ H g g' A) (La' : Let c κ e ρ H g g' Aᴴ) :
    ‖ex ρ (g'ᴴ * hY H g A * g')‖ ≤ 5 * c^2 * κ * (sn ρ (A * g') * sn ρ g') + 2 * c^2 * κ^2 * sn ρ g' ^ 2 := by
  have c1 := K.c1; have k0 := K.k0
  have p0 := sn_nn (ρ := ρ) g'; have a0 := sn_nn (ρ := ρ) (A * g')
  have ck : 0 ≤ c * κ := by positivity
  have cc : c ≤ c^2 := by nlinarith
  have hCs : (brk H g)ᴴ = -(brk H g) := by rw [brk_star, K.gh, show Hᴴ = H from hH]; unfold brk; abel
  have gCs : (brk g (brk H g))ᴴ = brk g (brk H g) := by rw [brk_star, hCs, K.gh]; unfold brk; noncomm_ring
  have aCs : (brk A (brk H g))ᴴ = brk Aᴴ (brk H g) := by rw [brk_star, hCs]; unfold brk; noncomm_ring
  have e : g'ᴴ * hY H g A * g' = (A * g)ᴴ * (brk A (brk H g) * g') + (brk A (brk H g) * g)ᴴ * (A * g') + (brk g (brk H g) * g')ᴴ * Aᴴ * (A * g') + (-2:ℂ) • ((brk H g * g')ᴴ * brk g Aᴴ * (A * g')) + (-1:ℂ) • ((brk H g * g')ᴴ * brk A (brk g Aᴴ) * g') := by
    have t1 : (A * g)ᴴ = g'ᴴ * g * Aᴴ := by rw [conjTranspose_mul, K.gh, K.gh', K.gg']
    have t2 : (brk A (brk H g) * g)ᴴ = g'ᴴ * g * brk Aᴴ (brk H g) := by rw [conjTranspose_mul, K.gh, K.gh', K.gg', aCs]
    have t3 : (brk g (brk H g) * g')ᴴ = g'ᴴ * brk g (brk H g) := by rw [conjTranspose_mul, gCs]
    have t4 : (brk H g * g')ᴴ = -(g'ᴴ * brk H g) := by rw [conjTranspose_mul, hCs, mul_neg]
    rw [t1, t2, t3, t4]; unfold hY
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, neg_mul, smul_neg, neg_smul, neg_neg, one_smul]
  have ag : sn ρ (A * g) ≤ sn ρ (A * g') + c * κ * sn ρ g' := by
    have : A * g = g * (A * g') - brk g A * g' := by unfold brk; rw [sub_mul, mul_assoc A g g', K.gg, mul_assoc g A g']; abel
    rw [this]; refine (sn_sub hs _ _).trans (add_le_add ?_ ?_)
    · exact (sn_mul hs _ _).trans (mul_le_of_le_one_left a0 K.g1)
    · exact (sn_mul hs _ _).trans (mul_le_mul_of_nonneg_right La.b1 p0)
  have t1 := (ex_2 hs (A * g) (brk A (brk H g) * g')).trans (mul_le_mul ag La.b3 (sn_nn _) (by positivity))
  have t2 := (ex_2 hs (brk A (brk H g) * g) (A * g')).trans (mul_le_mul_of_nonneg_right La.b3g a0)
  have t3 := (sn_cs3 hs (brk g (brk H g) * g') Aᴴ (A * g')).trans ((mul_le_of_le_one_left (mul_nonneg (sn_nn _) a0) La'.a1).trans (mul_le_mul_of_nonneg_right K.gC a0))
  have t4 := (sn_cs3 hs (brk H g * g') (brk g Aᴴ) (A * g')).trans (mul_le_mul La'.b1 (mul_le_mul_of_nonneg_right K.C a0) (mul_nonneg (sn_nn _) a0) ck)
  have b2 := La'.b2; rw [conjTranspose_conjTranspose] at b2
  have t5 := (sn_cs3 hs (brk H g * g') (brk A (brk g Aᴴ)) g').trans (mul_le_mul b2 (mul_le_mul_of_nonneg_right K.C p0) (mul_nonneg (sn_nn _) p0) (by positivity))
  rw [e, ex_add', ex_add', ex_add', ex_add', ex_smul', ex_smul']
  have t4' : ‖(-2:ℂ) * ex ρ ((brk H g * g')ᴴ * brk g Aᴴ * (A * g'))‖ ≤ 2 * (c * κ * (c * sn ρ g' * sn ρ (A * g'))) := by
    rw [norm_mul, show ‖(-2:ℂ)‖ = 2 by norm_num]; linarith
  have t5' : ‖(-1:ℂ) * ex ρ ((brk H g * g')ᴴ * brk A (brk g Aᴴ) * g')‖ ≤ c * κ^2 * (c * sn ρ g' * sn ρ g') := by
    rw [norm_mul, show ‖(-1:ℂ)‖ = 1 by norm_num, one_mul]; exact t5
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)) t4')) t5').trans ?_)
  have z : 0 ≤ κ * (sn ρ (A * g') * sn ρ g') := by positivity
  have := mul_le_mul_of_nonneg_right cc z
  have h3 : (sn ρ (A * g') + c * κ * sn ρ g') * (c * κ * sn ρ g') = c * (κ * (sn ρ (A * g') * sn ρ g')) + c^2 * κ^2 * sn ρ g'^2 := by ring
  rw [h3]; linarith
/-- (H27), upper half of (H28) -/
theorem letter_E (hs : IsState ρ) (hH : Herm H) (K : Cut c κ e ρ H g g') (La : Let c κ e ρ H g g' A) (La' : Let c κ e ρ H g g' Aᴴ) :
    (ex ρ ((A * g)ᴴ * brk H (A * g))).re + (ex ρ ((Aᴴ * g)ᴴ * brk H (Aᴴ * g))).re ≤
      c * κ * sn ρ g ^ 2 + 5/2 * c^2 * κ * ((sn ρ (A * g') + sn ρ (Aᴴ * g')) * sn ρ g') + 2 * c^2 * κ^2 * sn ρ g' ^ 2 + 4 * e := by
  set D := Aᴴ * A + A * Aᴴ with hD
  set C := brk H g with hC
  have hCs : Cᴴ = -C := by rw [hC, brk_star, K.gh, show Hᴴ = H from hH]; unfold brk; abel
  have hDs : Dᴴ = D := by rw [hD, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  have e1 : (A * g)ᴴ * brk H (A * g) + (Aᴴ * g)ᴴ * brk H (Aᴴ * g) = gᴴ * (brk Aᴴ (brk H A) * g) + g * brk H (A * Aᴴ) * g + g * D * C := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, K.gh, hD, hC]; unfold brk; noncomm_ring
  have z1 : (ex ρ (g * brk H (A * Aᴴ) * g)).re = 0 := ex_skew hs (by
    rw [conjTranspose_mul, conjTranspose_mul, brk_star, K.gh, show Hᴴ = H from hH, conjTranspose_mul, conjTranspose_conjTranspose]; unfold brk; noncomm_ring)
  have z2 : 2 * (ex ρ (g * D * C)).re = (ex ρ (g * D * C - C * D * g)).re := by
    have : (g * D * C)ᴴ = -(C * D * g) := by rw [conjTranspose_mul, conjTranspose_mul, hCs, hDs, K.gh]; noncomm_ring
    have t := ex_star' hs.herm (g * D * C); rw [this] at t
    rw [sub_eq_add_neg, ex_add', t, Complex.add_re, Complex.conj_re]; ring
  have y : g * D * C - C * D * g = hY H g A + hY H g Aᴴ := by
    unfold hY; rw [conjTranspose_conjTranspose, two_smul, two_smul, hD, hC]; unfold brk; noncomm_ring
  have h1 : (1 - g') * g = 0 := by rw [sub_mul, one_mul, K.gg', sub_self]
  have h2 : g * (1 - g') = 0 := by rw [mul_sub, mul_one, K.gg, sub_self]
  set Y := g * D * C - C * D * g with hYd
  set T := (1 - g') * H * g * (D * g) with hT
  have hTs : Tᴴ = g * D * (g * H * (1 - g')) := by
    rw [hT, conjTranspose_mul, conjTranspose_mul D g, hDs]
    simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, K.gh, K.gh', show Hᴴ = H from hH, mul_assoc]
  have s1 : (1 - g') * Y = -T := by
    rw [hYd, hC]; unfold brk
    calc _ = ((1 - g') * g) * D * (H * g - g * H) - (1 - g') * H * g * (D * g) + ((1 - g') * g) * H * D * g := by noncomm_ring
      _ = _ := by rw [h1]; simp [hT]
  have s2 : Y * (1 - g') = -Tᴴ := by
    rw [hYd, hC, hTs]; unfold brk
    calc _ = g * D * H * (g * (1 - g')) - g * D * (g * H * (1 - g')) - (H * g - g * H) * D * (g * (1 - g')) := by noncomm_ring
      _ = _ := by rw [h2]; simp
  have s3 : -T * g' = -T := by rw [neg_mul, hT, mul_assoc _ (D * g) g', mul_assoc D g g', K.gg]
  have dec : Y = g'ᴴ * hY H g A * g' + g'ᴴ * hY H g Aᴴ * g' + (-T + -Tᴴ) := by
    rw [← s2, ← s3, ← s1, ← add_mul, ← mul_add, ← y, K.gh']; noncomm_ring
  have b := hY_le hs hH K La La'
  have b' := hY_le (A := Aᴴ) hs hH K La' (by rwa [conjTranspose_conjTranspose])
  have z : ∀ X : Matrix n n ℂ, ex ρ (-X) = - ex ρ X := fun X => by unfold ex; rw [mul_neg, trace_neg]
  have sm : ‖ex ρ (-T + -Tᴴ)‖ ≤ 4 * e := by
    rw [ex_add', z, z]; refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_neg]; have := (ex_l hs T).trans La.sD; have := (ex_l' hs T).trans La.sD; linarith
  have f1 : (ex ρ (gᴴ * (brk Aᴴ (brk H A) * g))).re ≤ c * κ * sn ρ g ^ 2 := by
    refine (Complex.re_le_norm _).trans ((ex_2 hs _ _).trans ((mul_le_mul_of_nonneg_left La.b4 (sn_nn _)).trans (le_of_eq (by ring))))
  have f2 : (ex ρ Y).re ≤ 5 * c^2 * κ * ((sn ρ (A * g') + sn ρ (Aᴴ * g')) * sn ρ g') + 4 * c^2 * κ^2 * sn ρ g' ^ 2 + 4 * e := by
    refine (Complex.re_le_norm _).trans ?_
    rw [dec, ex_add', ex_add']
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add b b')) sm).trans (le_of_eq (by ring)))
  have := K.e0
  rw [← Complex.add_re, ← ex_add', e1, ex_add', ex_add', Complex.add_re, Complex.add_re, z1]
  linarith
lemma low_sn (hs : IsState ρ) (K : Cut c κ e ρ H g g') (La' : Let c κ e ρ H g g' Aᴴ) : sn ρ (A * g)ᴴ ≤ sn ρ (Aᴴ * g') + e := by
  have : (A * g)ᴴ = g * (Aᴴ * g') + g * Aᴴ * (1 - g') := by rw [conjTranspose_mul, K.gh]; noncomm_ring
  rw [this]; refine (sn_add hs _ _).trans (add_le_add ?_ ((sn_le hs _).trans La'.s))
  exact (sn_mul hs _ _).trans (mul_le_of_le_one_left (sn_nn _) K.g1)
end C
end FH.HX.Pe
#print axioms FH.HX.Pe.cut_E
#print axioms FH.HX.Pe.letter_E
#print axioms FH.HX.Pe.low_sn
