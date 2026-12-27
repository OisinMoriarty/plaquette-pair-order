/-
V84. The exact matrix side of the second bound in (H19): the third
derivative (one ordinary rate, two densities) is at most a microscopic
constant times MM. Everything is for the actual rate operator and the
actual Wfld, at any β, slope and offset. No smallness, no path law.
-/
import FH.D84G_Rate
import FH.HX_Lo
import FH.HY_All

open Matrix FH.HI FH.HX
open FH.HR (prodEmb_mul ex_add' ex_smul' ex_sub')
noncomputable section
namespace FH.V84

section abstract_bound
variable {n : Type*} [Fintype n] [DecidableEq n] {ρ W O : Matrix n n ℂ}

/-- (W²O + 2WOW + OW²)/4 -/
def tri (W O : Matrix n n ℂ) : Matrix n n ℂ :=
  (1/4:ℂ) • (W * W * O + (2:ℂ) • (W * O * W) + O * W * W)

theorem tri_eq (W O : Matrix n n ℂ) :
    tri W O = W * O * W + (1/4:ℂ) • (W * brk W O - brk W O * W) := by
  unfold tri
  rw [HY.dbl, smul_add, smul_smul]
  norm_num [brk]

/-- The constant is a + b/4 in every dimension. -/
theorem tri_bound (h : IsState ρ) (hW : Herm W) {a b : ℝ} (ha : opN O ≤ a)
    (hb : opN (brk W O) ≤ b) :
    |(ex ρ (tri W O)).re| ≤ (a + b/4) * (1 + (ex ρ (W * W)).re) := by
  have hs : sn ρ W ^ 2 = (ex ρ (W * W)).re := by
    rw [sn_sq h, show Wᴴ = W from hW]
  have s0 := sn_nn (ρ := ρ) W
  have a0 : 0 ≤ a := (opN_nonneg _).trans ha
  have b0 : 0 ≤ b := (opN_nonneg _).trans hb
  have h1 : ‖ex ρ (W * O * W)‖ ≤ a * sn ρ W ^ 2 := by
    have := sn_cs3 h W O W
    rw [show Wᴴ = W from hW] at this
    exact this.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right ha (by positivity))
  have h2 : ‖ex ρ (W * brk W O)‖ ≤ sn ρ W * b := by
    have := sn_cs h W (brk W O)
    rw [show Wᴴ = W from hW] at this
    exact this.trans (mul_le_mul_of_nonneg_left ((sn_le h _).trans hb) s0)
  have h3 : ‖ex ρ (brk W O * W)‖ ≤ b * sn ρ W := by
    have := sn_cs h (brk W O)ᴴ W
    rw [conjTranspose_conjTranspose] at this
    exact this.trans (mul_le_mul_of_nonneg_right
      (((sn_le h _).trans (FH.HR.opN_star_le _)).trans hb) s0)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [tri_eq, ex_add', ex_smul', ex_sub', ← hs]
  have h4 : ‖(1/4:ℂ) * (ex ρ (W * brk W O) - ex ρ (brk W O * W))‖ ≤ (1/4) * (2 * b * sn ρ W) := by
    rw [norm_mul, show ‖(1/4:ℂ)‖ = 1/4 by norm_num]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (by norm_num)
  refine (norm_add_le _ _).trans ?_
  nlinarith [mul_nonneg b0 (sq_nonneg (sn ρ W - 1))]

end abstract_bound

section support
variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

theorem lo_prod (X : Finset S) (P : Matrix V V ℂ) :
    Lo X (prodEmb fun x => if x ∈ X then P else 1) := by
  intro y hy O
  unfold HI.emb
  rw [prodEmb_mul, prodEmb_mul]
  congr 1
  funext x
  by_cases hx : x = y
  · subst hx
    simp [hy]
  · simp [hx]
end support

section model
variable {L : ℕ} [NeZero L] {D : Local}

/-- the charge of both layers at a site -/
def nn (x : HI.Site L) : FH.HR.D84G.Doubled L := l1 (nF x) + l2 (nF x)

theorem nn_le (x : HI.Site L) : opN (nn x) ≤ 6 :=
  (FH.HR.opN_add _ _).trans ((add_le_add ((Pm.opN_l1 _).trans (nF_le x))
    ((Pm.opN_l2 _).trans (nF_le x))).trans (by norm_num))

theorem lift_comm {A B : FOp L} (h : A * B = B * A) :
    (l1 A + l2 A) * l1 B = l1 B * (l1 A + l2 A) ∧ (l1 A + l2 A) * l2 B = l2 B * (l1 A + l2 A) := by
  unfold l1 l2
  constructor <;>
  · rw [add_mul, mul_add]
    simp only [← mul_kronecker_mul, one_mul, mul_one, h]

/-- The ordinary rate conserves nothing at its two endpoints, but every
other site charge commutes with it. -/
theorem nn_comm (e : Link L) {x : HI.Site L} (hx : x ∉ ({e.fst, e.snd} : Finset (HI.Site L))) :
    nn x * FH.HR.D84G.rate D e = FH.HR.D84G.rate D e * nn x := by
  have key {A : FOp L} (hA : Lo ({e.fst, e.snd} : Finset (HI.Site L)) A) :
      nF x * A = A * nF x := by
    rw [nF_e]
    exact (hA x hx _).symm
  have hp := key (A := D.PX {e.fst, e.snd}) (lo_prod _ _)
  have hb (y : HI.Site L) (hy : y ∈ ({e.fst, e.snd} : Finset (HI.Site L))) :
      Lo ({e.fst, e.snd} : Finset (HI.Site L)) (D.bF y) := Lo.emb hy _
  have hh : Lo ({e.fst, e.snd} : Finset (HI.Site L)) (FH.HR.D84G.hop D e.fst e.snd) :=
    ((hb e.snd (by simp)).star).mul (hb e.fst (by simp))
  have hk := key (hh.add hh.star)
  obtain ⟨p1, p2⟩ := lift_comm hp
  obtain ⟨k1, k2⟩ := lift_comm hk
  have hs : nn x * FH.HR.D84G.success D {e.fst, e.snd} =
      FH.HR.D84G.success D {e.fst, e.snd} * nn x := by
    unfold nn FH.HR.D84G.success
    rw [← mul_assoc, p1, mul_assoc, p2, ← mul_assoc]
  have ht : nn x * ((1/2:ℂ) • two (FH.HR.D84G.hop D e.fst e.snd + (FH.HR.D84G.hop D e.fst e.snd)ᴴ)) =
      ((1/2:ℂ) • two (FH.HR.D84G.hop D e.fst e.snd + (FH.HR.D84G.hop D e.fst e.snd)ᴴ)) * nn x := by
    unfold nn two
    rw [mul_smul_comm, smul_mul_assoc, mul_add, k1, k2, ← add_mul]
  unfold FH.HR.D84G.rate FH.HR.D84G.rateAt
  rw [← mul_assoc, ← mul_assoc, hs, mul_assoc _ (nn x), ht, ← mul_assoc, mul_assoc _ (nn x), hs,
    ← mul_assoc]

theorem brk_le {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ} {a b : ℝ}
    (ha : opN A ≤ a) (hb : opN B ≤ b) : opN (brk A B) ≤ 2 * a * b := by
  have a0 := (opN_nonneg A).trans ha
  have h1 := (FH.HR.opN_mul A B).trans (mul_le_mul ha hb (opN_nonneg _) a0)
  have h2 := (FH.HR.opN_mul B A).trans (mul_le_mul hb ha (opN_nonneg _) ((opN_nonneg B).trans hb))
  exact (FH.HR.opN_sub _ _).trans (by linarith)

/-- One ordinary event changes the field on ANY row by at most a constant
multiple of the largest coefficient. The offset is not seen. -/
theorem field_brk (hD : D.Good) {f : Link L → HI.Site L → ℝ} {F : ℝ}
    (hf : ∀ i x, |f i x| ≤ F) (d : Link L → ℝ) (i e : Link L) :
    opN (brk (Wfld f d i) (FH.HR.D84G.rate D e)) ≤ 48 * F := by
  have F0 : 0 ≤ F := (abs_nonneg _).trans (hf i e.fst)
  have he : brk (Wfld f d i) (FH.HR.D84G.rate D e) =
      ∑ x, (f i x : ℂ) • brk (nn x) (FH.HR.D84G.rate D e) := by
    unfold Wfld brk nn
    rw [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub, Finset.sum_sub_distrib]
    abel
  have hz : ∀ x ∉ ({e.fst, e.snd} : Finset (HI.Site L)),
      (f i x : ℂ) • brk (nn x) (FH.HR.D84G.rate D e) = 0 := fun x hx => by
    rw [brk, nn_comm e hx, sub_self, smul_zero]
  rw [he, ← Finset.sum_subset (Finset.subset_univ ({e.fst, e.snd} : Finset (HI.Site L)))
    fun x _ hx => hz x hx]
  refine (opN_sum _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 24 * F) fun x _ => ?_).trans ?_
  · refine (opN_smul' _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ F * (2 * 6 * 2) := mul_le_mul (hf i x)
          (brk_le (nn_le x) (FH.HR.D84G.rate_le hD e)) (opN_nonneg _) F0
      _ = _ := by ring
  · rw [Finset.sum_const, nsmul_eq_mul]
    have : ((({e.fst, e.snd} : Finset (HI.Site L)).card : ℝ)) ≤ 2 := by
      exact_mod_cast Finset.card_le_two
    nlinarith

/-- The exact third derivative, integrated over the heat time of the rate
probe and summed over the bonds: β Σ ⟨(W²O + 2WOW + OW²)/4⟩. -/
def third (D : Local) (p : FH.HR.Pt) (f : Link p.L → HI.Site p.L → ℝ) (d : Link p.L → ℝ) : ℝ :=
  p.β * ∑ i, (HI.gib p.β (two (Hmu D p.L p.ε p.μ)) (tri (Wfld f d i) (FH.HR.D84G.rate D i))).re

/-- Microscopic, given the uniform bound F of H.11. -/
def triC (F : ℝ) : ℝ := 2 * (2 + 12 * F)

theorem triC_nn {F : ℝ} (h : 0 ≤ F) : 0 ≤ triC F := by unfold triC; positivity

theorem cardL (L : ℕ) [NeZero L] : (Fintype.card (Link L) : ℝ) = 2 * Nn L := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_prod, ZMod.card]
  unfold Nn
  push_cast
  ring

/-- **(H19), exact side.** -/
theorem third_le (hD : D.Good) (p : FH.HR.Pt) (hβ : 0 ≤ p.β) {f : Link p.L → HI.Site p.L → ℝ}
    {F : ℝ} (hF : 0 ≤ F) (hf : ∀ i x, |f i x| ≤ F) (d : Link p.L → ℝ) :
    |third D p f d| ≤ triC F * FH.HR.MM D p f d := by
  have hY := two_herm (Hmu_herm D p.L p.ε p.μ)
  have hs := rG_state hY p.β
  let w := fun i => (HI.gib p.β (two (Hmu D p.L p.ε p.μ)) (Wfld f d i * Wfld f d i)).re
  have w0 (i) : 0 ≤ w i := by
    have := gib_sq hY p.β (Wfld f d i)
    rwa [HY.Wfld_he] at this
  have h (i : Link p.L) : |(HI.gib p.β (two (Hmu D p.L p.ε p.μ))
      (tri (Wfld f d i) (FH.HR.D84G.rate D i))).re| ≤ (2 + 12 * F) * (1 + w i) := by
    have := tri_bound hs (HY.Wfld_he f d i) (FH.HR.D84G.rate_le hD i) (field_brk hD hf d i i)
    rw [← gib_rG, ← gib_rG] at this
    exact this.trans (le_of_eq (by simp only [w]; ring))
  have hn : 0 ≤ Nn p.L := by unfold Nn; positivity
  have hsum : |∑ i, (HI.gib p.β (two (Hmu D p.L p.ε p.μ))
      (tri (Wfld f d i) (FH.HR.D84G.rate D i))).re| ≤ (2 + 12 * F) * (2 * Nn p.L + ∑ i, w i) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, cardL]
  unfold third FH.HR.MM triC
  rw [abs_mul, abs_of_nonneg hβ]
  refine (mul_le_mul_of_nonneg_left hsum hβ).trans ?_
  have hw : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => w0 i
  change _ ≤ 2 * (2 + 12 * F) * (Nn p.L * p.β + p.β * ∑ i, w i)
  have : 0 ≤ (2 + 12 * F) * (p.β * ∑ i, w i) := by positivity
  nlinarith

end model
end FH.V84
#print axioms FH.V84.tri_bound
#print axioms FH.V84.nn_comm
#print axioms FH.V84.field_brk
#print axioms FH.V84.third_le
