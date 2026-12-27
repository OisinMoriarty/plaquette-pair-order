/-
FH.HX_XP: the field inequality for an abstract system: (H3), the named input `ChiH` ((H21) of Theorem H.13) and (H35) together: `field_ineq`; port of FH.HX_TU.
-/
import FH.HX_XO
import FH.HX_TU

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX
open FH.HX.Pm (brk_star mul3 mk_div kap2_chi half_r cardLk)

section S
variable {L : ℕ} [NeZero L] {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] [SysN L n]
variable {β ν : ℝ}
/-! ### two layers -/
lemma l1_add (A B : Matrix n n ℂ) : l1 (A + B) = l1 A + l1 B := by unfold l1; exact add_kronecker _ _ _
lemma l2_add (A B : Matrix n n ℂ) : l2 (A + B) = l2 A + l2 B := by unfold l2; exact kronecker_add _ _ _
lemma l1_smul (c : ℂ) (A : Matrix n n ℂ) : l1 (c • A) = c • l1 A := by unfold l1; exact smul_kronecker _ _ _
lemma l2_smul (c : ℂ) (A : Matrix n n ℂ) : l2 (c • A) = c • l2 A := by unfold l2; exact kronecker_smul _ _ _
lemma l1_star (A : Matrix n n ℂ) : l1 Aᴴ = (l1 A)ᴴ := by unfold l1; rw [conjTranspose_kronecker, conjTranspose_one]
lemma l2_star (A : Matrix n n ℂ) : l2 Aᴴ = (l2 A)ᴴ := by unfold l2; rw [conjTranspose_kronecker, conjTranspose_one]
lemma l1_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℂ) : l1 (∑ i ∈ s, A i) = ∑ i ∈ s, l1 (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; unfold l1; exact zero_kronecker _
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, l1_add, ih]
lemma l2_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix n n ℂ) : l2 (∑ i ∈ s, A i) = ∑ i ∈ s, l2 (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; unfold l2; exact kronecker_zero _
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, l2_add, ih]
/-- two-layer density -/
def n2 (n : Type) [Fintype n] [DecidableEq n] [SysN L n] (x : HI.Site L) : Matrix (n × n) (n × n) ℂ := l1 (nx n x) + l2 (nx n x)
def We (n : Type) [Fintype n] [DecidableEq n] [SysN L n] (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ) (e : Link L) : Matrix (n × n) (n × n) ℂ := ∑ x, (f e x : ℂ) • n2 n x - (d e : ℂ) • 1
def Fe (n : Type) [Fintype n] [DecidableEq n] [SysN L n] (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ) : Matrix (n × n) (n × n) ℂ := (1/2:ℂ) • ∑ e : Link L, (We n f d e * Je (bs L n) e + Je (bs L n) e * We n f d e)
lemma n2_h (x : HI.Site L) : Herm (n2 n x) := by unfold n2 Herm; rw [conjTranspose_add, ← l1_star, ← l2_star, nx_h]
lemma We_h (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ) (e : Link L) : Herm (We n f d e) := (Herm.sum _ fun x => (n2_h x).rsmul _).sub (Herm.rsmul (by unfold Herm; exact conjTranspose_one) _)
lemma Je_h (e : Link L) : Herm (Je (bs L n) e) := by
  unfold Je Herm; simp only []; rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
lemma Fe_h (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ) : Herm (Fe n f d) := by
  unfold Fe; rw [half_r]; refine Herm.rsmul (Herm.sum _ fun e => ?_) _
  unfold Herm; rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, show (We n f d e)ᴴ = _ from We_h f d e, show (Je (bs L n) e)ᴴ = _ from Je_h e, add_comm]
/-- NAMED input: (H21) of Theorem H.13 for the kernel with multiplier `1 - λ` at momentum `p`, real and imaginary part, all offsets up to `N⁵` -/
def ChiH (L : ℕ) [NeZero L] (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] [SysN L n] (β Kc : ℝ) (lm : HI.Site L → ℝ) (p : HI.Site L) : Prop :=
  ∀ f : Link L → HI.Site L → ℝ, (f = (fun e x => (Pm.fk lm p e x).re) ∨ f = fun e x => (Pm.fk lm p e x).im) → ∀ d : Link L → ℝ, (∀ e, |d e| ≤ (Nn L)^5) →
    chiF β (two (Hs L n)) (Fe n f d) ≤ Kc * (Nn L + ∑ e, (HI.gib β (two (Hs L n)) (We n f d e * We n f d e)).re)
lemma aP_re (β : ℝ) : aP L (rG β (Hs L n)) = ((HI.gib β (Hs L n) (Pop (bs L n))).re : ℂ) := by
  have := gib_re (L := L) (β := β) (bq n (0 : HI.Site L)); rw [gib_rG] at this; exact this
lemma Vf_x (lm : HI.Site L → ℝ) (p : HI.Site L) (e : Link L) : Vf n ν lm p e = ∑ x, Pm.fk lm p e x • ((nx n x : Matrix n n ℂ) - (ν:ℂ) • 1) := by
  unfold Vf Pm.fk; simp only [nt_four, Finset.sum_smul, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
lemma nx_brb (x z : HI.Site L) (ν : ℂ) : brk ((nx n x : Matrix n n ℂ) - ν • 1) (bs L n z) = if x = z then -bs L n z else 0 := by
  rw [brk_1l]
  have h := congrArg conjTranspose (nx_br (L := L) (n := n) x z)
  rw [brk_star, conjTranspose_conjTranspose, nx_h] at h
  have e : brk (nx n x : Matrix n n ℂ) (bs L n z) = -brk (bs L n z) (nx n x) := by unfold brk; abel
  rw [e, h]; split_ifs
  · rw [conjTranspose_conjTranspose]
  · rw [conjTranspose_zero, neg_zero]
lemma Vf_normal (lm : HI.Site L → ℝ) (p : HI.Site L) (e : Link L) (ρ : Matrix n n ℂ) : sn ρ (Vf n ν lm p e)ᴴ = sn ρ (Vf n ν lm p e) := by
  have c : Commute (Vf n ν lm p e)ᴴ (Vf n ν lm p e) := by
    unfold Vf; rw [conjTranspose_sum]; refine Commute.sum_left _ _ _ fun q _ => Commute.sum_right _ _ _ fun q' _ => ?_
    rw [conjTranspose_smul, nts]; exact (Commute.smul_left (Commute.smul_right (show Commute (nt n ν (-(p + q))) (nt n ν (p + q')) from nt_comm ν _ _) _) _)
  unfold sn; rw [conjTranspose_conjTranspose, c.eq]
lemma Vf_chg (lm : HI.Site L → ℝ) (p : HI.Site L) (e : Link L) : Chg L 0 (Vf n ν lm p e) := Chg.sum _ fun q => (nt_chg ν _).smul _
/-- size of the first offset -/
lemma cB_le {ρ : Matrix n n ℂ} (st : IsState ρ) {lm : HI.Site L → ℝ} {Cf : ℝ} (h : ∀ j, (Nn L)⁻¹ * ∑ q, ‖Pm.mk lm j q‖ ≤ Cf) (p : HI.Site L) (e : Link L) (z : HI.Site L) :
    ‖cB ρ (Vf n ν lm p e) z‖ ≤ sn ρ (Vf n ν lm p e) + Cf := by
  set V := Vf n ν lm p e with hV
  have b : brk V (bs L n z) = (-Pm.fk lm p e z) • bs L n z := by
    rw [hV, Vf_x, brk_suml', Finset.sum_eq_single z]
    · rw [brk_sml, nx_brb, if_pos rfl, smul_neg, neg_smul]
    · intro x _ hx; rw [brk_sml, nx_brb, if_neg hx, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have s : sy V (bs L n z) = bs L n z * V + (1/2:ℂ) • ((-Pm.fk lm p e z) • bs L n z) := by rw [← b]; unfold sy brk; module
  have B1 : opN (bq n (0 : HI.Site L))ᴴ ≤ 1 := opN_bs 0
  unfold cB; rw [s, mul_add, ex_add', mul_smul_comm, mul_smul_comm, ex_smul', ex_smul']
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have := sn_cs3 st 1 ((bq n (0 : HI.Site L))ᴴ * bs L n z) V
    rw [conjTranspose_one, one_mul, sn_one st, one_mul, mul_assoc] at this
    exact this.trans (mul_le_of_le_one_left (sn_nn _) ((opN_mul _ _).trans (mul_le_one₀ B1 (opN_nonneg _) (bs_le z))))
  · have k := (FH.HX.Pm.ex_le st ((bq n (0 : HI.Site L))ᴴ * bs L n z)).trans ((opN_mul _ _).trans (mul_le_one₀ B1 (opN_nonneg _) (bs_le z)))
    have f := Pm.fk_le h p e z
    have : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
    rw [norm_mul, norm_mul, norm_neg, this]
    have := mul_le_mul f k (norm_nonneg _) ((norm_nonneg _).trans f); have := norm_nonneg (Pm.fk lm p e z); have := norm_nonneg (ex ρ ((bq n (0 : HI.Site L))ᴴ * bs L n z)); nlinarith
/-- two-layer seminorm of one layer -/
lemma sn_two (V : Matrix n n ℂ) : sn (rG β (two (Hs L n))) (l1 V) = sn (rG β (Hs L n)) V ∧ sn (rG β (two (Hs L n))) (l2 V) = sn (rG β (Hs L n)) V := by
  have o : ex (rG β (Hs L n)) (1 : Matrix n n ℂ) = 1 := ex_one (rG_state Hs_h β)
  have k := fun A B : Matrix n n ℂ => ex_kr (L := L) (β := β) A B A B
  constructor
  · have := k V 1; rw [gib_rG, conjTranspose_one, mul_one, o, mul_one] at this; unfold sn l1; rw [this]
  · have := k 1 V; rw [gib_rG, conjTranspose_one, mul_one, o, one_mul] at this; unfold sn l2; rw [this]
lemma sn_Wc (V : Matrix n n ℂ) (o : ℂ) : sn (rG β (two (Hs L n))) (Wc V o) ≤ 2 * sn (rG β (Hs L n)) V + ‖o‖ := by
  have st := rG_state (two_he (Hs_h (L := L) (n := n))) β
  unfold Wc; refine (sn_sub st _ _).trans (add_le_add ((sn_add st _ _).trans (le_of_eq ?_)) (le_of_eq ?_))
  · rw [(sn_two V).1, (sn_two V).2]; ring
  · rw [sn_smul st, sn_one st, mul_one]
lemma Wc_star (V : Matrix n n ℂ) (o : ℂ) : (Wc V o)ᴴ = Wc Vᴴ (conj o) := by
  unfold Wc; rw [conjTranspose_sub, conjTranspose_add, ← l1_star, ← l2_star, conjTranspose_smul, conjTranspose_one]; rfl
/-- cost of the modes -/
def gp (ρ : Matrix n n ℂ) (ν : ℝ) (lm : HI.Site L → ℝ) (p : HI.Site L) : ℝ := ∑ j : Bool, ∑ q, ‖Pm.mk lm j q‖^2 * sn ρ (nt n ν (p + q)) ^ 2
lemma gp_nn (ρ : Matrix n n ℂ) (ν : ℝ) (lm : HI.Site L → ℝ) (p : HI.Site L) : 0 ≤ gp ρ ν lm p := by unfold gp; positivity
lemma Vf_sum {ρ : Matrix n n ℂ} (st : IsState ρ) (lm : HI.Site L → ℝ) (p : HI.Site L) : ∑ e, sn ρ (Vf n ν lm p e) ^ 2 = Nn L * gp ρ ν lm p := by
  rw [Fintype.sum_prod_type_right]; unfold gp; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  have := pars_a st fun q => Pm.mk lm j q • nt n ν (p + q)
  simp only [sn_smul st, mul_pow] at this; rw [← this]; refine Finset.sum_congr rfl fun z _ => ?_
  unfold Vf; congr 2; exact Finset.sum_congr rfl fun q _ => by rw [smul_smul, mul_comm]

/-- **the field inequality** with constant `Cf` -/
def FI (L : ℕ) [NeZero L] (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] [SysN L n] (β ν Cf : ℝ) (lm : HI.Site L → ℝ) (p : HI.Site L) : Prop := ∀ A : Matrix n n ℂ, Chg L 1 A →
    Nn L * ‖Tn (rG β (Hs L n)) ν lm p A‖^2 ≤ 4000000 * Cf^2 * (1 + gp (rG β (Hs L n)) ν lm p) *
      (EG β (two (Hs L n)) (A ⊗ₖ bq n (0 : HI.Site L)) + (dG β (two (Hs L n)) (A ⊗ₖ bq n (0 : HI.Site L)) + dG β (two (Hs L n)) (A ⊗ₖ bq n (0 : HI.Site L))ᴴ) / β)

set_option maxHeartbeats 2000000 in
/-- **the field inequality** -/
theorem field_ineq (hβ : 0 < β) {lm : HI.Site L → ℝ} {Cf Kc C' : ℝ} (l0 : lm 0 = 1) (hk : ∀ q : HI.Site L, q ≠ 0 → kap2 q ≠ 0) (hC : 1 ≤ Cf) (hKc : 0 ≤ Kc) (hC' : Cf^2 * Kc ≤ C'^2) (hνa : |ν| ≤ 3) (hNC : 707 * Cf ≤ (Nn L)^4)
    (h : ∀ j, (Nn L)⁻¹ * ∑ q, ‖Pm.mk lm j q‖ ≤ Cf) (ha : 0.02 ≤ (HI.gib β (Hs L n) (Pop (bs L n))).re) (p : HI.Site L) (hχ : ChiH L n β Kc lm p) : FI L n β ν C' lm p := by
  intro A hA
  have N0 := Nn_pos (L := L)
  have hY : Herm (two (Hs L n)) := two_he Hs_h
  have st := rG_state (Hs_h (L := L) (n := n)) β
  have st2 := rG_state hY β
  set ρ := rG β (Hs L n) with hρ
  set a : ℝ := (HI.gib β (Hs L n) (Pop (bs L n))).re with hadef
  have a0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have aC : aP L ρ = (a:ℂ) := aP_re β
  have aCn : aP L ρ ≠ 0 := by rw [aC]; exact_mod_cast a0.ne'
  let V := Vf n ν lm p
  let o : Link L → ℂ := fun e => (cB ρ (V e) e.fst + cB ρ (V e) e.snd) / aP L ρ
  have oe : ∀ e, o e * aP L ρ = cB ρ (V e) e.fst + cB ρ (V e) e.snd := fun e => div_mul_cancel₀ _ aCn
  let d : Link L → ℂ := fun e => o e + 2 * ν * ∑ x, Pm.fk lm p e x
  let f1 : Link L → HI.Site L → ℝ := fun e x => (Pm.fk lm p e x).re
  let f2 : Link L → HI.Site L → ℝ := fun e x => (Pm.fk lm p e x).im
  let d1 : Link L → ℝ := fun e => (d e).re
  let d2 : Link L → ℝ := fun e => (d e).im
  have We12 : ∀ e, We n f1 d1 e + Complex.I • We n f2 d2 e = Wc (V e) (o e) := fun e => by
    have i1 : We n f1 d1 e + Complex.I • We n f2 d2 e = ∑ x, Pm.fk lm p e x • n2 n x - d e • 1 := by
      unfold We; rw [smul_sub, sub_add_sub_comm, Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, ← add_smul]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [smul_smul, ← add_smul]; congr 1; simp only [f1, f2]; rw [mul_comm Complex.I]; exact Complex.re_add_im _
      · congr 1; simp only [d1, d2]; rw [mul_comm Complex.I]; exact Complex.re_add_im _
    rw [i1]; unfold Wc; simp only [V]; rw [Vf_x, l1_sum, l2_sum, ← Finset.sum_add_distrib]
    have : ∀ x, l1 (Pm.fk lm p e x • ((nx n x : Matrix n n ℂ) - (ν:ℂ) • 1)) + l2 (Pm.fk lm p e x • ((nx n x : Matrix n n ℂ) - (ν:ℂ) • 1)) = Pm.fk lm p e x • n2 n x - (Pm.fk lm p e x * (2 * ν)) • 1 := fun x => by
      rw [l1_smul, l2_smul, sub_eq_add_neg, ← neg_smul, l1_add, l2_add, l1_smul, l2_smul]
      have o1 : l1 (1 : Matrix n n ℂ) = 1 := by unfold l1; exact one_kronecker_one
      have o2 : l2 (1 : Matrix n n ℂ) = 1 := by unfold l2; exact one_kronecker_one
      rw [o1, o2]; unfold n2; module
    simp only [this]; rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_mul]; simp only [d]; module
  have hFe : Fe n f1 d1 + Complex.I • Fe n f2 d2 = ∑ e, (1/2:ℂ) • (Wc (V e) (o e) * Je (bs L n) e + Je (bs L n) e * Wc (V e) (o e)) := by
    unfold Fe; rw [smul_comm, ← smul_add, Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← We12]; congr 1; rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]; module
  set U : Matrix (n × n) (n × n) ℂ := A ⊗ₖ bq n (0 : HI.Site L) with hU
  set E := EG β (two (Hs L n)) U + (dG β (two (Hs L n)) U + dG β (two (Hs L n)) Uᴴ) / β with hE
  have key : HI.gib β (two (Hs L n)) (Uᴴ * Fe n f1 d1) + Complex.I * HI.gib β (two (Hs L n)) (Uᴴ * Fe n f2 d2) = -(Complex.I * ((Nn L : ℂ) * Tn ρ ν lm p A)) := by
    rw [← gib_smul', ← gib_add', ← mul_smul_comm, ← mul_add, hFe, Finset.mul_sum, gib_sum]
    have : ∀ e, HI.gib β (two (Hs L n)) (Uᴴ * ((1/2:ℂ) • (Wc (V e) (o e) * Je (bs L n) e + Je (bs L n) e * Wc (V e) (o e)))) = Complex.I * (Gc ρ A (V e) e.fst - Gc ρ A (V e) e.snd) := fun e => edge hA (Vf_chg lm p e) e (oe e)
    simp only [this]; rw [← Finset.mul_sum, contr (rG_mom (L := L) (n := n) β) l0 hk p A]; ring
  -- field sizes
  set g := gp ρ ν lm p with hg
  have g0 : 0 ≤ g := gp_nn _ _ _ _
  have o1 : ∀ e, ‖o e‖ ≤ 100 * sn ρ (V e) + 100 * Cf := fun e => by
    have k1 := cB_le (ν := ν) st h p e e.fst; have k2 := cB_le (ν := ν) st h p e e.snd
    have k3 := norm_add_le (cB ρ (V e) e.fst) (cB ρ (V e) e.snd)
    simp only [o]; rw [norm_div, aC, Complex.norm_real, Real.norm_of_nonneg a0.le, div_le_iff₀ a0]
    have k4 : 0 ≤ sn ρ (V e) + Cf := add_nonneg (sn_nn _) (by linarith)
    have k5 : ‖cB ρ (V e) e.fst + cB ρ (V e) e.snd‖ ≤ 2 * (sn ρ (V e) + Cf) := by linarith
    nlinarith
  have wb : ∀ e, sn (rG β (two (Hs L n))) (Wc (V e) (o e)) ≤ 102 * sn ρ (V e) + 100 * Cf ∧ sn (rG β (two (Hs L n))) (Wc (V e) (o e))ᴴ ≤ 102 * sn ρ (V e) + 100 * Cf := fun e => by
    constructor
    · have := sn_Wc (L := L) (β := β) (V e) (o e); have := o1 e; linarith
    · rw [Wc_star]; have := sn_Wc (L := L) (β := β) (V e)ᴴ (conj (o e)); rw [RCLike.norm_conj, ← hρ, Vf_normal] at this; have := o1 e; linarith
  have half : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
  have w1 : ∀ e, sn (rG β (two (Hs L n))) (We n f1 d1 e) ≤ 102 * sn ρ (V e) + 100 * Cf := fun e => by
    have : We n f1 d1 e = (1/2:ℂ) • (Wc (V e) (o e) + (Wc (V e) (o e))ᴴ) := by
      rw [← We12, conjTranspose_add, conjTranspose_smul, show (We n f1 d1 e)ᴴ = _ from We_h f1 d1 e, show (We n f2 d2 e)ᴴ = _ from We_h f2 d2 e, Complex.star_def, Complex.conj_I]; module
    rw [this, sn_smul st2, half]; have := sn_add st2 (Wc (V e) (o e)) (Wc (V e) (o e))ᴴ; have := wb e; linarith
  have w2 : ∀ e, sn (rG β (two (Hs L n))) (We n f2 d2 e) ≤ 102 * sn ρ (V e) + 100 * Cf := fun e => by
    have : Complex.I • We n f2 d2 e = (1/2:ℂ) • (Wc (V e) (o e) - (Wc (V e) (o e))ᴴ) := by
      rw [← We12, conjTranspose_add, conjTranspose_smul, show (We n f1 d1 e)ᴴ = _ from We_h f1 d1 e, show (We n f2 d2 e)ᴴ = _ from We_h f2 d2 e, Complex.star_def, Complex.conj_I]; module
    have i : sn (rG β (two (Hs L n))) (Complex.I • We n f2 d2 e) = sn (rG β (two (Hs L n))) (We n f2 d2 e) := by rw [sn_smul st2, Complex.norm_I, one_mul]
    rw [← i, this, sn_smul st2, half]; have := sn_sub st2 (Wc (V e) (o e)) (Wc (V e) (o e))ᴴ; have := wb e; linarith
  have vs : ∑ e, sn ρ (V e) ^ 2 = Nn L * g := Vf_sum st lm p
  have C2 : 1 ≤ Cf^2 := one_le_pow₀ hC
  have vn : ∀ e, sn ρ (V e) ≤ 6 * Nn L * Cf := fun e => by
    refine (sn_le st _).trans ?_
    show opN (Vf n ν lm p e) ≤ _
    rw [Vf_x]; refine (opN_sum _ _).trans ((Finset.sum_le_sum (g := fun _ => Cf * 6) fun x _ => ?_).trans (le_of_eq ?_))
    · refine (opN_smul' _ _).trans (mul_le_mul (Pm.fk_le h p e x) (nc_le hνa x) (opN_nonneg _) (by linarith))
    · rw [Finset.sum_const, nsmul_eq_mul, card_N]; ring
  have N1' : 1 ≤ Nn L := by
    have : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
    unfold Nn; exact one_le_pow₀ this
  have dn : ∀ e, ‖d e‖ ≤ (Nn L)^5 := fun e => by
    have a1 := (o1 e).trans (add_le_add_right (mul_le_mul_of_nonneg_left (vn e) (by norm_num : (0:ℝ) ≤ 100)) _)
    have a2 : ‖2 * (ν:ℂ) * ∑ x, Pm.fk lm p e x‖ ≤ 6 * (Nn L * Cf) := by
      have s : ‖∑ x, Pm.fk lm p e x‖ ≤ Nn L * Cf := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => Pm.fk_le h p e x).trans (le_of_eq ?_)); rw [Finset.sum_const, nsmul_eq_mul, card_N]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖(2:ℂ)‖ = 2 by norm_num]
      have := mul_le_mul hνa s (norm_nonneg _) (by norm_num); linarith
    have a3 : Cf ≤ Nn L * Cf := le_mul_of_one_le_left (by linarith) N1'
    have a4 : Nn L * (707 * Cf) ≤ (Nn L)^5 := by have := mul_le_mul_of_nonneg_left hNC N0.le; rw [← pow_succ'] at this; exact this
    refine (norm_add_le _ _).trans ?_; linarith
  have chi : ∀ (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ), (f = (fun e x => (Pm.fk lm p e x).re) ∨ f = fun e x => (Pm.fk lm p e x).im) → (∀ e, |d e| ≤ (Nn L)^5) → (∀ e, sn (rG β (two (Hs L n))) (We n f d e) ≤ 102 * sn ρ (V e) + 100 * Cf) → chiF β (two (Hs L n)) (Fe n f d) ≤ 500000 * C'^2 * (1 + g) * (2 * Nn L) := fun f d hf hd hw => by
    refine (hχ f hf d hd).trans ?_
    have : ∀ e, (HI.gib β (two (Hs L n)) (We n f d e * We n f d e)).re ≤ 21000 * sn ρ (V e)^2 + 20000 * Cf^2 := fun e => by
      have q := sn_sq st2 (We n f d e); rw [show (We n f d e)ᴴ = _ from We_h f d e] at q; rw [gib_rG, ← q]
      have := pow_le_pow_left₀ (sn_nn _) (hw e) 2; nlinarith [sq_nonneg (sn ρ (V e) - Cf)]
    have s := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => this e
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, vs, Finset.sum_const, nsmul_eq_mul, cardLk] at s
    have s1 : Nn L + ∑ e, (HI.gib β (two (Hs L n)) (We n f d e * We n f d e)).re ≤ 1000000 * Cf^2 * (1 + g) * Nn L := by
      have : Nn L * g ≤ Cf^2 * (Nn L * g) := le_mul_of_one_le_left (by positivity) C2
      have : 0 ≤ Cf^2 * (Nn L * g) := by positivity
      have : Nn L ≤ Cf^2 * Nn L := le_mul_of_one_le_left N0.le C2
      nlinarith
    refine (mul_le_mul_of_nonneg_left s1 hKc).trans ?_
    have := mul_le_mul_of_nonneg_right hC' (show 0 ≤ 1000000 * (1 + g) * Nn L by positivity)
    linarith
  have x1 := chi f1 d1 (Or.inl rfl) (fun e => (Complex.abs_re_le_norm _).trans (dn e)) w1
  have x2 := chi f2 d2 (Or.inr rfl) (fun e => (Complex.abs_im_le_norm _).trans (dn e)) w2
  have E0 : 0 ≤ E := by
    have a1 := (H_2_2_proof _ (two (Hs L n)) U β hY hβ).1
    have d0 : 0 ≤ dG β (two (Hs L n)) Uᴴ := by unfold dG; rw [gib_rG]; exact ex_sq_nn st2 _
    have d0' : 0 ≤ dG β (two (Hs L n)) U := by unfold dG; rw [gib_rG]; exact ex_sq_nn st2 _
    have e1 : 1 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
    have : dG β (two (Hs L n)) Uᴴ / (Real.exp 1 * β) ≤ dG β (two (Hs L n)) Uᴴ / β := div_le_div_of_nonneg_left d0 hβ (le_mul_of_one_le_left hβ.le e1)
    have : 0 ≤ dG β (two (Hs L n)) U / β := by positivity
    rw [hE, add_div]; linarith
  have y1 := (H_2_3_proof _ (two (Hs L n)) U (Fe n f1 d1) β hY (Fe_h f1 d1) hβ).trans (mul_le_mul_of_nonneg_right x1 E0)
  have y2 := (H_2_3_proof _ (two (Hs L n)) U (Fe n f2 d2) β hY (Fe_h f2 d2) hβ).trans (mul_le_mul_of_nonneg_right x2 E0)
  have z := congrArg norm key
  rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg N0.le] at z
  have z1 := norm_add_le (HI.gib β (two (Hs L n)) (Uᴴ * Fe n f1 d1)) (Complex.I * HI.gib β (two (Hs L n)) (Uᴴ * Fe n f2 d2))
  rw [z, norm_mul, Complex.norm_I, one_mul] at z1
  have z2 := pow_le_pow_left₀ (by positivity) z1 2
  have z3 : (Nn L)^2 * ‖Tn ρ ν lm p A‖^2 ≤ 4 * (500000 * C'^2 * (1 + g) * (2 * Nn L) * E) := by
    rw [mul_pow] at z2
    nlinarith [sq_nonneg (‖HI.gib β (two (Hs L n)) (Uᴴ * Fe n f1 d1)‖ - ‖HI.gib β (two (Hs L n)) (Uᴴ * Fe n f2 d2)‖)]
  have z4 : Nn L * (Nn L * ‖Tn ρ ν lm p A‖^2) ≤ Nn L * (4000000 * C'^2 * (1 + g) * E) := by linarith
  have := le_of_mul_le_mul_left z4 N0
  exact this
end S
end FH.HX.Pe
#print axioms FH.HX.Pe.field_ineq
