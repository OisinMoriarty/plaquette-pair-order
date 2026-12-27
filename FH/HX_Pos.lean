/-
FH.HX_Pos: (Y3) and (Y5) of Lemma I.15 at finite size with explicit errors: `pos_fin`, `Y5_fin`.
-/
import FH.HX_Lo
import FH.HX_Comb
import FH.HX_Fld

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR
variable {L : ℕ} [NeZero L] {X Z : Finset (Site L)}

/-- one channel at many separated translates -/
theorem fv {σ : SOp L} (hσ : IsState σ) (hT : TransInv σ) (hZ : Z.Nonempty) (K : Bool → SOp L) (A : SOp L) (hK : ∀ b, Lo Z (K b)) (hA : Lo Z A)
    (hC : Lo Z (Kr K (HX L) - HX L - Ks K A)) (h1 : ∑ b, (K b)ᴴ * K b = 1) {B : ℝ}
    (low : ∀ (J : Finset (Site L)) (s : Site L → Bool) (v : Vec (Spin L)), (EX L - B * J.card) * ‖v‖^2 ≤ (ev v (HX L - ∑ j ∈ J, (if s j then (1:ℂ) else -1) • sh j A)).re) :
    0 ≤ exc σ * (Z.card:ℝ)^2 + B + (ex σ (Kr K (HX L) - HX L - Ks K A)).re := by
  obtain ⟨J, hJ, hN⟩ := packing hZ
  have sK : ∀ j, Kr (fun b => sh j (K b)) (HX L) = sh j (Kr K (HX L)) := fun j => by
    unfold Kr; rw [sh_sum]; exact Finset.sum_congr rfl fun b _ => by rw [sh_mul, sh_mul, sh_star, sh_HX]
  have sS : ∀ j, Ks (fun b => sh j (K b)) (sh j A) = sh j (Ks K A) := fun j => by
    unfold Ks; rw [sh_sum]; exact Finset.sum_congr rfl fun b _ => by rw [sh_smul, sh_mul, sh_mul, sh_star]
  have sC : ∀ j, Kr (fun b => sh j (K b)) (HX L) - HX L - Ks (fun b => sh j (K b)) (sh j A) = sh j (Kr K (HX L) - HX L - Ks K A) := fun j => by
    rw [sK, sS, sh_sub, sh_sub, sh_HX]
  have c := comb (HX L) (fun j b => sh j (K b)) (fun j => sh j A) (EX L - B * J.card) J
    (fun j _ => by rw [Finset.sum_congr rfl fun b _ => show (sh j (K b))ᴴ * sh j (K b) = sh j ((K b)ᴴ * K b) by rw [sh_mul, sh_star], ← sh_sum, h1, sh_one])
    (fun i hi j hj hij b => (sh_lo hA j).comm (sh_lo (hK b) i) (hJ j hj i hi hij.symm))
    (fun i hi j hj hij b => by rw [sC]; exact (sh_lo hC j).comm (sh_lo (hK b) i) (hJ j hj i hi hij.symm))
    (low J)
  have k := ex_lower hσ _ _ (fun v hv => by have := c v; rwa [hv, one_pow, mul_one] at this)
  simp only [sC] at k
  rw [ex_add', ex_sum', Finset.sum_congr rfl fun j _ => sh_ex hT j _, Finset.sum_const, nsmul_eq_mul, Complex.add_re, show ((J.card:ℕ):ℂ) = ((J.card:ℝ):ℂ) by push_cast; rfl, Complex.re_ofReal_mul] at k
  have N0 : 0 < Nn L := Nn_pos
  have ed : exc σ * Nn L = (ex σ (HX L)).re - EX L := by unfold exc; field_simp
  have e0 : 0 ≤ exc σ := div_nonneg (sub_nonneg.mpr (ex_ge_gs hσ _)) N0.le
  have Jp : (0:ℝ) < J.card := by
    rcases Nat.eq_zero_or_pos J.card with h | h
    · rw [h] at hN; push_cast at hN; linarith
    · exact_mod_cast h
  set q := (ex σ (Kr K (HX L) - HX L - Ks K A)).re
  have m := mul_le_mul_of_nonneg_left hN e0
  have : 0 ≤ (J.card:ℝ) * (exc σ * (Z.card:ℝ)^2 + B + q) := by nlinarith
  exact nonneg_of_mul_nonneg_right this Jp

/-- second-order expansion of a channel near the identity, abstract part -/
lemma expd {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} {K : Bool → Matrix n n ℂ} (h1 : ∑ b, (K b)ᴴ * K b = 1) : Kr K H - H = ∑ b, (K b)ᴴ * brk H (K b) := by
  have : Kr K H = ∑ b, ((K b)ᴴ * brk H (K b) + (K b)ᴴ * K b * H) := Finset.sum_congr rfl fun b _ => by unfold brk; noncomm_ring
  rw [this, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul, add_sub_cancel_right]
lemma alg4P {n : Type*} [Fintype n] [DecidableEq n] (c r : ℂ) (P Q E P' Q' E' dP dQ dE : Matrix n n ℂ) :
    (c • 1 + r • P' + r^2 • Q' + r^3 • E') * (r • dP + r^2 • dQ + r^3 • dE) = (r * c) • dP + r^2 • (c • dQ + P' * dP) +
      r^3 • (c • dE + P' * dQ + Q' * dP + r • (P' * dE + Q' * dQ + E' * dP) + r^2 • (Q' * dE + E' * dQ) + r^3 • (E' * dE)) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, smul_add]
  module
lemma expK (hX : X.card ≤ s) {K P Q E : SOp L} (lP : Lo X P) (lQ : Lo X Q) (lE : Lo X E) {c r : ℝ} (hc : |c| ≤ 1) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (hP : opN P ≤ 1) (hQ : opN Q ≤ 1) (hE : opN E ≤ 1) (hK : K = (c:ℂ) • 1 + (r:ℂ) • P + (r:ℂ)^2 • Q + (r:ℂ)^3 • E) :
    ∃ R : SOp L, opN R ≤ 72 * s ∧ Kᴴ * brk (HX L) K = ((r:ℂ) * c) • DD P + (r:ℂ)^2 • ((c:ℂ) • DD Q + Pᴴ * DD P) + (r:ℂ)^3 • R := by
  have e1 : Kᴴ = (c:ℂ) • 1 + (r:ℂ) • Pᴴ + (r:ℂ)^2 • Qᴴ + (r:ℂ)^3 • Eᴴ := by
    rw [hK]; simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_one, Complex.star_def, map_pow, Complex.conj_ofReal]
  have e2 : brk (HX L) K = (r:ℂ) • DD P + (r:ℂ)^2 • DD Q + (r:ℂ)^3 • DD E := by
    show DD K = _; rw [hK, DD_add, DD_add, DD_add, DD_smul, DD_smul, DD_smul, DD_smul, DD_one, smul_zero, zero_add]
  rw [e1, e2, alg4P (P := P) (Q := Q) (E := E)]
  refine ⟨_, ?_, rfl⟩
  have hs : (X.card:ℝ) ≤ s := by exact_mod_cast hX
  have d : ∀ {A : SOp L}, Lo X A → opN A ≤ 1 → opN (DD A) ≤ 8 * s := fun {A} l h => (DD_le l).trans (by
    have := opN_nonneg A; calc _ ≤ 8 * (s:ℝ) * 1 := mul_le_mul (by linarith) h this (by positivity)
      _ = _ := mul_one _)
  have m : ∀ {A B : SOp L}, opN A ≤ 1 → opN B ≤ 8 * s → opN (Aᴴ * B) ≤ 8 * s := fun {A B} h h' => (opN_mul _ _).trans (by
    calc _ ≤ 1 * (8 * (s:ℝ)) := mul_le_mul ((opN_star_le _).trans h) h' (opN_nonneg _) zero_le_one
      _ = _ := one_mul _)
  have sm : ∀ {A : SOp L} {z : ℂ} {a : ℝ}, ‖z‖ ≤ 1 → opN A ≤ a → opN (z • A) ≤ a := fun {A z a} h h' => (opN_smul' _ _).trans (by
    calc _ ≤ 1 * a := mul_le_mul h h' (opN_nonneg _) zero_le_one
      _ = _ := one_mul _)
  have nr : ‖(r:ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg r0]; exact r1
  have nr2 : ‖(r:ℂ)^2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) nr
  have nr3 : ‖(r:ℂ)^3‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) nr
  have nc : ‖(c:ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; exact hc
  have dP := d lP hP; have dQ := d lQ hQ; have dE := d lE hE
  have ad : ∀ {A B : SOp L} {a b : ℝ}, opN A ≤ a → opN B ≤ b → opN (A + B) ≤ a + b := fun h h' => (opN_add _ _).trans (add_le_add h h')
  have := ad (ad (ad (ad (ad (sm nc dE) (m hP dQ)) (m hQ dP)) (sm nr (ad (ad (m hP dE) (m hQ dQ)) (m hE dP)))) (sm nr2 (ad (m hQ dE) (m hE dQ)))) (sm nr3 (m hE dE))
  refine this.trans (le_of_eq (by ring))

/-! ## square roots -/
lemma sqrt_exp {t : ℝ} (ht : |t| ≤ 1) : |Real.sqrt (1 + t) - 1 - t/2 + t^2/8| ≤ |t|^3 := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  set y := Real.sqrt (1 + t) with hy
  have y0 : 0 ≤ y := Real.sqrt_nonneg _
  have y2 : y^2 = 1 + t := Real.sq_sqrt (by linarith)
  have e : (y - 1 - t/2 + t^2/8) * (y + 1 + t/2 - t^2/8) = t^3/8 - t^4/64 := by linear_combination y2
  have p : 1/4 ≤ y + 1 + t/2 - t^2/8 := by nlinarith
  have q : |t^3/8 - t^4/64| ≤ 1/4 * |t|^3 := by
    have a : |t^4| ≤ |t|^3 := by rw [abs_pow]; have := abs_nonneg t; calc _ = |t|^3 * |t| := by ring
                                  _ ≤ |t|^3 * 1 := mul_le_mul_of_nonneg_left ht (by positivity)
                                  _ = _ := mul_one _
    have b := abs_sub (t^3/8) (t^4/64); rw [abs_div, abs_div, abs_pow t 3] at b; norm_num at b ⊢; have := pow_nonneg (abs_nonneg t) 3; rw [abs_pow] at a; linarith
  rw [← e, abs_mul, abs_of_pos (by linarith : 0 < y + 1 + t/2 - t^2/8)] at q
  have := abs_nonneg (y - 1 - t/2 + t^2/8)
  nlinarith

section F
variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
lemma fcal_add (hA : Herm A) (f g : ℝ → ℂ) : HI.fcal A (fun t => f t + g t) = HI.fcal A f + HI.fcal A g := by
  rw [fcal_def hA, fcal_def hA, fcal_def hA, ← add_mul, ← mul_add, diagonal_add]
lemma fcal_smul (hA : Herm A) (c : ℂ) (f : ℝ → ℂ) : HI.fcal A (fun t => c * f t) = c • HI.fcal A f := by
  rw [fcal_def hA, fcal_def hA, ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]; rfl
lemma fcal_quad (hA : Herm A) (a b c d : ℂ) (e : ℝ → ℂ) :
    HI.fcal A (fun t => a + b * t + c * (t * t) + d * e t) = a • 1 + b • A + c • (A * A) + d • HI.fcal A e := by
  rw [fcal_add hA (fun t => a + b * t + c * (t * t)) (fun t => d * e t), fcal_add hA (fun t => a + b * t) (fun t => c * (t * t)), fcal_add hA (fun _ => a) (fun t => b * t), fcal_smul hA, fcal_smul hA, fcal_smul hA, fcal_id hA]
  have h1 : HI.fcal A (fun _ => a) = a • 1 := by have := fcal_smul hA a (fun _ => 1); simp only [mul_one] at this; rw [this, fcal_one hA]
  have h2 : HI.fcal A (fun t => (t:ℂ) * t) = A * A := by rw [← fcal_mul hA, fcal_id hA]
  rw [h1, h2]
lemma eE_le (hA : Herm A) (i : n) : |eE A hA i| ≤ opN A := by
  have e := eV_norm A hA i
  rw [← eE_form hA i]; refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [e, one_mul]; have := norm_act_le A (eV A hA i); rwa [e, mul_one] at this

/-- the two Kraus operators `((1 ± rO)/2)^{1/2}` -/
lemma krausB (hO : Herm A) (nO : opN A ≤ 1) {r : ℝ} (r0 : 0 < r) (r1 : r ≤ 1/2) (z : ℝ) (hz : z = 1 ∨ z = -1) : ∃ (f er : ℝ → ℂ), (HI.fcal A f)ᴴ = HI.fcal A f ∧ opN (HI.fcal A er) ≤ 1 ∧
    HI.fcal A f = ((Real.sqrt (1/2) : ℝ):ℂ) • 1 + (r:ℂ) • (((Real.sqrt (1/2) * z / 2 : ℝ) : ℂ) • A) + (r:ℂ)^2 • (((-(Real.sqrt (1/2)/8) : ℝ) : ℂ) • (A * A)) + (r:ℂ)^3 • HI.fcal A er ∧
    HI.fcal A f * HI.fcal A f = ((1/2:ℝ):ℂ) • 1 + ((z * r / 2 : ℝ):ℂ) • A := by
  set c : ℝ := Real.sqrt (1/2) with hc
  have c2 : c^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have c0 : 0 ≤ c := Real.sqrt_nonneg _
  have c1 : c ≤ 1 := by nlinarith
  have z2 : z * z = 1 := by rcases hz with h | h <;> rw [h] <;> norm_num
  have az : |z| = 1 := by rcases hz with h | h <;> rw [h] <;> simp
  have r3 : r^3 ≠ 0 := (pow_pos r0 3).ne'
  have ev1 : ∀ i, |eE A hO i| ≤ 1 := fun i => (eE_le hO i).trans nO
  have small : ∀ i, |z * (r * eE A hO i)| ≤ r := fun i => by rw [abs_mul, az, one_mul, abs_mul, abs_of_pos r0]; have := ev1 i; nlinarith
  refine ⟨fun t => ((c * Real.sqrt (1 + z * (r * t)) : ℝ) : ℂ), fun t => (((r^3)⁻¹ * (c * (Real.sqrt (1 + z * (r * t)) - 1 - z * (r * t)/2 + (z * (r * t))^2/8)) : ℝ) : ℂ), ?_, ?_, ?_, ?_⟩
  · rw [fcal_star hO]; congr 1; funext t; exact Complex.conj_ofReal _
  · refine opN_fcal hO _ zero_le_one fun i => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos r0 3)), abs_mul, abs_of_nonneg c0]
    have a := sqrt_exp ((small i).trans (by linarith))
    have a2 : |z * (r * eE A hO i)|^3 ≤ r^3 := pow_le_pow_left₀ (abs_nonneg _) (small i) 3
    rw [inv_mul_le_iff₀ (pow_pos r0 3), mul_one]
    calc _ ≤ 1 * r^3 := mul_le_mul c1 (a.trans a2) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  · rw [smul_smul, smul_smul, ← fcal_quad hO]; congr 1; funext t
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_add]
    congr 1; rw [mul_inv_cancel_left₀ r3]; linear_combination (-(c * r^2 * t^2/8)) * z2
  · have q := fcal_quad hO ((1/2:ℝ):ℂ) ((z * r / 2 : ℝ):ℂ) 0 0 (fun _ => 0)
    simp only [zero_mul, add_zero, zero_smul] at q
    rw [fcal_mul hO, ← q, fcal_def hO, fcal_def hO]; congr 3; funext i
    have p : 0 ≤ 1 + z * (r * eE A hO i) := by have := neg_abs_le (z * (r * eE A hO i)); have := small i; linarith
    have := Real.mul_self_sqrt p
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]; congr 1
    linear_combination c^2 * this + (1 + z * (r * eE A hO i)) * c2
/-- `(1 - r²X†X)^{1/2}` -/
lemma krausA {B : Matrix n n ℂ} (hB : A = Bᴴ * B) (nO : opN A ≤ 1) {r : ℝ} (r0 : 0 < r) (r1 : r ≤ 1/2) : ∃ (f er : ℝ → ℂ), opN (HI.fcal A er) ≤ 1 ∧
    HI.fcal A f = ((1:ℝ):ℂ) • 1 + (r:ℂ) • (0 : Matrix n n ℂ) + (r:ℂ)^2 • (((-(1/2) : ℝ) : ℂ) • A) + (r:ℂ)^3 • HI.fcal A er ∧
    (HI.fcal A f)ᴴ * HI.fcal A f = 1 - ((r^2 : ℝ):ℂ) • A := by
  have hP : Herm A := by unfold Herm; rw [hB, conjTranspose_mul, conjTranspose_conjTranspose]
  have pp : ∀ i, 0 ≤ eE A hP i := fun i => by
    have h : ∀ v, 0 ≤ (ev v A).re := fun v => by rw [hB, ev_self]; positivity
    rw [← eE_form hP]; exact h _
  have ev1 : ∀ i, |eE A hP i| ≤ 1 := fun i => (eE_le hP i).trans nO
  have r3 : r^3 ≠ 0 := (pow_pos r0 3).ne'
  have small : ∀ i, |-(r^2 * eE A hP i)| ≤ r^2 := fun i => by rw [abs_neg, abs_mul, abs_of_pos (pow_pos r0 2)]; have := ev1 i; nlinarith [sq_nonneg r]
  refine ⟨fun t => ((Real.sqrt (1 + -(r^2 * t)) : ℝ) : ℂ), fun t => (((r^3)⁻¹ * (Real.sqrt (1 + -(r^2 * t)) - 1 + r^2 * t/2) : ℝ) : ℂ), ?_, ?_, ?_⟩
  · refine opN_fcal hP _ zero_le_one fun i => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos r0 3)), inv_mul_le_iff₀ (pow_pos r0 3), mul_one]
    have a := sqrt_exp ((small i).trans (by nlinarith : r^2 ≤ 1))
    have sm := small i
    have e : Real.sqrt (1 + -(r^2 * eE A hP i)) - 1 + r^2 * eE A hP i/2 = (Real.sqrt (1 + -(r^2 * eE A hP i)) - 1 - -(r^2 * eE A hP i)/2 + (-(r^2 * eE A hP i))^2/8) - (-(r^2 * eE A hP i))^2/8 := by ring
    rw [e]; clear e
    generalize -(r^2 * eE A hP i) = t at a sm ⊢
    have t2 : |t|^2 ≤ r^4 := by calc _ ≤ (r^2)^2 := pow_le_pow_left₀ (abs_nonneg _) sm 2
                                  _ = _ := by ring
    have t3 : |t|^3 ≤ r^4 := by calc _ = |t|^2 * |t| := by ring
                                  _ ≤ r^4 * 1 := mul_le_mul t2 (sm.trans (by nlinarith)) (abs_nonneg _) (by positivity)
                                  _ = _ := mul_one _
    have r4 : r^4 ≤ r^3/2 := by have := pow_pos r0 3; nlinarith
    rw [sq_abs] at t2
    have b := abs_sub (Real.sqrt (1 + t) - 1 - t/2 + t^2/8) (t^2/8); rw [abs_of_nonneg (show 0 ≤ t^2/8 by positivity)] at b
    have := pow_pos r0 3; linarith
  · have q := fcal_quad hP ((1:ℝ):ℂ) ((r:ℂ)^2 * ((-(1/2) : ℝ) : ℂ)) 0 ((r:ℂ)^3) (fun t => (((r^3)⁻¹ * (Real.sqrt (1 + -(r^2 * t)) - 1 + r^2 * t/2) : ℝ) : ℂ))
    rw [zero_smul, add_zero] at q
    rw [smul_zero, add_zero, smul_smul, ← q]; congr 1; funext t
    rw [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
    congr 1; rw [mul_inv_cancel_left₀ r3]; ring
  · have q := fcal_quad hP 1 (-((r^2:ℝ):ℂ)) 0 0 (fun _ => 0)
    simp only [zero_mul, add_zero, zero_smul, one_smul, neg_smul] at q
    rw [fcal_star hP, fcal_mul hP, sub_eq_add_neg, ← q, fcal_def hP, fcal_def hP]; congr 3; funext i
    have p : 0 ≤ 1 + -(r^2 * eE A hP i) := by have := neg_abs_le (-(r^2 * eE A hP i)); have := small i; nlinarith
    have := Real.mul_self_sqrt p
    rw [show star ((Real.sqrt (1 + -(r^2 * eE A hP i)) : ℝ) : ℂ) = _ from Complex.conj_ofReal _, ← Complex.ofReal_mul, this]; push_cast; ring
lemma mix1 {n : Type*} [Fintype n] [DecidableEq n] (c r : ℂ) (h : c^2 = 1/2) (U V W R1 R2 : Matrix n n ℂ) :
    (r * c) • ((c * 1 / 2) • W) + r^2 • (c • ((-(c/8)) • V) + (c * 1 / 2) • ((c * 1 / 2) • U)) + r^3 • R1 + ((r * c) • ((c * -1 / 2) • W) + r^2 • (c • ((-(c/8)) • V) + (c * -1 / 2) • ((c * -1 / 2) • U)) + r^3 • R2)
      = r^2 • ((1/4:ℂ) • U - (1/8:ℂ) • V) + r^3 • (R1 + R2) := by
  have h4 : (1/4:ℂ) = c^2/2 := by rw [h]; norm_num
  have h8 : (1/8:ℂ) = c^2/4 := by rw [h]; norm_num
  rw [h4, h8]; module
end F

/-- (Y5) before the limit, first form: `0 ≤ δ|Z|² + λ²/2 - λr σ(AO) + r²(¼σ(O DO) - ⅛σ(D(O²))) + O(r³)` -/
theorem Y5_pre (hE : Even L) (hL : 4 ≤ L) {σ : SOp L} (hσ : IsState σ) (hT : TransInv σ) {O : SOp L} (hO : Herm O) (lO : Lo X O) (nO : opN O ≤ 1) (e : Link L)
    (hXe : Disjoint e.set X) {r lam : ℝ} (r0 : 0 < r) (r1 : r ≤ 1/2) (G : Site L → SOp L) (hG : G = s1 L ∨ G = s2 L) :
    0 ≤ exc σ * ((nb X ∪ e.set).card:ℝ)^2 + lam^2/2 - lam * r * (ex σ ((G e.fst - G e.snd) * O)).re
      + r^2 * (1/4 * (ex σ (Oᴴ * DD O)).re - 1/8 * (ex σ (DD (O * O))).re) + 144 * X.card * r^3 := by
  let sg : Bool → ℝ := fun b => if b then 1 else -1
  choose f er hKs hE' hK KK using fun b => krausB hO nO r0 r1 (sg b) (by cases b <;> simp [sg])
  set c : ℝ := Real.sqrt (1/2) with hc
  have c2 : c^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have c0 : 0 ≤ c := Real.sqrt_nonneg _
  have c1 : c ≤ 1 := by nlinarith
  have asg : ∀ b, |sg b| = 1 := fun b => by cases b <;> simp [sg]
  let K : Bool → SOp L := fun b => HI.fcal O (f b)
  replace hKs : ∀ b, (K b)ᴴ = K b := hKs
  replace KK : ∀ b, K b * K b = ((1/2:ℝ):ℂ) • 1 + ((sg b * r / 2 : ℝ):ℂ) • O := KK
  have lF : ∀ f : ℝ → ℂ, Lo X (HI.fcal O f) := fun f => lO.fcal hO f
  have smo : ∀ (A : SOp L) (z : ℝ), |z| ≤ 1 → opN A ≤ 1 → opN ((z:ℂ) • A) ≤ 1 := fun A z h h' => (opN_smul' _ _).trans (by
    rw [Complex.norm_real, Real.norm_eq_abs]; have := opN_nonneg A; have := abs_nonneg z; nlinarith)
  have nOO : opN (O * O) ≤ 1 := (opN_mul _ _).trans (by have := opN_nonneg O; nlinarith)
  have hP : ∀ b, opN ((((c * sg b / 2 : ℝ) : ℂ)) • O) ≤ 1 := fun b => smo _ _ (by rw [abs_div, abs_mul, asg, abs_of_nonneg c0]; norm_num; linarith) nO
  have hQ : opN ((((-(c/8) : ℝ) : ℂ)) • (O * O)) ≤ 1 := smo _ _ (by rw [abs_neg, abs_div, abs_of_nonneg c0]; norm_num; linarith) nOO
  have h1 : ∑ b, (K b)ᴴ * K b = 1 := by
    rw [Fintype.sum_bool, hKs, hKs, KK, KK]; simp only [sg, if_true, Bool.false_eq_true, if_false]
    have : ∀ (I O : SOp L), ((1/2:ℝ):ℂ) • I + ((1 * r / 2 : ℝ):ℂ) • O + (((1/2:ℝ):ℂ) • I + ((-1 * r / 2 : ℝ):ℂ) • O) = I := fun I O => by push_cast; module
    exact this _ _
  set A : SOp L := G e.fst - G e.snd with hA
  have lG : ∀ x ∈ e.set, Lo e.set (G x) := fun x hx => by
    rcases hG with h | h <;> rw [h]
    · exact ((bS_lo hx).add (bS_lo hx).star).smul _
    · exact ((bS_lo hx).sub (bS_lo hx).star).smul _
  have lA : Lo e.set A := (lG _ (by simp [Link.set])).sub (lG _ (by simp [Link.set]))
  have cAK : ∀ b, A * K b = K b * A := fun b => lA.comm (lF _) hXe
  have KsA : Ks K ((lam:ℂ) • A) = ((lam * r : ℝ):ℂ) • (A * O) := by
    unfold Ks; rw [Fintype.sum_bool]
    have q : ∀ b, (K b)ᴴ * ((lam:ℂ) • A) * K b = (lam:ℂ) • (A * (((1/2:ℝ):ℂ) • 1 + ((sg b * r / 2 : ℝ):ℂ) • O)) := fun b => by
      rw [hKs, mul_smul_comm, smul_mul_assoc, ← cAK, mul_assoc, KK]
    rw [q, q]; simp only [sg, if_true, Bool.false_eq_true, if_false]
    rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_one]
    generalize A * O = U
    push_cast; module
  choose R hR eR using fun b => expK (s := X.card) le_rfl (lO.smul _) ((lO.mul lO).smul _) (lF (er b)) (c := c) (r := r) (by rw [abs_of_nonneg c0]; exact c1) r0.le (by linarith) (hP b) hQ (hE' b) (hK b)
  have tot : Kr K (HX L) - HX L = (r:ℂ)^2 • (((1/4:ℝ):ℂ) • (Oᴴ * DD O) - ((1/8:ℝ):ℂ) • DD (O * O)) + (r:ℂ)^3 • (R true + R false) := by
    rw [expd h1, Fintype.sum_bool, eR, eR]
    simp only [DD_smul, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, sg, if_true, Bool.false_eq_true, if_false]
    have c2' : (c:ℂ)^2 = 1/2 := by rw [← Complex.ofReal_pow, c2]; push_cast; ring
    have := mix1 (c:ℂ) (r:ℂ) c2' (Oᴴ * DD O) (DD (O * O)) (DD O) (R true) (R false)
    push_cast; exact this
  have lOe : Lo (nb X ∪ e.set) O := lO.mono ((nb_sub X).trans Finset.subset_union_left)
  have k := fv (Z := nb X ∪ e.set) hσ hT ⟨e.fst, by simp [Link.set]⟩ K ((lam:ℂ) • A) (fun b => (lF _).mono ((nb_sub X).trans Finset.subset_union_left)) ((lA.mono Finset.subset_union_right).smul _)
    (by
      rw [KsA, expd h1]
      exact (Lo.sum _ fun b _ => (((lF _).mono ((nb_sub X).trans Finset.subset_union_left)).star).mul ((DD_lo (lF _)).mono Finset.subset_union_left)).sub
        (((lA.mono Finset.subset_union_right).mul lOe).smul _)) h1 (B := lam^2/2) (fun J s v => by
      let φ : Link L → ℝ := fun f => if f.2 = e.2 ∧ f.1 - e.1 ∈ J then (if s (f.1 - e.1) then lam else -lam) else 0
      have key : ∀ {M : Type} [AddCommMonoid M] (F : Link L → M), (∀ f : Link L, ¬ (f.2 = e.2 ∧ f.1 - e.1 ∈ J) → F f = 0) → ∑ f, F f = ∑ j ∈ J, F (e.1 + j, e.2) := fun {M} _ F hF => by
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single e.2, ← Equiv.sum_comp (Equiv.addLeft e.1)]
        · refine (Finset.sum_subset (Finset.subset_univ J) fun j _ hj => hF _ ?_).symm
          rintro ⟨_, h⟩; exact hj (by simpa using h)
        · intro b _ hb; exact Finset.sum_eq_zero fun x _ => hF _ fun h => hb h.1
        · intro h; exact absurd (Finset.mem_univ _) h
      have p1 : ∑ f, φ f ^ 2 = lam^2 * J.card := by
        rw [key (fun f => φ f ^ 2) fun f hf => by simp only [φ]; rw [if_neg hf]; ring]
        rw [Finset.sum_congr rfl fun j hj => show φ (e.1 + j, e.2) ^ 2 = lam^2 by simp only [φ, add_sub_cancel_left, true_and]; rw [if_pos hj]; split_ifs <;> ring]
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      have sG : ∀ a x, sh a (G x) = G (x + a) := fun a x => by
        rcases hG with h | h <;> rw [h]
        · unfold s1; rw [sh_smul, sh_add, sh_star, sh_bS]
        · unfold s2; rw [sh_smul, sh_sub, sh_star, sh_bS]
      have p2 : ∑ f : Link L, (φ f : ℂ) • (G f.fst - G f.snd) = ∑ j ∈ J, (if s j then (1:ℂ) else -1) • sh j ((lam:ℂ) • A) := by
        rw [key (fun f => (φ f : ℂ) • (G f.fst - G f.snd)) fun f hf => by simp only [φ]; rw [if_neg hf]; simp]
        refine Finset.sum_congr rfl fun j hj => ?_
        have q : φ (e.1 + j, e.2) = if s j then lam else -lam := by simp only [φ, add_sub_cancel_left, true_and]; rw [if_pos hj]
        rw [q, hA, sh_smul, sh_sub, sG, sG, smul_smul]
        have : e.snd + j = Link.snd (L := L) (e.1 + j, e.2) := by unfold Link.snd; exact add_right_comm _ _ _
        rw [this]; show _ = _ • (G (e.1 + j) - _); congr 1; split_ifs <;> push_cast <;> ring
      have fl := flow hE hL φ v
      rw [p1] at fl
      rcases hG with h | h
      · have := fl.1; rw [← h, p2] at this; rwa [show EX L - lam^2/2 * J.card = EX L - 1/2 * (lam^2 * J.card) by ring]
      · have := fl.2; rw [← h, p2] at this; rwa [show EX L - lam^2/2 * J.card = EX L - 1/2 * (lam^2 * J.card) by ring])
  rw [KsA, tot, ex_sub', ex_add', ex_smul', ex_smul', ex_smul', ex_sub', ex_smul', ex_smul'] at k
  have rr : (ex σ (R true + R false)).re ≤ 144 * X.card := by
    refine (Complex.re_le_norm _).trans ((ex_norm_le hσ _).trans ((opN_add _ _).trans ?_)); have := hR true; have := hR false; linarith
  have r3 := mul_le_mul_of_nonneg_left rr (pow_nonneg r0.le 3)
  have cp2 : ∀ z : ℂ, ((r:ℂ)^2 * z).re = r^2 * z.re := fun z => by rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have cp3 : ∀ z : ℂ, ((r:ℂ)^3 * z).re = r^3 * z.re := fun z => by rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [Complex.sub_re, Complex.add_re, cp2, cp3, Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at k
  linarith

/-- (Y3) before the limit -/
theorem pos_pre {σ : SOp L} (hσ : IsState σ) (hT : TransInv σ) {A : SOp L} (lA : Lo X A) (hX : X.Nonempty) (nA : opN A ≤ 1) {r : ℝ} (r0 : 0 < r) (r1 : r ≤ 1/2) :
    0 ≤ exc σ * ((nb X).card:ℝ)^2 + r^2 * ((ex σ (Aᴴ * DD A)).re - 1/2 * (ex σ (DD (Aᴴ * A))).re) + 144 * X.card * r^3 := by
  set P : SOp L := Aᴴ * A with hPd
  have hP : Herm P := by unfold Herm; rw [hPd, conjTranspose_mul, conjTranspose_conjTranspose]
  have nP : opN P ≤ 1 := (opN_mul _ _).trans (by have := opN_star_le A; have := opN_nonneg A; have := opN_nonneg Aᴴ; nlinarith)
  have lP : Lo X P := lA.star.mul lA
  obtain ⟨f, er, hE', hK0, a⟩ := krausA hPd nP r0 r1
  let K0 : SOp L := HI.fcal P f
  replace a : K0ᴴ * K0 = 1 - ((r^2 : ℝ):ℂ) • P := a
  let K : Bool → SOp L := fun b => if b then (r:ℂ) • A else K0
  have hK1 : (r:ℂ) • A = ((0:ℝ):ℂ) • 1 + (r:ℂ) • A + (r:ℂ)^2 • (0 : SOp L) + (r:ℂ)^3 • (0 : SOp L) := by simp
  have lF : ∀ f : ℝ → ℂ, Lo X (HI.fcal P f) := fun f => lP.fcal hP f
  have o0 : opN (0 : SOp L) ≤ 1 := by rw [opN_zero']; exact zero_le_one
  have h1 : ∑ b, (K b)ᴴ * K b = 1 := by
    rw [Fintype.sum_bool]; show ((r:ℂ) • A)ᴴ * ((r:ℂ) • A) + K0ᴴ * K0 = 1
    rw [a, conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def, Complex.conj_ofReal, ← hPd, show (r:ℂ) * r = ((r^2:ℝ):ℂ) by push_cast; ring]; abel
  obtain ⟨R0, hR0, eR0⟩ := expK (s := X.card) (X := X) le_rfl Lo.zero (lP.smul _) (lF er) (K := K0) (c := 1) (r := r) (by simp) r0.le (by linarith) o0
    ((opN_smul' _ _).trans (by rw [Complex.norm_real]; norm_num; linarith)) hE' hK0
  obtain ⟨R1, hR1, eR1⟩ := expK (s := X.card) (X := X) le_rfl lA Lo.zero Lo.zero (c := 0) (r := r) (by simp) r0.le (by linarith) nA o0 o0 hK1
  have dz : DD (0 : SOp L) = 0 := by unfold DD brk; simp
  have tot : Kr K (HX L) - HX L = (r:ℂ)^2 • (Aᴴ * DD A - ((1/2:ℝ):ℂ) • DD P) + (r:ℂ)^3 • (R1 + R0) := by
    rw [expd h1, Fintype.sum_bool]; show ((r:ℂ) • A)ᴴ * brk (HX L) ((r:ℂ) • A) + K0ᴴ * brk (HX L) K0 = _
    rw [eR0, eR1, dz]; simp only [DD_smul, conjTranspose_zero, zero_mul, Complex.ofReal_zero, Complex.ofReal_one, one_smul, zero_smul, mul_zero, smul_zero, zero_add, add_zero]
    generalize Aᴴ * DD A = U; generalize DD P = V
    push_cast; module
  have kz : Ks K 0 = 0 := by unfold Ks; simp
  have lK : ∀ b, Lo X (K b) := fun b => by cases b; exacts [lF _, lA.smul _]
  have k := fv (Z := nb X) hσ hT (hX.mono (nb_sub X)) K 0 (fun b => (lK b).mono (nb_sub X)) Lo.zero
    (by rw [kz, sub_zero, expd h1]; exact Lo.sum _ fun b _ => ((lK b).star.mono (nb_sub X)).mul (DD_lo (lK b))) h1 (B := 0) (fun J s v => by
      have z : ∀ j, sh j (0 : SOp L) = 0 := fun j => rfl
      simp only [z, smul_zero, Finset.sum_const_zero, sub_zero, zero_mul]; exact form_ge_gs _ v)
  rw [kz, sub_zero, tot, ex_add', ex_smul', ex_smul', ex_sub', ex_smul'] at k
  have rr : (ex σ (R1 + R0)).re ≤ 144 * X.card := by
    refine (Complex.re_le_norm _).trans ((ex_norm_le hσ _).trans ((opN_add _ _).trans ?_)); linarith
  have r3 := mul_le_mul_of_nonneg_left rr (pow_nonneg r0.le 3)
  have cp2 : ∀ z : ℂ, ((r:ℂ)^2 * z).re = r^2 * z.re := fun z => by rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have cp3 : ∀ z : ℂ, ((r:ℂ)^3 * z).re = r^3 * z.re := fun z => by rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [Complex.add_re, cp2, cp3, Complex.sub_re, Complex.re_ofReal_mul] at k
  linarith
#print axioms Y5_pre
#print axioms pos_pre
end FH.HX
