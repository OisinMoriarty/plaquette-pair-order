/-
FH.HX_XK: (H1) for both signs of `h` in the form used by the wedge (`Hz_of`), and the seed (Step 6) in a filtered Gibbs state of `Hmu` (`seedF`): the filled state of `g ρ g / p` is a spin state
with small excess, translation invariant, with the same masses; Lemmas I.2, H.3, I.11.
-/
import FH.HX_XJ
import FH.HX_TP

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX
open FH.HX.Pm (Pr KW KW_nn)

section F
variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
/-- a two-layer partition function is even in the current field: gauge transformation `(-1)^Q` of one layer -/
lemma pf_even {H N : Matrix n n ℂ} {q : n → ℝ} (hN : N = diagonal fun s => (q s : ℂ)) (hH : Herm H) (NH : N * H = H * N) {L : ℕ} [NeZero L] {b : HI.Site L → Matrix n n ℂ} (Nb : ∀ x, brk N (b x) = (-1:ℂ) • b x)
    (j : Bool) (hJ : Herm (Jj b j)) (h β : ℝ) : pf β (two H - ((-h:ℝ):ℂ) • Jj b j) = pf β (two H - (h:ℂ) • Jj b j) := by
  set v : n → ℂ := fun s => Complex.exp (Real.pi * Complex.I * q s) with hv
  have vv : ∀ s, conj (v s) * v s = 1 := fun s => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have : ‖v s‖ = 1 := by simp only [hv]; rw [Complex.norm_exp]; simp
    rw [this]; norm_num
  set V : Matrix n n ℂ := diagonal v with hV
  have VV : Vᴴ * V = 1 := by rw [hV, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext s; exact vv s
  have VV' : V * Vᴴ = 1 := mul_eq_one_comm.mp VV
  have VH : V * H = H * V := by
    ext s s'; rw [hV, diagonal_mul, mul_diagonal]
    have k := congrFun (congrFun NH s) s'; rw [hN, diagonal_mul, mul_diagonal] at k
    by_cases z : H s s' = 0
    · rw [z, mul_zero, zero_mul]
    · have : (q s : ℂ) = q s' := by have := sub_eq_zero.mpr k; rw [mul_comm (H s s'), ← sub_mul] at this; exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right z)
      simp only [hv]; rw [this, mul_comm]
  have Vb : ∀ x, V * b x = -(b x * V) := fun x => by
    ext s s'; rw [Matrix.neg_apply, hV, diagonal_mul, mul_diagonal]
    have k := congrFun (congrFun (Nb x) s) s'; unfold brk at k; rw [hN, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul] at k
    by_cases z : b x s s' = 0
    · rw [z, mul_zero, zero_mul, neg_zero]
    · have : (q s : ℂ) = q s' - 1 := by
        have t : ((q s : ℂ) - q s' + 1) * b x s s' = 0 := by linear_combination k
        linear_combination (mul_eq_zero.mp t).resolve_right z
      have e : v s = - v s' := by
        simp only [hv]; rw [this, mul_sub, Complex.exp_sub, mul_one, Complex.exp_pi_mul_I, div_neg, div_one]
      rw [e]; ring
  set W : Matrix (n × n) (n × n) ℂ := V ⊗ₖ 1 with hW
  have WW : Wᴴ * W = 1 := by rw [hW, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, VV, one_mul, one_kronecker_one]
  have WW' : W * Wᴴ = 1 := mul_eq_one_comm.mp WW
  have w1 : ∀ X, W * l1 X = (V * X) ⊗ₖ 1 := fun X => by unfold l1; rw [hW, ← mul_kronecker_mul, one_mul]
  have w1' : ∀ X, l1 X * W = (X * V) ⊗ₖ 1 := fun X => by unfold l1; rw [hW, ← mul_kronecker_mul, one_mul]
  have w2 : ∀ X, W * l2 X = l2 X * W := fun X => by unfold l2; rw [hW, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, one_mul, mul_one]
  have negk : ∀ X : Matrix n n ℂ, (-X) ⊗ₖ (1 : Matrix n n ℂ) = -(X ⊗ₖ 1) := fun X => by rw [← neg_one_smul ℂ X, smul_kronecker, neg_one_smul]
  have t : W * two H = two H * W := by unfold two; rw [mul_add, add_mul, w1, w1', w2, VH]
  have b1 : ∀ x, W * l1 (b x) = -(l1 (b x) * W) := fun x => by rw [w1, w1', Vb, negk]
  have Vb' : ∀ x, V * (b x)ᴴ = -((b x)ᴴ * V) := fun x => by
    have k := congrArg (fun Z => V * Zᴴ * V) (Vb x)
    simp only [conjTranspose_mul, conjTranspose_neg] at k
    have e1 : V * ((b x)ᴴ * Vᴴ) * V = V * (b x)ᴴ := by rw [mul_assoc, mul_assoc, VV, mul_one]
    have e2 : V * -(Vᴴ * (b x)ᴴ) * V = -((b x)ᴴ * V) := by rw [mul_neg, neg_mul, ← mul_assoc, VV', one_mul]
    rwa [e1, e2] at k
  have b2 : ∀ x, W * (l1 (b x))ᴴ = -((l1 (b x))ᴴ * W) := fun x => by
    have e : (l1 (b x))ᴴ = l1 (b x)ᴴ := by unfold l1; rw [conjTranspose_kronecker, conjTranspose_one]
    rw [e, w1, w1', Vb', negk]
  have c2 : ∀ x, W * (l2 (b x))ᴴ = (l2 (b x))ᴴ * W := fun x => by
    have e : (l2 (b x))ᴴ = l2 (b x)ᴴ := by unfold l2; rw [conjTranspose_kronecker, conjTranspose_one]
    rw [e, w2]
  have J : W * Jj b j = -(Jj b j * W) := by
    unfold Jj; rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have p1 : ∀ {A B : Matrix (n × n) (n × n) ℂ}, W * A = -(A * W) → W * B = B * W → W * (A * B) = -(A * B * W) := fun {A B} h h' => by rw [← mul_assoc, h, neg_mul, mul_assoc, h', ← mul_assoc]
    have p2 : ∀ {A B : Matrix (n × n) (n × n) ℂ}, W * A = A * W → W * B = -(B * W) → W * (A * B) = -(A * B * W) := fun {A B} h h' => by rw [← mul_assoc, h, mul_assoc, h', mul_neg, ← mul_assoc]
    unfold Je; simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [mul_smul_comm, smul_mul_assoc, ← smul_neg]; congr 1
    rw [mul_sub, mul_add, mul_add, p1 (b2 _) (w2 _), p2 (c2 _) (b1 _), p2 (c2 _) (b1 _), p1 (b2 _) (w2 _), sub_mul, add_mul, add_mul]; abel
  have hY : Herm (two H) := two_herm hH
  refine FH.HX.pf_tw WW WW' (A := two H - (h:ℂ) • Jj b j) (hY.sub (hJ.rsmul h)) (hY.sub (hJ.rsmul (-h))) ?_ β
  rw [mul_sub, sub_mul, t, mul_smul_comm, smul_mul_assoc, J]; push_cast; module
lemma pf_two {H : Matrix n n ℂ} (hH : Herm H) (β : ℝ) : pf β (two H) = pf β H ^ 2 := by
  have ht : ((gexp β (two H)).trace) = (gexp β H).trace * (gexp β H).trace := by rw [gexp_two hH, trace_kronecker]
  have hr : ((gexp β H).trace).im = 0 := by
    have h := ex_real (ρ := gexp β H) (A := 1) (by
      unfold Herm gexp HI.fcal
      split_ifs with hx
      · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, mul_assoc]; congr 3
        funext i; simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]) herm_one
    unfold ex at h; rwa [mul_one] at h
  unfold pf; rw [ht, Complex.mul_re, hr]; ring
end F
lemma seed_num {C v x : ℝ} (hC : 0 ≤ C) (v0 : 0 ≤ v) (h : x ≤ C * (v / (C + 1))) : x ≤ v := by
  refine h.trans ?_; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
lemma seed_num2 {C v : ℝ} (hC : 0 ≤ C) : v / (C + 1) = v / (4 * (C + 1)) + v / (4 * (C + 1)) + v / (2 * (C + 1)) := by
  have : C + 1 ≠ 0 := by positivity
  field_simp; ring
/-- masses of a translation-invariant spin state with small excess (Lemma I.11 after symmetrisation) -/
lemma disk_low {L : ℕ} [nz : NeZero L] (hev : Even L) (L11 : 10^11 ≤ L) {u : ℝ} (hu : 0 < u) (hu13 : u ≤ 1e-13) {σ : SOp L} (sσ : IsState σ) (tσ : TransInv σ) (hx : exc σ ≤ u^3) : 0.0304 ≤ mDisk (bS L) σ u := by
  have LR : (10:ℝ)^11 ≤ L := by exact_mod_cast L11
  have LN : (L:ℝ) ≤ Nn L := by unfold Nn; nlinarith
  have N0 := Nn_pos (L := L)
  -- symmetrisation
  have hc : ∀ x y, T2 σ x y = T2 σ 0 (y - x) := fun x y => by
    have := T2_perm (Equiv.addRight x) σ x y; rw [show permS (Equiv.addRight x) σ = σ from tσ x] at this
    rw [this]; congr 1 <;> simp [sub_eq_add_neg]
  have h3 := r3_T sσ tσ
  have xr : exc (r3 σ) = exc σ := by unfold exc; rw [en_avg (by omega) (c := T2 σ 0) hc h3]
  have se := I_11_of I_7_proof I_8_proof I_9_proof L nz hev L11 u hu hu13 (r3 σ) (r3_symm sσ) (xr ▸ hx)
  have df := FH.HX.Pm.mass_avg' (c := T2 σ 0) hc h3 (fun q => pinf q ≤ u) (fun i q => by show pinf _ ≤ u ↔ _; rw [pinf_sqi])
  have c0 : |1/2 - (T2 σ 0 0).re| ≤ 1/2 := by
    have a : 0 ≤ (T2 σ 0 0).re := ex_sq_nn sσ (bS L 0)
    have b : (T2 σ 0 0).re ≤ 1 := (Complex.re_le_norm _).trans ((FH.HX.Pm.ex_le sσ _).trans ((opN_mul _ _).trans (mul_le_one₀ ((opN_star_le _).trans (bS_le 0)) (opN_nonneg _) (bS_le 0))))
    rw [abs_le]; constructor <;> linarith
  have cd : (wS (fun q : HI.Site L => pinf q ≤ u) 0).re ≤ 1/10^11 + 2 * u^2 := by
    rw [FH.HX.Pm.wS_c, inv_mul_le_iff₀ N0]
    have a := FH.HX.Pm.card_disk (L := L) hu
    have b : (Finset.univ.filter fun q : HI.Site L => pinf q ≤ u) ⊆ {0} ∪ (Finset.univ.filter fun q : HI.Site L => 0 < pinf q ∧ pinf q ≤ u) := fun q hq => by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hq ⊢
      rcases (FH.HX.Pm.pinf0 q).eq_or_lt with h | h
      · exact Or.inl ((pinf_eq_zero q).mp h.symm)
      · exact Or.inr ⟨h, hq⟩
    have c : ((Finset.univ.filter fun q : HI.Site L => pinf q ≤ u).card : ℝ) ≤ 1 + ((Finset.univ.filter fun q : HI.Site L => 0 < pinf q ∧ pinf q ≤ u).card : ℝ) := by
      have := (Finset.card_le_card b).trans (Finset.card_union_le _ _); rw [Finset.card_singleton] at this; exact_mod_cast this
    have d : 1 ≤ Nn L * (1/10^11) := by
      rw [mul_one_div, le_div_iff₀ (by norm_num)]; linarith
    linarith
  have w0 : 0 ≤ (wS (fun q : HI.Site L => pinf q ≤ u) 0).re := by rw [FH.HX.Pm.wS_c]; positivity
  have fin : mDisk (bS L) (r3 σ) u - mDisk (bS L) σ u ≤ (1/10^11 + 2 * u^2) * (1/2) := by
    unfold mDisk; rw [df]; exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans c0) w0).trans (mul_le_mul_of_nonneg_right cd (by norm_num))
  have u2 : u^2 ≤ 1e-13 := by nlinarith
  norm_num at fin se ⊢; norm_num at u2; linarith
variable {D : Local} (hD : D.Good)
include hD
/-- (H1) at `h = N^{-3/4}` gives both signs -/
lemma Hz_of {L : ℕ} [NeZero L] {ε μ β M CT : ℝ} (hβ : 0 < β) (hM : 0 < M) (hML : M^4 = L) (h : ∀ j, H1at D CT ε μ β (hN L) L j) : letI := sysF hD (L := L) ε μ; Hz L (Fock L) β M CT := by
  letI := sysF hD (L := L) ε μ
  have hNM : Nn L = M^8 := by unfold Nn; rw [← hML]; ring
  have hh : hN L = (M⁻¹)^6 := by
    unfold hN; rw [hNM, ← Real.rpow_natCast, ← Real.rpow_mul hM.le, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hM.le]; congr 1; norm_num
  have hH := Hmu_herm D L ε μ
  have hY : Herm (two (Hmu D L ε μ)) := two_herm hH
  have hJ : ∀ j, Herm (Jj D.bF j : Matrix (Fock L × Fock L) (Fock L × Fock L) ℂ) := fun j => Jj_herm _ j
  have main : ∀ j, pf β (two (Hmu D L ε μ) - ((hN L : ℝ):ℂ) • Jj D.bF j) ≤ Real.exp (β * (CT * (M⁻¹)^4)) * pf β (two (Hmu D L ε μ)) := fun j => by
    have a := h j; unfold H1at at a
    have p1 := pf_pos (hY.sub ((hJ j).rsmul (hN L))) β
    have p2 := pf_pos hY β
    rw [← pf_two hH, inv_mul_le_iff₀ hβ, Real.log_le_iff_le_exp (by positivity), div_le_iff₀ p2] at a
    refine a.trans (le_of_eq ?_); congr 3; rw [hh, hNM]; field_simp
  intro j x hx
  show pf β (two (Hmu D L ε μ) - (x:ℂ) • Jj D.bF j) ≤ Real.exp (β * (CT * (M⁻¹)^4)) * pf β (two (Hmu D L ε μ))
  rcases hx with e | e
  · rw [e, ← hh]; exact main j
  · have k := pf_even (N := Qop L) (q := fun s => qtot L s) rfl hH ((Hmu_cons hD L ε μ).commQ L).symm (b := D.bF) (sysF hD (L := L) ε μ).Nb j (hJ j) (hN L) β
    rw [e, ← hh, k]; exact main j
set_option maxHeartbeats 1600000 in
/-- the filled state of a filtered Gibbs state -/
lemma fillF {Ch e1 C0 v : ℝ} (hCh : 0 ≤ Ch) (H3 : H_3 D Ch e1) (u30 : 0 < v) {ε : ℝ} (e0 : 0 < ε) (el1 : ε ≤ e1) (a1 : ε ≤ v / (4 * (Ch + 1))) {L : ℕ} [nz : NeZero L] (hev : Even L) (L4 : 4 ≤ L) {μ : ℝ} (hμ1 : |μ| ≤ 1) (a2 : |μ| ≤ v / (4 * (Ch + 1)))
    (hL : (C0 + 12) * (Ch + 1) * 2 ≤ Nn L * v) {β : ℝ} (bN : Nn L ≤ β) {g : FOp L} (g1 : opN g ≤ 1) (gm : letI := sysF hD (L := L) ε μ; Mom (L := L) (0 : HI.Site L) g) (wp : ((Nn L)⁻¹)^4 ≤ dG β (Hmu D L ε μ) g) (t2 : EG β (Hmu D L ε μ) g / dG β (Hmu D L ε μ) g ≤ C0) :
    ∃ σ : SOp L, IsState σ ∧ TransInv σ ∧ exc σ ≤ v ∧ ∀ q, (ex σ ((bp (bS L) q)ᴴ * bp (bS L) q)).re = (dG β (Hmu D L ε μ) g)⁻¹ * dG β (Hmu D L ε μ) (bp D.bF q * g) := by
  letI := sysF hD (L := L) ε μ
  have N0 := Nn_pos (L := L)
  have N1 : 1 ≤ Nn L := by
    have : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
    unfold Nn; exact one_le_pow₀ this
  have hH : Herm (Hmu D L ε μ) := Hmu_herm D L ε μ
  have β0 : 0 < β := N0.trans_le bN
  set ρ := rG β (Hmu D L ε μ) with hρ
  have st : IsState ρ := rG_state hH β
  have x := exc_f hH N1 bN (log_fock L) g1 wp
  set p := dG β (Hmu D L ε μ) g with hp
  have p0 : 0 < p := lt_of_lt_of_le (by positivity) wp
  have pe : ∀ X : FOp L, dG β (Hmu D L ε μ) X = (ex ρ (Xᴴ * X)).re := fun X => by unfold dG; rw [gib_rG]
  have p0' : 0 < (ex ρ (gᴴ * g)).re := by rw [← pe]; exact p0
  have sσ0 := st_conj st g p0'
  rw [← hρ] at x
  set σ0 : FOp L := (((ex ρ (gᴴ * g)).re)⁻¹ : ℂ) • (g * ρ * gᴴ) with hσ0
  have eσ0 : ∀ X : FOp L, (ex σ0 (Xᴴ * X)).re = p⁻¹ * dG β (Hmu D L ε μ) (X * g) := fun X => by
    rw [hσ0, ex_smull, ← Complex.ofReal_inv, Complex.re_ofReal_mul, ← pe, pe (X * g)]; congr 2
    unfold ex; rw [conjTranspose_mul, show g * ρ * gᴴ * (Xᴴ * X) = g * (ρ * (gᴴ * (Xᴴ * X))) by simp only [mul_assoc], trace_mul_comm]; congr 1; simp only [mul_assoc]
  have mσ : Mom (L := L) (0 : HI.Site L) σ0 := by
    have := ((gm.mul (rG_mom β)).mul gm.star).smul (((ex ρ (gᴴ * g)).re)⁻¹ : ℂ)
    rw [neg_zero, add_zero, add_zero] at this; exact this
  obtain ⟨sσ, -, -, -, i5, -⟩ := I_2_proof hD L nz hev σ0 sσ0
  set σ : SOp L := fill D σ0 with hσ
  have eσ : ∀ q, (ex σ ((bp (bS L) q)ᴴ * bp (bS L) q)).re = p⁻¹ * dG β (Hmu D L ε μ) (bp D.bF q * g) := fun q => by rw [i5 q, eσ0]
  have tσ : TransInv σ := fun a => by
    have k : FH.HR.TT (-(-a)) * σ0 * (FH.HR.TT (-(-a)))ᴴ = σ0 := mom0_iff.mp mσ (-a)
    rw [neg_neg] at k
    have z := fill_cov hD (ω := σ0) (FH.HR.TT_im a) k
    exact z
  have hx : exc σ ≤ v := by
    have h := ((H3 ε e0 (el1) L nz hev L4 μ (hμ1)).1 σ0 sσ0).2.1
    have x' : excess (Hmu D L ε μ) σ0 / Nn L ≤ v / (2 * (Ch + 1)) := by
      rw [div_le_iff₀ N0]; refine (x.trans (add_le_add_right t2 12)).trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    have e : ε + |μ| + excess (Hmu D L ε μ) σ0 / Nn L ≤ v / (Ch + 1) := by
      have : v / (Ch + 1) = v / (4 * (Ch + 1)) + v / (4 * (Ch + 1)) + v / (2 * (Ch + 1)) := seed_num2 hCh
      linarith
    have r : exc σ = (Nn L)⁻¹ * ((ex (fill D σ0) (HX L)).re - EX L) := by unfold exc; rw [div_eq_inv_mul]
    rw [r]; exact seed_num hCh u30.le (h.trans (mul_le_mul_of_nonneg_left e hCh))
  exact ⟨σ, sσ, tσ, hx, eσ⟩
omit hD in
/-- arithmetic of the seed -/
lemma seed_fin {L : ℕ} [NeZero L] {σ : SOp L} {u p Kc : ℝ} (hu : 0 < u) (huK : 4 * Kc * Real.sqrt u ≤ 0.0003) (p0 : 0 < p) (dl : 0.0304 ≤ mDisk (bS L) σ u) {A : HI.Site L → ℝ}
    (eσ : ∀ q, (ex σ ((bp (bS L) q)ᴴ * bp (bS L) q)).re = p⁻¹ * A q) (ms : ∑ q ∈ Finset.univ.filter (fun q : HI.Site L => 0 < pinf q ∧ pinf q ≤ u), A q ≤ 4 * Kc * Real.sqrt u * p) : 0.0301 * p ≤ A 0 := by
  have split : mDisk (bS L) σ u = p⁻¹ * A 0 + p⁻¹ * ∑ q ∈ Finset.univ.filter (fun q : HI.Site L => 0 < pinf q ∧ pinf q ≤ u), A q := by
    unfold mDisk massD; simp only [eσ]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : HI.Site L)), if_pos (by rw [(pinf_eq_zero (0 : HI.Site L)).mpr rfl]; exact hu.le), ← Finset.sum_filter, Finset.mul_sum]
    congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    rw [and_congr_left_iff]; intro _; rw [(FH.HX.Pm.pinf0 q).lt_iff_ne, ne_eq, ne_eq, not_iff_not, eq_comm (a := (0:ℝ)), pinf_eq_zero]
  have ms' : p⁻¹ * ∑ q ∈ Finset.univ.filter (fun q : HI.Site L => 0 < pinf q ∧ pinf q ≤ u), A q ≤ 0.0003 := by
    rw [inv_mul_le_iff₀ p0]; have := mul_le_mul_of_nonneg_right huK p0.le; linarith
  have : 0.0301 ≤ p⁻¹ * A 0 := by rw [split] at dl; norm_num at dl ms' ⊢; linarith
  rw [le_inv_mul_iff₀ p0] at this; linarith
set_option maxHeartbeats 3200000 in
/-- **the seed in a filtered Gibbs state of `Hmu`** -/
theorem seedF {C0 : ℝ} (hC : 1 ≤ C0) : ∃ μ1 ε1 : ℝ, 0 < μ1 ∧ μ1 ≤ 1 ∧ 0 < ε1 ∧ ε1 ≤ 1 ∧ ∃ L1 : ℕ, ∀ ε, 0 < ε → ε ≤ ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ (β μ M : ℝ) (g : FOp L) (J : HI.Site L → ℝ),
    |μ| ≤ μ1 → (letI := sysF hD (L := L) ε μ; Wd C0 β M g J) → 0.0301 * dG β (Hmu D L ε μ) g ≤ dG β (Hmu D L ε μ) (bp D.bF 0 * g) := by
  have K4 := KW_nn C0
  obtain ⟨Ch, e1, hCh, he1, he1', H3⟩ := H_3_proof hD
  obtain ⟨u, hu, hu13, huK⟩ : ∃ u : ℝ, 0 < u ∧ u ≤ 1e-13 ∧ 4 * KW C0 * Real.sqrt u ≤ 0.0003 := by
    have K0 : 0 < KW C0 := by linarith
    refine ⟨(1e-7 / KW C0)^2, by positivity, ?_, ?_⟩
    · rw [div_pow]; have : 1 ≤ KW C0 ^2 := by nlinarith
      exact (div_le_self (by norm_num) this).trans (by norm_num)
    · rw [Real.sqrt_sq (by positivity)]; field_simp; norm_num
  have u30 : 0 < u^3 := by positivity
  have Cp : 0 < Ch + 1 := by linarith
  obtain ⟨n1, hn1⟩ := exists_nat_ge ((C0 + 12) * (Ch + 1) * 2 / u^3)
  have q0 : 0 < u^3 / (4 * (Ch + 1)) := by positivity
  refine ⟨min 1 (u^3 / (4 * (Ch + 1))), min e1 (u^3 / (4 * (Ch + 1))), lt_min one_pos q0, min_le_left _ _, lt_min he1 q0, (min_le_left _ _).trans he1', 10^11 + n1, fun ε e0 el L nz hev hL β μ M g J hμ w => ?_⟩
  letI := sysF hD (L := L) ε μ
  have L11 : 10^11 ≤ L := by omega
  have LR : (10:ℝ)^11 ≤ L := by exact_mod_cast L11
  have L4 : 4 ≤ L := by omega
  have Ln : (n1:ℝ) ≤ L := by exact_mod_cast (by omega : n1 ≤ L)
  have LN : (L:ℝ) ≤ Nn L := by unfold Nn; nlinarith
  have N0 := Nn_pos (L := L)
  have N1 : 1 ≤ Nn L := by linarith
  have hH : Herm (Hmu D L ε μ) := Hmu_herm D L ε μ
  have bN : Nn L ≤ β := w.bN
  have β0 : 0 < β := N0.trans_le bN
  have p0 : 0 < dG β (Hmu D L ε μ) g := lt_of_lt_of_le (by positivity) w.hp
  have t2 : EG β (Hmu D L ε μ) g / dG β (Hmu D L ε μ) g ≤ C0 := by
    rw [div_le_iff₀ p0]
    have M1 : 1 ≤ M := by
      by_contra h; push_neg at h
      have := pow_lt_one₀ w.M0.le h (show 4 ≠ 0 by norm_num); rw [w.ML] at this; linarith
    have : (M⁻¹)^7 ≤ 1 := pow_le_one₀ (inv_pos.mpr w.M0).le (inv_le_one_of_one_le₀ M1)
    have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (show 0 ≤ C0 by linarith)) p0.le
    have wE : EG β (Hmu D L ε μ) g ≤ dG β (Hmu D L ε μ) g * (C0 * (M⁻¹)^7) := w.hE
    linarith
  obtain ⟨σ, sσ, tσ, hx, eσ⟩ := fillF hD (C0 := C0) hCh H3 u30 e0 (el.trans (min_le_left _ _)) (el.trans (min_le_right _ _)) hev L4 (hμ.trans (min_le_left _ _)) (hμ.trans (min_le_right _ _))
    (by have := (div_le_iff₀ u30).mp (hn1.trans (Ln.trans LN)); linarith) bN w.g1 w.gm w.hp t2
  have ms0 := mode_sum w hu (hu13.trans (by norm_num))
  exact seed_fin hu huK p0 (disk_low hev L11 hu hu13 sσ tσ hx) (A := fun q => dG β (Hmu D L ε μ) (bp D.bF q * g)) eσ ms0
end FH.HX.Pe
#print axioms FH.HX.Pe.Hz_of
#print axioms FH.HX.Pe.seedF
