/-
FH.HX_H20: `Start_pure` (first half of the proof of Lemma H.20) from Proposition H.15 for the pure model; Lemma H.20 and Theorem H.21 from the named inputs;
Theorem 0.1 with the inputs of Part H named one step earlier: H.1, H.14, H.15, H.16 (and H.15 for `H_X`) in place of `HInput` (`Theorem_0_1_from_v4`).
-/
import FH.HX_H19
import FH.H_Slope
import FH.HX_All3

open Matrix Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

section F
variable {L : ℕ} [NeZero L]
/-- bit reversal of a vector -/
def flv (v : Vec (Spin L)) : Vec (Spin L) := WithLp.toLp 2 fun s => v (fE s)
lemma act_flv (A : SOp L) (v : Vec (Spin L)) : act A (flv v) = flv (act (A.submatrix fE.symm fE.symm) v) := by
  ext s; rw [act_apply]; show ∑ t, A s t * v (fE t) = act (A.submatrix fE.symm fE.symm) v (fE s)
  rw [act_apply, ← Equiv.sum_comp fE]; exact Finset.sum_congr rfl fun t _ => by rw [submatrix_apply, Equiv.symm_apply_apply]; show A s (fE t) * v (fE (fE t)) = A s (fE.symm t) * v t; rw [show fE (fE t) = t from fE.symm_apply_apply t]; rfl
lemma inner_flv (v w : Vec (Spin L)) : (inner ℂ (flv v) (flv w) : ℂ) = inner ℂ v w := by
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Equiv.sum_comp fE fun s => (inner ℂ (v s) (w s) : ℂ)]; rfl
lemma norm_flv (v : Vec (Spin L)) : ‖flv v‖ = ‖v‖ := by
  have := inner_flv v v; rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast this)
lemma ev_flv (v : Vec (Spin L)) (A : SOp L) : ev (flv v) A = ev v (A.submatrix fE.symm fE.symm) := by unfold ev; rw [act_flv, inner_flv]
lemma sbm (A B : SOp L) : (A * B).submatrix fE.symm fE.symm = A.submatrix fE.symm fE.symm * B.submatrix fE.symm fE.symm := (submatrix_mul_equiv A B _ _ _).symm
lemma sbs (A : SOp L) : (Aᴴ).submatrix fE.symm fE.symm = (A.submatrix fE.symm fE.symm)ᴴ := rfl
lemma sbS (x : Site L) : (bS L x)ᴴ.submatrix fE.symm fE.symm = bS L x := by rw [sbs, bS_fE, conjTranspose_conjTranspose]
lemma sbsum {ι : Type*} (s : Finset ι) (F : ι → SOp L) : (∑ i ∈ s, F i).submatrix fE.symm fE.symm = ∑ i ∈ s, (F i).submatrix fE.symm fE.symm := by
  ext a b; simp only [submatrix_apply, Matrix.sum_apply]
lemma HX_fl (hL : 2 ≤ L) : (HX L).submatrix fE.symm fE.symm = HX L := by
  unfold HX Exch
  have : (-((1/2:ℂ) • ∑ e : Link L, ((bS L e.fst)ᴴ * bS L e.snd + (bS L e.snd)ᴴ * bS L e.fst))).submatrix fE.symm fE.symm = -((1/2:ℂ) • (∑ e : Link L, ((bS L e.fst)ᴴ * bS L e.snd + (bS L e.snd)ᴴ * bS L e.fst)).submatrix fE.symm fE.symm) := rfl
  rw [this, sbsum]; congr 2; refine Finset.sum_congr rfl fun e _ => ?_
  have a : ∀ x y : Site L, x ≠ y → ((bS L x)ᴴ * bS L y).submatrix fE.symm fE.symm = (bS L y)ᴴ * bS L x := fun x y h => by
    rw [sbm, sbS, bS_fE]; unfold bS; rw [emb_star]; exact emb_comm h _ _
  show ((bS L e.fst)ᴴ * bS L e.snd).submatrix fE.symm fE.symm + ((bS L e.snd)ᴴ * bS L e.fst).submatrix fE.symm fE.symm = _
  have h : e.fst ≠ e.snd := by
    intro h; have h0 : e1 L e.2 = 0 := by simpa [Link.fst, Link.snd] using h
    haveI : Fact (1 < L) := ⟨by omega⟩
    cases h2 : e.2 <;> rw [h2] at h0 <;> simp [e1] at h0
  rw [a _ _ h, a _ _ (Ne.symm h), add_comm]
end F

section P
variable {D : Local} (hD : D.Good)
include hD
/-- `‖B†w‖² ≥ ‖Bw‖² - 1/N` -/
lemma bbs {L : ℕ} [NeZero L] (hN1 : 1 ≤ Nn L) {w : Vec (Spin L)} (h1 : ‖w‖ = 1) : (ev w ((bp (bS L) 0)ᴴ * bp (bS L) 0)).re - (Nn L)⁻¹ ≤ (ev w (bp (bS L) 0 * (bp (bS L) 0)ᴴ)).re := by
  have p := pol hD (L := L) hN1
  have iB := itw_B hD (L := L)
  have e1 : ev w ((bp (bS L) 0)ᴴ * bp (bS L) 0) = ev (lft D w) ((bp D.bF 0)ᴴ * bp D.bF 0) := by
    have a : ∀ {n : Type} [Fintype n] [DecidableEq n] (T : Matrix n n ℂ) (v : Vec n), ev v (Tᴴ * T) = ((‖act T v‖^2 : ℝ):ℂ) := fun T v => by
      unfold ev; rw [act_mul, ← inner_act, conjTranspose_conjTranspose, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [a, a, iB.1, lft_norm hD]
  have e2 : ev w (bp (bS L) 0 * (bp (bS L) 0)ᴴ) = ev (lft D w) (bp D.bF 0 * (bp D.bF 0)ᴴ) := by
    have a : ∀ {n : Type} [Fintype n] [DecidableEq n] (T : Matrix n n ℂ) (v : Vec n), ev v (T * Tᴴ) = ((‖act Tᴴ v‖^2 : ℝ):ℂ) := fun T v => by
      unfold ev; rw [act_mul, ← inner_act, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [a, a, iB.2, lft_norm hD]
  rw [e1, e2, p.bb]
  set Z := ((Nn L)⁻¹ : ℂ) • ∑ x : Site L, zz D x
  have n1 : ‖lft D w‖ = 1 := by rw [lft_norm hD]; exact h1
  have e3 : (ev (lft D w) ((bp D.bF 0)ᴴ * bp D.bF 0 + (((Nn L)⁻¹ : ℝ):ℂ) • Z)).re = (ev (lft D w) ((bp D.bF 0)ᴴ * bp D.bF 0)).re + (Nn L)⁻¹ * (ev (lft D w) Z).re := by
    unfold ev; rw [act_add, act_smul, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
  have e4 : |(ev (lft D w) Z).re| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [n1, one_mul]; refine (norm_act_le _ _).trans ?_; rw [n1, mul_one]; exact p.oZ
  rw [e3]; have := (abs_le.mp e4).1; have := p.k0; nlinarith
omit hD in
lemma jpure {L : ℕ} [NeZero L] : ∃ (k : ℕ) (χ : Fin k → Vec (Spin L)), Orthonormal ℂ χ ∧ (∀ v, v ∈ Submodule.span ℂ (Set.range χ)) ∧
    ∀ i, (∃ z : ℂ, act (HX L) (χ i) = z • χ i) ∧ ∃ k0 : ℤ, ∀ s, χ i s ≠ 0 → (occ s : ℤ) = k0 := by
  set N0 : SOp L := diagonal fun s => (occ s : ℂ) with hN0
  have hc : HX L * N0 = N0 * HX L := by
    have b : ∀ x y : Site L, CD (fun s : Spin L => (occ s : ℂ)) ((bS L x)ᴴ * bS L y) := fun x y => CD.of_entry fun s s' h => by
      rw [mul_apply] at h; obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have h1 := left_ne_zero_of_mul hu; rw [conjTranspose_apply] at h1
      rw [bS_occ (star_ne_zero.mp h1), bS_occ (right_ne_zero_of_mul hu)]
    exact ((CD.sum _ fun e _ => (b _ _).add (b _ _)).smul _).neg
  have s1 : N0ᴴ = N0 := by rw [hN0, diagonal_conjTranspose]; congr 1; funext s; simp
  have cf : CF ({HX L, N0} : Set (SOp L)) := by
    constructor
    · rintro A (rfl | rfl) B (rfl | rfl)
      · rfl
      · exact hc
      · exact hc.symm
      · rfl
    · rintro A (rfl | rfl)
      · exact Or.inl HX_h
      · exact Or.inr s1
  obtain ⟨k, χ, ho, hχ, hs⟩ := joint_basis cf ⊤ fun A _ v _ => Submodule.mem_top
  refine ⟨k, χ, ho, fun v => by rw [← hs]; exact Submodule.mem_top, fun i => ⟨(hχ i).2 _ (Or.inl rfl), ?_⟩⟩
  obtain ⟨z, hz⟩ := (hχ i).2 _ (Or.inr rfl)
  have dg : ∀ s, χ i s ≠ 0 → (occ s : ℂ) = z := fun s hs => by
    have := congrArg (fun v : Vec (Spin L) => v s) hz
    simp only [act_apply, PiLp.smul_apply, smul_eq_mul, hN0] at this
    rw [Finset.sum_eq_single s (fun b _ hb => by rw [diagonal_apply_ne _ (Ne.symm hb), zero_mul]) (by simp), diagonal_apply_eq] at this
    exact mul_right_cancel₀ hs this
  have ne : ∃ s, χ i s ≠ 0 := by
    by_contra h; push_neg at h
    have : χ i = 0 := by ext s; exact h s
    have n1 := ho.1 i; rw [this, norm_zero] at n1; exact zero_ne_one n1
  obtain ⟨s0, h0⟩ := ne
  exact ⟨occ s0, fun s hs => by have := (dg s hs).trans (dg s0 h0).symm; exact_mod_cast this⟩
/-- operator norm of the pure `B` -/
lemma oBp {L : ℕ} [NeZero L] : opN (bp (bS L) 0) ≤ 1 := by
  refine opN_le zero_le_one fun v => ?_
  rw [← lft_norm hD, ← (itw_B hD).1, one_mul, ← lft_norm hD v]
  exact (norm_act_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ((inst hD).le _ (inst hD).b))
set_option maxHeartbeats 1000000 in
theorem start_pure {K : ℝ} {L1 : ℕ} (h15 : H_15_pure K L1) : ∃ L0, Start_pure (mOrd / 16) 10 L0 := by
  refine ⟨L1 + 800, fun L nz hev hL up => ?_⟩
  have hN := Nn_pos (L := L)
  have hN1 := N1 (L := L) (by omega)
  have Lr : (800:ℝ) ≤ L := by exact_mod_cast (by omega : 800 ≤ L)
  have NL : (800:ℝ) ≤ Nn L := by unfold Nn; nlinarith
  set β := (Nn L)^3 with hβ
  have βp : 0 < β := by positivity
  have f15 := (h15 L nz hev (by omega) β (by rw [hβ]; calc Nn L = Nn L * 1 := by ring
                                               _ ≤ Nn L * (Nn L)^2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hN1) hN.le
                                               _ = _ := by ring) (pow_le_pow_right₀ hN1 (by norm_num))).1
  have hH := HX_h (L := L)
  have f3 := gib_exc hH βp
  have card : Real.log (Fintype.card (Spin L)) ≤ Nn L := by
    have : (Fintype.card (Spin L) : ℝ) = 2 ^ (L^2) := by
      rw [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_bool]; push_cast; ring_nf
    rw [this, Real.log_pow]
    have a := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    have e : ((L^2 : ℕ) : ℝ) = Nn L := by unfold Nn; push_cast; rfl
    rw [e]; nlinarith
  have f3' : (gib β (HX L) (HX L)).re - gs (HX L) ≤ 1 / (Nn L)^2 := by
    refine f3.trans ((div_le_div_of_nonneg_right card βp.le).trans (le_of_eq ?_)); rw [hβ]; field_simp
  set al := (Nn L)^2 / 10 with hal
  have alp : 0 < al := by positivity
  set T := (al:ℂ) • (HX L + (-(EX L:ℂ)) • 1) + ((2:ℝ):ℂ) • lowP (bp (bS L) 0) with hT
  have GT : (gib β (HX L) T).re < 1 := by
    rw [hT, gib_add, gib_smul, gib_smul, gib_add, gib_smul, gib_one hH, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re, mul_one, Complex.neg_re, Complex.ofReal_re]
    have a1 : al * ((gib β (HX L) (HX L)).re + -EX L) ≤ 1/10 := by
      refine (mul_le_mul_of_nonneg_left (show _ ≤ 1 / (Nn L)^2 from f3') alp.le).trans (le_of_eq ?_); rw [hal]; field_simp
    have a2 : (gib β (HX L) (lowP (bp (bS L) 0))).re ≤ 1/20 := by
      refine le_trans f15 ?_
      rw [inv_eq_one_div]; refine one_div_le_one_div_of_le (by norm_num) ?_
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) NL 4); norm_num
    linarith
  obtain ⟨k, χ, ho, hs, hχ⟩ := jpure (L := L)
  obtain ⟨i, E, hE, hlt⟩ := pick hH ho hs (fun i => (hχ i).1) β GT
  obtain ⟨k0, hk⟩ := (hχ i).2
  have v1 := ho.1 i
  set v := χ i
  have eE : (ev v (HX L)).re = E := by unfold ev; rw [hE, inner_smul_right, inner_self_eq_norm_sq_to_K, v1]; simp
  have E4 := low_nn (bp (bS L) 0) v
  have ge : 0 ≤ E - EX L := by have := gs_le (HX L) v v1; rw [eE] at this; exact sub_nonneg.mpr this
  have eT : (ev v T).re = al * (E - EX L) + 2 * (ev v (lowP (bp (bS L) 0))).re := by
    rw [hT, ← eE]; unfold ev
    rw [act_add, act_smul, act_add, act_smul, act_smul, act_one, inner_add_right, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, v1, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have z : (-(EX L:ℂ) * (((1:ℝ):ℂ))^2).re = -EX L := by simp
    rw [Complex.add_re]
    first | rw [z, ← sub_eq_add_neg] | (erw [z]; rw [← sub_eq_add_neg])
  rw [eT] at hlt
  have r1 : 0 ≤ al * (E - EX L) := mul_nonneg alp.le ge
  have ex : E - EX L ≤ 10 / (Nn L)^2 := by
    rw [le_div_iff₀ (by positivity)]
    have : al * (E - EX L) < 1 := by linarith
    rw [hal] at this; linarith
  have hP := low_P (oBp hD) v1 (by linarith : (ev v (lowP (bp (bS L) 0))).re ≤ 1/2)
  have ki : (Nn L)⁻¹ ≤ mOrd / 16 := by
    unfold mOrd; rw [inv_le_comm₀ hN (by norm_num)]; norm_num; linarith
  have mp : (0:ℝ) < mOrd := by unfold mOrd; norm_num
  by_cases hside : if up then Nn L / 2 ≤ (k0:ℝ) else (k0:ℝ) ≤ Nn L / 2
  · exact ⟨v, E, k0, v1, hE, hk, ge, ex, by show _ ≤ (ev v ((bp (bS L) 0)ᴴ * bp (bS L) 0)).re; linarith, hside⟩
  · refine ⟨flv v, E, (L:ℤ)^2 - k0, by rw [norm_flv]; exact v1, ?_, ?_, ge, ex, ?_, ?_⟩
    · rw [act_flv, HX_fl (by omega), hE]; rfl
    · intro s hs
      have a := hk (fE s) hs; have b := occ_flip s
      have c : Fintype.card (Site L) = L^2 := by rw [Fintype.card_prod, ZMod.card]; ring
      rw [c] at b
      have b' : (occ (flipS s) : ℤ) + occ s = (L:ℤ)^2 := by exact_mod_cast b
      have a' : (occ (flipS s) : ℤ) = k0 := a
      linarith
    · show _ ≤ (ev (flv v) ((bp (bS L) 0)ᴴ * bp (bS L) 0)).re
      have Bf : (bp (bS L) 0).submatrix fE.symm fE.symm = (bp (bS L) 0)ᴴ := by
        have e : ∀ x : Site L, conj (chi 0 x) = 1 := fun x => by rw [chi_symm, chi_zero, map_one]
        unfold bp; simp only [e, one_smul]
        rw [conjTranspose_smul, conjTranspose_sum]
        have : (((Nn L)⁻¹ : ℂ) • ∑ x, bS L x).submatrix fE.symm fE.symm = ((Nn L)⁻¹ : ℂ) • (∑ x, bS L x).submatrix fE.symm fE.symm := rfl
        rw [this, sbsum]; congr 1
        · rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
        · exact Finset.sum_congr rfl fun x _ => bS_fE x
      rw [ev_flv, sbm, sbs, Bf, conjTranspose_conjTranspose]
      have := bbs hD hN1 v1; linarith
    · have e : (((L:ℤ)^2 - k0 : ℤ) : ℝ) = Nn L - k0 := by unfold Nn; push_cast; ring
      cases up
      · simp only [Bool.false_eq_true, if_false, not_le] at hside ⊢; rw [e]; linarith
      · simp only [if_true, not_le] at hside ⊢; rw [e]; linarith
/-- **Lemma H.20** from Proposition H.15 for `H_X` -/
theorem H_20_proof {K : ℝ} {L1 : ℕ} (h15 : H_15_pure K L1) : ∃ c2 C L2, 0 ≤ C ∧ H_20 c2 C L2 := by
  obtain ⟨L0, hs⟩ := start_pure hD h15
  obtain ⟨C, cm, hC, h18⟩ := H_18_pure_proof hD (mOrd/16) (by unfold mOrd; norm_num) 10
  obtain ⟨c2, L2, h⟩ := H_20_of hC ⟨by norm_num, le_rfl⟩ h18 hs
  exact ⟨c2, _, L2, by positivity, h⟩

/-- the inputs of Part H for one `D`: Theorems H.1, H.14, H.16 and Proposition H.15 on one window of slopes -/
def LeftH4 (D : Local) : Prop := ∃ (CT CT3 K μs ε1 c Cβ : ℝ) (L1 : ℕ), 0 ≤ CT ∧ 0 < μs ∧ μs ≤ 1 ∧ 0 < ε1 ∧ 0 < c ∧ c < Cβ ∧
  H_1 D CT μs ε1 c Cβ L1 ∧ H_14 D μs ε1 ∧ H_15 D CT K μs ε1 L1 ∧ H_16 D CT3 μs ε1 c Cβ L1
/-- **Theorem H.21** and the inputs of Part I -/
theorem leftH_of {K : ℝ} {L0 : ℕ} (hp : H_15_pure K L0) (h : LeftH4 D) : LeftH D := by
  obtain ⟨CT, CT3, K', μs, ε1, c, Cβ, L1, a1, a2, a3, a4, a5, a6, h1, h14, h15, h16⟩ := h
  obtain ⟨C19, ε19, L19, b1, b2, h19⟩ := H_19_of hD a3 a5 a4 a4 a4 a4 h1 h14 h15 h16
  obtain ⟨c2, C20, L20, d1, h20⟩ := H_20_proof hD hp
  obtain ⟨C3, ε3, f1, f2, -, h3⟩ := H_3_proof hD
  obtain ⟨ε18, g1, h18⟩ := H_18_proof hD
  obtain ⟨C18, cm, g2, h18⟩ := h18 (mOrd/8) (by unfold mOrd; norm_num) (C19 / c)
  have h3' : H_3 D (C3 + 1) ε3 := fun ε h0 hl L nz hev hL4 μ hμ => by
    obtain ⟨x1, x2, x3⟩ := h3 ε h0 hl L nz hev hL4 μ hμ
    have hN := Nn_pos (L := L)
    refine ⟨fun σ st => ?_, x2.trans ?_, fun β hβ => (x3 β hβ).trans ?_⟩
    · obtain ⟨y1, y2, y3⟩ := x1 σ st
      have ex0 : 0 ≤ excess (Hmu D L ε μ) σ := sub_nonneg.mpr (ex_ge_gs st _)
      have q : 0 ≤ excess (Hmu D L ε μ) σ / Nn L := div_nonneg ex0 hN.le
      refine ⟨y1.trans ?_, y2.trans ?_, y3⟩
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by linarith)
      · exact mul_le_mul_of_nonneg_right (by linarith) (by have := abs_nonneg μ; linarith)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h0.le) hN.le
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hN.le) hβ.le
  have hc2 := h20.1
  obtain ⟨L3, h21⟩ := H_21_of D (conserve hD) a5 ⟨a2, a3⟩ ⟨by linarith, g2, b1, d1⟩ le_rfl h3' h18 h19 h20
  have hI := HInput_of D hD.τpos a5 a6 a3 h1 h21
  exact ⟨CT, c, Cβ, _, _, a1, a5, by positivity, lt_min a4 (lt_min g1 (lt_min (by positivity) (lt_min f2 (by positivity)))), hI⟩
end P

/-- **Theorem 0.1** from Lemma A.1, Proposition H.15 for `H_X`, and Theorems H.1, H.14, H.16 and Proposition H.15 for `H_μ`. -/
theorem Theorem_0_1_from_v4 (hA1 : ∀ r, FH.A.IsRoot r → ∃ D : Local, D.Good ∧ D.r = r) (hp : ∃ K L0, H_15_pure K L0) (h : ∀ D : Local, D.Good → LeftH4 D) : FH.A.Theorem_0_1 := by
  obtain ⟨K, L0, hp⟩ := hp
  exact Theorem_0_1_from_v3 hA1 fun D hD => leftH_of hD hp (h D hD)
#print axioms H_20_proof
#print axioms Theorem_0_1_from_v4
end FH.HX
