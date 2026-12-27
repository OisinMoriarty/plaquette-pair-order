/-
FH.HX_SE: **Part H at an anchor** (`PartHat`, the field `partH` of FH.U_All) from the operator link `TieS` and Theorems H.1, H.14, H.16 and Proposition H.15.
Corollary H.22(b) and Lemma H.19 are not assumed: they are proved at one point in FH.HX_SB. `H14w, H15w, H16w` are the statements H_14, H_15, H_16 with the hypotheses
"Theorem G.10 at circumference `L`" and "prefix of Theorem C.11" at the slope in question, in the form of `H1hypU`, and only for `β ∈ [N, 2N]`.
-/
import FH.HX_SB
import FH.HX_SC
import FH.U_All

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

/-! ## Transport of the three statements -/
section psd
variable {n : Type} [Fintype n] [DecidableEq n]
lemma gib_sq {H : Matrix n n ℂ} (hH : Herm H) (β : ℝ) (C : Matrix n n ℂ) : 0 ≤ (HI.gib β H (Cᴴ * C)).re := by
  set G := HI.fcal H fun x => ((Real.exp (-β * x / 2) : ℝ) : ℂ) with hG
  have g1 : Gᴴ = G := by
    rw [hG, fcal_def hH, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]; congr 2
    exact herm_diag _
  have g2 : gexp β H = G * G := by
    rw [hG, fcal_mul hH]; unfold gexp; congr 1; funext x; rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have e : (gexp β H * (Cᴴ * C)).trace = ((∑ i, ∑ j, ‖(C * G) i j‖^2 : ℝ) : ℂ) := by
    have : (gexp β H * (Cᴴ * C)).trace = ((C * G) * (C * G)ᴴ).trace := by
      rw [g2, conjTranspose_mul, g1, show G * G * (Cᴴ * C) = (G * G * Cᴴ) * C by simp only [mul_assoc], trace_mul_comm]; simp only [mul_assoc]
    rw [this, Matrix.trace]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  unfold HI.gib; rw [e, ← Complex.ofReal_div, Complex.ofReal_re]
  have pp : 0 ≤ pf β H := by
    have e2 : (gexp β H).trace = ((∑ i, ∑ j, ‖G i j‖^2 : ℝ) : ℂ) := by
      have : gexp β H = G * Gᴴ := by rw [g1, g2]
      rw [this, Matrix.trace]; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [diag_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    unfold pf; rw [e2, Complex.ofReal_re]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) pp
lemma act_eq_zero {A : Matrix n n ℂ} (h : ∀ v : Vec n, act A v = 0) : A = 0 := by
  ext i j; have := congrArg (fun v : Vec n => v i) (h (EuclideanSpace.single j 1))
  simp only [] at this; rw [act_apply] at this; simpa using this
/-- a projection that commutes with `diag(q²)` and has `q² ≥ k²` on its range is below the indicator of `|q| ≥ k` -/
lemma proj_ind {H E : Matrix n n ℂ} (hH : Herm H) (β : ℝ) (q : n → ℝ) {k : ℝ} (hk : 0 ≤ k) (e1 : Eᴴ = E) (e2 : E * E = E)
    (e3 : E * diagonal (fun s => ((q s * q s : ℝ) : ℂ)) = diagonal (fun s => ((q s * q s : ℝ) : ℂ)) * E)
    (e4 : ∀ v : Vec n, act E v = v → k^2 * ‖v‖^2 ≤ (ev v (diagonal fun s => ((q s * q s : ℝ) : ℂ))).re) :
    (HI.gib β H E).re ≤ (HI.gib β H (diagonal fun s => if k ≤ |q s| then 1 else 0)).re := by
  set Θ : Matrix n n ℂ := diagonal fun s => if k ≤ |q s| then 1 else 0 with hΘ
  have t1 : Θᴴ = Θ := by rw [hΘ, diagonal_conjTranspose]; congr 1; funext s; simp only [Pi.star_apply]; split_ifs <;> simp
  have t2 : Θ * Θ = Θ := by rw [hΘ, diagonal_mul_diagonal]; congr 1; funext s; split_ifs <;> simp
  have ent : ∀ i j, E i j ≠ 0 → q i * q i = q j * q j := fun i j h => by
    have := congrFun (congrFun e3 i) j
    rw [mul_diagonal, diagonal_mul, mul_comm] at this
    exact (Complex.ofReal_injective (mul_right_cancel₀ h this)).symm
  have t3 : E * Θ = Θ * E := by
    ext i j; rw [hΘ, mul_diagonal, diagonal_mul]
    by_cases h : E i j = 0
    · rw [h]; simp
    · have : |q i| = |q j| := by rw [← Real.sqrt_mul_self_eq_abs, ← Real.sqrt_mul_self_eq_abs, ent i j h]
      rw [this]; ring
  have t4 : E - Θ * E = 0 := act_eq_zero fun u => by
    set w := act (E - Θ * E) u with hw
    have w1 : act E w = w := by rw [hw, ← act_mul]; congr 1; rw [mul_sub, ← mul_assoc, t3, mul_assoc, e2]
    have w2 : act Θ w = 0 := by rw [hw, ← act_mul, mul_sub, ← mul_assoc, t2, sub_self]; ext i; simp [act_apply]
    have w3 : ∀ s, k ≤ |q s| → w s = 0 := fun s hs => by
      have := congrArg (fun v : Vec n => v s) w2
      simp only [] at this
      rw [act_apply, Finset.sum_eq_single s (fun b _ hb => by rw [hΘ, diagonal_apply_ne _ (Ne.symm hb), zero_mul]) (by simp), hΘ, diagonal_apply_eq, if_pos hs, one_mul] at this
      exact this
    have w4 := e4 w w1
    have w5 : (ev w (diagonal fun s => ((q s * q s : ℝ) : ℂ))).re = ∑ s, q s * q s * ‖w s‖^2 := by
      have : ev w (diagonal fun s => ((q s * q s : ℝ) : ℂ)) = ((∑ s, q s * q s * ‖w s‖^2 : ℝ) : ℂ) := by
        unfold ev; rw [PiLp.inner_apply]; push_cast; refine Finset.sum_congr rfl fun s _ => ?_
        rw [act_apply, Finset.sum_eq_single s (fun b _ hb => by rw [diagonal_apply_ne _ (Ne.symm hb), zero_mul]) (by simp), diagonal_apply_eq, RCLike.inner_apply]
        have h := Complex.mul_conj (w s); rw [Complex.normSq_eq_norm_sq] at h; push_cast at h ⊢; rw [← h]; ring
      rw [this, Complex.ofReal_re]
    rw [w5, EuclideanSpace.norm_sq_eq, Finset.mul_sum] at w4
    ext s; by_contra hs
    have lt : ∑ s, q s * q s * ‖w s‖^2 < ∑ s, k^2 * ‖w s‖^2 := by
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨s, Finset.mem_univ _, ?_⟩
      · by_cases h : k ≤ |q i|
        · rw [w3 i h]; simp
        · push_neg at h; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← abs_mul_abs_self, ← pow_two]; exact pow_le_pow_left₀ (abs_nonneg _) h.le 2
      · have h : |q s| < k := by by_contra h; push_neg at h; exact hs (w3 s h)
        have p : 0 < ‖w s‖^2 := pow_pos (norm_pos_iff.mpr hs) 2
        refine mul_lt_mul_of_pos_right ?_ p
        rw [← abs_mul_abs_self, ← pow_two]; exact pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero
    linarith
  have t5 : Θ * E = E := (sub_eq_zero.mp t4).symm
  have t6 : (Θ - E)ᴴ * (Θ - E) = Θ - E := by
    rw [conjTranspose_sub, t1, e1, sub_mul, mul_sub, mul_sub, t2, t5, t3, t5, e2]; abel
  have := gib_sq hH β (Θ - E)
  rw [t6, sub_eq_add_neg, gib_add, show -E = (-1:ℂ) • E by rw [neg_one_smul], gib_smul, Complex.add_re, neg_one_mul, Complex.neg_re] at this
  linarith
end psd

/-! ### Derivative of the pressure -/
lemma PiF_der {D : Local} (hD : D.Good) (L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 < β) (ε μ : ℝ) : HasDerivAt (PiF D ε β L) (Qmn D L β ε μ) μ := by
  have hH := Hh_herm hD L ε
  have hc := ((conserve hD) L ‹_› ε).1
  set w := dw β (Hhat D L ε) with hw
  have wp : ∀ s, 0 < w s := fun s => (gexp_diag hH β s).2
  have e : ∀ s, HasDerivAt (fun μ : ℝ => w s * Real.exp (β * μ * qtot L s)) (w s * Real.exp (β * μ * qtot L s) * (β * qtot L s)) μ := fun s => by
    have a : HasDerivAt (fun μ : ℝ => β * μ * qtot L s) (β * qtot L s) μ := by simpa using ((hasDerivAt_id μ).const_mul β).mul_const (qtot L s)
    have := (a.exp).const_mul (w s); rwa [← mul_assoc] at this
  have Z0 : 0 < ∑ s, w s * Real.exp (β * μ * qtot L s) := Finset.sum_pos (fun s _ => mul_pos (wp s) (Real.exp_pos _)) Finset.univ_nonempty
  have d1 : HasDerivAt (fun μ : ℝ => ∑ s, w s * Real.exp (β * μ * qtot L s)) (β * ∑ s, w s * Real.exp (β * μ * qtot L s) * qtot L s) μ := by
    have := HasDerivAt.sum (u := Finset.univ) fun s _ => e s
    convert this using 1
    · funext x; simp
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  have f : PiF D ε β L = fun μ => β⁻¹ * Real.log (∑ s, w s * Real.exp (β * μ * qtot L s)) := by
    funext x; unfold PiF; congr 2; exact charge_pf hH (qtot L) hc β x
  have g : Qmn D L β ε μ = (∑ s, w s * Real.exp (β * μ * qtot L s) * qtot L s) / ∑ s, w s * Real.exp (β * μ * qtot L s) := charge_gib hH (qtot L) hc β μ (qtot L)
  rw [f, g]
  convert (d1.log Z0.ne').const_mul β⁻¹ using 1
  field_simp

namespace LinkAt
variable {D : Local} {L : ℕ} [NeZero L] {ε c : ℝ} {l : FHG.Layer (FHG.tor L)} {W : Matrix (Fock L) l.ι ℝ} (k : LinkAt D L ε l c W)
lemma torN : (FHG.tor L).N = Nn L := by unfold FHG.Shape.N FHG.tor Nn; ring
include k
/-- `W†` on vectors -/
lemma norm_W (v : Vec l.ι) : ‖(WithLp.toLp 2 fun i => ∑ j, cxr W i j * v j : Vec (Fock L))‖ = ‖v‖ := by
  have : ‖(WithLp.toLp 2 fun i => ∑ j, cxr W i j * v j : Vec (Fock L))‖^2 = ‖v‖^2 := by
    have a : ∀ {m : Type} [Fintype m] (x : Vec m), ((‖x‖^2 : ℝ) : ℂ) = star (x : m → ℂ) ⬝ᵥ (x : m → ℂ) := fun {m} _ x => by
      rw [EuclideanSpace.norm_sq_eq]; push_cast; exact Finset.sum_congr rfl fun i _ => by
        have h := Complex.mul_conj (x i); rw [Complex.normSq_eq_norm_sq] at h; push_cast at h; rw [← h, mul_comm]; rfl
    apply Complex.ofReal_injective; rw [a, a]
    show star (cxr W *ᵥ (v : l.ι → ℂ)) ⬝ᵥ (cxr W *ᵥ (v : l.ι → ℂ)) = _
    rw [star_mulVec, Matrix.dotProduct_mulVec, vecMul_vecMul, k.u1, vecMul_one]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
/-- forms go over -/
lemma ev_W {X : Matrix l.ι l.ι ℂ} {Y : FOp L} (h : cxr W * X = Y * cxr W) (v : Vec l.ι) : ev (WithLp.toLp 2 fun i => ∑ j, cxr W i j * v j : Vec (Fock L)) Y = ev v X := by
  have a : ∀ {m : Type} [Fintype m] [DecidableEq m] (x : Vec m) (Z : Matrix m m ℂ), ev x Z = star (x : m → ℂ) ⬝ᵥ (Z *ᵥ (x : m → ℂ)) := fun {m} _ _ x Z => by
    unfold ev; rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by rw [RCLike.inner_apply, mul_comm]; rfl
  rw [a, a]
  show star (cxr W *ᵥ (v : l.ι → ℂ)) ⬝ᵥ (Y *ᵥ (cxr W *ᵥ (v : l.ι → ℂ))) = _
  rw [mulVec_mulVec, ← h, star_mulVec, Matrix.dotProduct_mulVec, vecMul_vecMul, ← Matrix.mul_assoc, k.u1, Matrix.one_mul, ← Matrix.dotProduct_mulVec]
lemma minE_ge (μ : ℝ) [Nonempty l.ι] : gs (Hmu D L ε μ) + c * Nn L ≤ FHG.minE (l.K μ 0 0) := by
  rw [minE_gs (k.Ks μ)]
  refine gs_ge_of (herm_cx (k.Ks μ)) fun v hv => ?_
  rw [← k.ev_W (k.K0 μ) v, ev_add, ev_smul, ev_one, k.norm_W, hv, Complex.add_re, Complex.re_ofReal_mul]
  have := gs_le (Hmu D L ε μ) _ ((k.norm_W v).trans hv)
  simp only [one_pow, Complex.ofReal_one, Complex.one_re, mul_one]; linarith
/-- pressure -/
lemma pr_eq {β : ℝ} (hβ : 0 < β) (μ : ℝ) : l.pr β μ 0 0 = PiF D ε β L μ / Nn L - c := by
  have hN := Nn_pos (L := L)
  have hp := pf_pos (Hmu_herm D L ε μ) β
  unfold FHG.Layer.pr PiF; rw [k.trE_eq, torN, Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp]; field_simp; ring
/-- (Z1) -/
lemma z1 {β μ us : ℝ} (h : ∀ m : ℕ, 1 ≤ m → PrS β (Hmu D L ε μ) m ≤ 3 * Real.exp (-(β * us * m))) : FHG.Z1 l β μ us := by
  intro m hm E hE
  obtain ⟨p1, p2, p3, p4⟩ := hE
  refine le_trans ?_ (h m hm)
  set E' : FOp L := cxr W * cx E * (cxr W)ᴴ with hE'
  have tw : cxr W * cx E = E' * cxr W := by rw [hE', Matrix.mul_assoc, k.u1, Matrix.mul_one]
  have g := k.gib_eq β μ tw
  have g' : FHG.gib β (l.K μ 0 0) E = (HI.gib β (Hmu D L ε μ) E').re := by rw [← g, Complex.ofReal_re]
  rw [g']; unfold PrS
  have S2 : cxr W * cx (l.S * l.S) = (diagonal fun s => ((spinS L s * spinS L s : ℝ) : ℂ)) * cxr W := by
    have e : (diagonal fun s => ((spinS L s * spinS L s : ℝ) : ℂ)) = Sop L * Sop L := by unfold Sop; rw [diagonal_mul_diagonal]; congr 1; funext s; push_cast; rfl
    rw [cx_mul, ← Matrix.mul_assoc, k.S, Matrix.mul_assoc, k.S, ← Matrix.mul_assoc, e]
  have S2' : cx (l.S * l.S) * (cxr W)ᴴ = (cxr W)ᴴ * diagonal fun s => ((spinS L s * spinS L s : ℝ) : ℂ) := by
    rw [k.back S2, Matrix.mul_assoc, k.u2, Matrix.mul_one]
  refine proj_ind (Hmu_herm D L ε μ) β (spinS L) (Nat.cast_nonneg m) ?_ ?_ ?_ ?_
  · rw [hE', conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← cx_T, p1, Matrix.mul_assoc]
  · calc E' * E' = cxr W * cx E * ((cxr W)ᴴ * cxr W) * cx E * (cxr W)ᴴ := by rw [hE']; simp only [Matrix.mul_assoc]
      _ = cxr W * cx (E * E) * (cxr W)ᴴ := by rw [k.u1, Matrix.mul_one, cx_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [p2]
  · calc E' * _ = cxr W * cx (E * (l.S * l.S)) * (cxr W)ᴴ := by rw [hE', Matrix.mul_assoc, ← S2', cx_mul E]; simp only [Matrix.mul_assoc]
      _ = cxr W * cx (l.S * l.S) * cx E * (cxr W)ᴴ := by rw [p3, cx_mul _ E]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [S2, hE']; simp only [Matrix.mul_assoc]
  · intro v hv
    have hSS : (l.S * l.S)ᵀ = l.S * l.S := by rw [transpose_mul, k.symm (herm_diag _) k.S]
    let w : Vec l.ι := WithLp.toLp 2 ((cxr W)ᴴ *ᵥ (v : Fock L → ℂ))
    have vw : (WithLp.toLp 2 fun i => ∑ j, cxr W i j * w j : Vec (Fock L)) = v := by
      ext i; show (cxr W *ᵥ ((cxr W)ᴴ *ᵥ (v : Fock L → ℂ))) i = v i; rw [mulVec_mulVec, k.u2, one_mulVec]
    have nw : ‖w‖ = ‖v‖ := by rw [← k.norm_W w, vw]
    have ew := k.ev_W S2 w
    rw [vw] at ew; rw [ew, ← nw]
    have Ew : act (cx E) w = w := by
      ext i; rw [act_apply]; show (cx E *ᵥ ((cxr W)ᴴ *ᵥ (v : Fock L → ℂ))) i = ((cxr W)ᴴ *ᵥ (v : Fock L → ℂ)) i
      have hv' : E' *ᵥ (v : Fock L → ℂ) = (v : Fock L → ℂ) := by
        funext s; have := congrArg (fun x : Vec (Fock L) => x s) hv; simp only [] at this; rw [act_apply] at this; exact this
      have : cx E * (cxr W)ᴴ = (cxr W)ᴴ * E' := by rw [hE', ← Matrix.mul_assoc, ← Matrix.mul_assoc, k.u1, Matrix.one_mul]
      rw [mulVec_mulVec, this, ← mulVec_mulVec, hv']
    have re : ∀ i, w i = ((w i).re : ℂ) + ((w i).im : ℂ) * Complex.I := fun i => (Complex.re_add_im _).symm
    have parts : E *ᵥ reV w = reV w ∧ E *ᵥ imV w = imV w := by
      constructor <;> funext i <;> have h := congrArg (fun x : Vec l.ι => x i) Ew <;> simp only [] at h <;> rw [act_apply] at h
      · have := congrArg Complex.re h; rw [Complex.re_sum] at this; simp only [cx_ap, Complex.re_ofReal_mul] at this; exact this
      · have := congrArg Complex.im h; rw [Complex.im_sum] at this; simp only [cx_ap, Complex.im_ofReal_mul] at this; exact this
    have bd : ∀ φ : l.ι → ℝ, E *ᵥ φ = φ → (m:ℝ)^2 * (φ ⬝ᵥ φ) ≤ FHG.qf (l.S * l.S) φ := fun φ hφ => by
      have p : 0 ≤ φ ⬝ᵥ φ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      rcases p.eq_or_lt with p | p
      · have : φ = 0 := funext fun i => mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (φ i)).mp p.symm i (Finset.mem_univ i))
        subst this; simp [FHG.qf]
      · set a := (Real.sqrt (φ ⬝ᵥ φ))⁻¹ with ha
        have a2 : a * a * (φ ⬝ᵥ φ) = 1 := by rw [ha, ← mul_inv, Real.mul_self_sqrt p.le, inv_mul_cancel₀ p.ne']
        have := p4 (a • φ) (by rw [mulVec_smul, hφ]) (by rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, a2])
        have e : FHG.qf (l.S * l.S) (a • φ) = a * a * FHG.qf (l.S * l.S) φ := by unfold FHG.qf; rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
        rw [e] at this
        calc _ ≤ a * a * FHG.qf (l.S * l.S) φ * (φ ⬝ᵥ φ) := mul_le_mul_of_nonneg_right this p.le
          _ = (a * a * (φ ⬝ᵥ φ)) * FHG.qf (l.S * l.S) φ := by ring
          _ = _ := by rw [a2, one_mul]
    rw [ev_cx hSS, norm_split, mul_add]; exact add_le_add (bd _ parts.1) (bd _ parts.2)
/-- (H46) -/
lemma h46 {β μ C : ℝ} {ψ : Vec (Fock L)} {E : ℝ} {a : ℤ} (h : HI.H46 D C ε μ β L ψ E a) : FHG.H46 l μ β C mOrd true := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7⟩ := h
  have hN := Nn_pos (L := L)
  let w : Vec l.ι := WithLp.toLp 2 ((cxr W)ᴴ *ᵥ (ψ : Fock L → ℂ))
  have vw : (WithLp.toLp 2 fun i => ∑ j, cxr W i j * w j : Vec (Fock L)) = ψ := by
    ext i; show (cxr W *ᵥ ((cxr W)ᴴ *ᵥ (ψ : Fock L → ℂ))) i = ψ i; rw [mulVec_mulVec, k.u2, one_mulVec]
  have nw : ‖w‖ = 1 := by rw [← k.norm_W w, vw, h1]
  haveI : Nonempty l.ι := by
    by_contra hne; rw [not_nonempty_iff] at hne
    have : w = 0 := by ext i; exact (hne.false i).elim
    rw [this, norm_zero] at nw; exact zero_ne_one nw
  -- eigenvector equations go over to the real and imaginary parts
  have eig : ∀ {X : Matrix l.ι l.ι ℝ} {Y : FOp L} {z : ℝ}, cxr W * cx X = Y * cxr W → act Y ψ = (z:ℂ) • ψ → X *ᵥ reV w = z • reV w ∧ X *ᵥ imV w = z • imV w := fun {X Y z} hX hY => by
    have hY' : Y *ᵥ (ψ : Fock L → ℂ) = (z:ℂ) • (ψ : Fock L → ℂ) := by
      funext s; have := congrArg (fun x : Vec (Fock L) => x s) hY; simp only [] at this; rw [act_apply] at this; exact this
    have t : cx X * (cxr W)ᴴ = (cxr W)ᴴ * Y := by rw [k.back hX, Matrix.mul_assoc, k.u2, Matrix.mul_one]
    have key : ∀ i, ∑ j, cx X i j * w j = (z:ℂ) * w i := fun i => by
      show (cx X *ᵥ ((cxr W)ᴴ *ᵥ (ψ : Fock L → ℂ))) i = (z:ℂ) * ((cxr W)ᴴ *ᵥ (ψ : Fock L → ℂ)) i
      rw [mulVec_mulVec, t, ← mulVec_mulVec, hY', mulVec_smul]; rfl
    constructor <;> funext i
    · have := congrArg Complex.re (key i); rw [Complex.re_sum] at this; simp only [cx_ap, Complex.re_ofReal_mul] at this; exact this
    · have := congrArg Complex.im (key i); rw [Complex.im_sum] at this; simp only [cx_ap, Complex.im_ofReal_mul] at this; exact this
  have a1 : act (Hmu D L ε μ + ((c * Nn L : ℝ) : ℂ) • 1) ψ = ((E + c * Nn L : ℝ) : ℂ) • ψ := by
    rw [act_add, act_smul, act_one, h2, ← add_smul]; push_cast; rfl
  have a2 : act (Qop L) ψ = (((a:ℝ) - Nn L : ℝ) : ℂ) • ψ := (diag_ev h1 fun s hs => by
    obtain ⟨x1, x2⟩ := h3 s hs
    have x1' : (HI.cnt nup s : ℝ) = a := by exact_mod_cast x1
    have x2' : (HI.cnt ndn s : ℝ) = a := by exact_mod_cast x2
    show ((((HI.cnt nup s : ℝ) + HI.cnt ndn s) / 2 - Nn L : ℝ) : ℂ) = _
    rw [x1', x2']; congr 1; ring).1
  have a3 : act (Sop L) ψ = ((0:ℝ) : ℂ) • ψ := (diag_ev h1 fun s hs => by
    obtain ⟨x1, x2⟩ := h3 s hs
    have x1' : (HI.cnt nup s : ℝ) = a := by exact_mod_cast x1
    have x2' : (HI.cnt ndn s : ℝ) = a := by exact_mod_cast x2
    show (((HI.cnt nup s : ℝ) - HI.cnt ndn s : ℝ) : ℂ) = _
    rw [x1', x2', sub_self]).1
  have eK := eig (k.K0 μ) a1; have eQ := eig k.Q a2; have eS := eig k.S a3
  -- the order operator
  have hB : cxr W * cx l.B = bp D.bF 0 * cxr W := by
    unfold FHG.Layer.B bp; rw [cx_smul, cx_sum, Matrix.mul_smul, Matrix.smul_mul, ← Equiv.sum_comp (vE L), Matrix.mul_sum, Matrix.sum_mul, torN]; push_cast; congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [chi_symm, chi_zero, map_one, one_smul, k.b]
  have hP : cxr W * cx l.P = Pop D.bF * cxr W := by
    have t : (cxr W) * (cx l.B)ᴴ = (bp D.bF 0)ᴴ * cxr W := by
      rw [k.back hB, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc, k.u2, Matrix.one_mul]
    unfold FHG.Layer.P Pop; rw [cx_mul, cx_T, ← Matrix.mul_assoc, t, Matrix.mul_assoc, hB, Matrix.mul_assoc]
  have PT : (l.P)ᵀ = l.P := by unfold FHG.Layer.P; rw [transpose_mul, transpose_transpose]
  have ph : mOrd / 8 * (reV w ⬝ᵥ reV w) + mOrd / 8 * (imV w ⬝ᵥ imV w) ≤ FHG.qf l.P (reV w) + FHG.qf l.P (imV w) := by
    have := h7; rw [← vw, k.ev_W hP w, ev_cx PT] at this
    rw [← mul_add, ← norm_split, nw, one_pow, mul_one]; exact this
  have q0 : ∀ φ : l.ι → ℝ, φ ⬝ᵥ φ = 0 → FHG.qf l.P φ = 0 := fun φ p => by
    have : φ = 0 := funext fun i => mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (φ i)).mp p i (Finset.mem_univ i))
    subst this; simp [FHG.qf]
  have nn : ∀ φ : l.ι → ℝ, 0 ≤ φ ⬝ᵥ φ := fun φ => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have fin : ∀ φ : l.ι → ℝ, 0 < φ ⬝ᵥ φ → mOrd / 8 * (φ ⬝ᵥ φ) ≤ FHG.qf l.P φ → l.K μ 0 0 *ᵥ φ = (E + c * Nn L) • φ → l.Q *ᵥ φ = ((a:ℝ) - Nn L) • φ → l.S *ᵥ φ = (0:ℝ) • φ → FHG.H46 l μ β C mOrd true := fun φ p b1 b2 b3 b4 => by
    set r := (Real.sqrt (φ ⬝ᵥ φ))⁻¹ with hr
    have r2 : r * r * (φ ⬝ᵥ φ) = 1 := by rw [hr, ← mul_inv, Real.mul_self_sqrt p.le, inv_mul_cancel₀ p.ne']
    refine ⟨r • φ, E + c * Nn L, (a:ℝ) - Nn L, by rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, r2], by rw [mulVec_smul, b2, smul_comm], by rw [mulVec_smul, b3, smul_comm], ?_, ?_, ?_, ?_⟩
    · rw [if_pos rfl, mulVec_smul, b4, zero_smul, smul_zero]
    · have := k.gib_eq β μ k.Q
      have g : FHG.gib β (l.K μ 0 0) l.Q = (HI.gib β (Hmu D L ε μ) (Qop L)).re := by rw [← this, Complex.ofReal_re]
      rw [g]; exact h5
    · rw [torN]; have := k.minE_ge μ; linarith
    · have e : FHG.qf l.P (r • φ) = r * r * FHG.qf l.P φ := by unfold FHG.qf; rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
      rw [e]
      calc mOrd / 8 = r * r * (mOrd / 8 * (φ ⬝ᵥ φ)) := by rw [show r * r * (mOrd / 8 * (φ ⬝ᵥ φ)) = mOrd / 8 * (r * r * (φ ⬝ᵥ φ)) by ring, r2, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left b1 (mul_self_nonneg r)
  have ns := norm_split w
  rw [nw, one_pow] at ns
  rcases (nn (reV w)).eq_or_lt with p | p
  · have p' : 0 < imV w ⬝ᵥ imV w := by linarith
    refine fin (imV w) p' ?_ eK.2 eQ.2 eS.2
    rw [← p, q0 _ p.symm] at ph; linarith
  · rcases le_or_gt (mOrd / 8 * (reV w ⬝ᵥ reV w)) (FHG.qf l.P (reV w)) with b | b
    · exact fin (reV w) p b eK.1 eQ.1 eS.1
    · have b' : mOrd / 8 * (imV w ⬝ᵥ imV w) < FHG.qf l.P (imV w) := by linarith
      have p' : 0 < imV w ⬝ᵥ imV w := by
        rcases (nn (imV w)).eq_or_lt with p' | p'
        · rw [q0 _ p'.symm, ← p', mul_zero] at b'; exact absurd b' (lt_irrefl _)
        · exact p'
      exact fin (imV w) p' b'.le eK.2 eQ.2 eS.2
/-- (H48) -/
lemma h48 (hD : D.Good) {β μ v cq C C' : ℝ} (hβ : 0 < β) (hC : C ≤ C') (h : let R := PiF D ε β L (μ + v) / Nn L - PiF D ε β L μ / Nn L - (HI.gib β (Hmu D L ε μ) (Qop L)).re / Nn L * v
      cq * v^2 - C / Nn L ≤ R ∧ R ≤ C * v^2) : FHG.H48 l β μ v cq C' := by
  have hN := Nn_pos (L := L)
  have e : (fun x => l.pr β x 0 0) = fun x => PiF D ε β L x / Nn L - c := funext fun x => k.pr_eq hβ x
  have d : deriv (fun x => l.pr β x 0 0) μ = Qmn D L β ε μ / Nn L := by
    rw [e]; exact (((PiF_der hD L hβ ε μ).div_const _).sub_const _).deriv
  unfold FHG.H48; rw [d, k.pr_eq hβ, k.pr_eq hβ, torN]
  obtain ⟨h1, h2⟩ := h
  change _ ≤ PiF D ε β L (μ + v) / Nn L - PiF D ε β L μ / Nn L - Qmn D L β ε μ / Nn L * v at h1
  change PiF D ε β L (μ + v) / Nn L - PiF D ε β L μ / Nn L - Qmn D L β ε μ / Nn L * v ≤ _ at h2
  have q1 : C / Nn L ≤ C' / Nn L := div_le_div_of_nonneg_right hC hN.le
  have q2 : C * v^2 ≤ C' * v^2 := mul_le_mul_of_nonneg_right hC (sq_nonneg v)
  constructor <;> linarith
end LinkAt

/-! ## The inputs and the theorem -/
open FHG in
/-- the hypotheses of Theorem H.1 and of the statements after it, at one slope: window (J1), Theorem G.10 at circumference `L`, prefix of Theorem C.11 -/
def SupH [FHGR.U.Item3] (rk : FHG.RankRule) (M : Model) (F : Fix3) (q : Par) (ε μ : ℝ) (L : ℕ) : Prop :=
  |μ| ≤ 1 ∧ ∃ m, InI M F q L μ ∧ Sub M ε μ m ∧ FH.T.U.TopWithLC rk M F { q with ε := ε } μ m L ∧ FHGR.U.PotOkM q.ε₀ (Pref M F { q with ε := ε } μ L)
open FHG in
/-- order of the constants as in `H1hypU`: `F`, then `t`, then `q`, then the threshold for `L`; `Z` holds at every slope with `SupH` and every allowed `β ∈ [N, 2N]` -/
def AtSup [FHGR.U.Item3] (rk : FHG.RankRule) (D : Local) (M : Model) (Z : ∀ (L : ℕ) (_ : NeZero L), ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, ∃ L1 : ℕ, ∀ ε, Par.Ok F t { q with ε := ε } → ∀ L : ℕ, ∀ nz : NeZero L, Even L → L1 ≤ L →
    ∀ μ, SupH rk M F q ε μ L → ∀ β, Allowed D.τ L β → BLow L β → Z L nz ε μ β
/-- NAMED: Theorem H.14 -/
def H14w [FHGR.U.Item3] (rk : FHG.RankRule) (D : Local) (M : FHG.Model) : Prop := ∀ δ > 0, AtSup rk D M fun L nz ε μ β => ∀ m : ℕ, 1 ≤ m → PrS β (Hmu D L ε μ) m ≤ 2 * (1 + δ) * Real.exp (-(β * uStar D ε * m))
/-- NAMED: Proposition H.15, `K` after `CT1` -/
def H15w [FHGR.U.Item3] (rk : FHG.RankRule) (D : Local) (M : FHG.Model) : Prop := ∀ CT1 > 0, ∃ K, AtSup rk D M fun L nz ε μ β => (∀ j, H1at D CT1 ε μ β (hN L) L j) → H24 D.bF (Hmu D L ε μ) β K
/-- NAMED: Theorem H.16; `CT3` microscopic -/
def H16w [FHGR.U.Item3] (rk : FHG.RankRule) (D : Local) (M : FHG.Model) : Prop := ∃ CT3, AtSup rk D M fun L nz ε μ β => VarQ D L β ε μ + Gcost D L β ε μ ≤ CT3

open FHG in
/-- subgradients of `p_∞` at interior slopes, for small `ε` (implied by `SubN`; proved from Lemma G.1 in FH.HX_SF) -/
def SubE (M : Model) : Prop := ∃ e > 0, ∀ ε μ, 0 < ε → ε ≤ e → |μ| < 1 → ∃ m, Sub M ε μ m
lemma SubE_of {M : FHG.Model} (h : FH.T.SubN M) : SubE M := ⟨1, one_pos, fun ε μ a _ b => h ε μ a b⟩
open FHG FH.T in
/-- **`partH`** from `TieS`, H.1, H.14, H.15, H.16 -/
theorem partH_of [FHGR.U.Item3] {rk : FHG.RankRule} {D : Local} {M : Model} {Ca : ℝ} (hD : D.Good) (hM : M.Ok) (tie : TieS D M Ca) (hs : SubE M)
    (h1 : FH.T.U.H1hypU rk D M) (h14 : H14w rk D M) (h15 : H15w rk D M) (h16 : H16w rk D M) : ∃ h : HC, FH.T.U.PartHat rk M h := by
  obtain ⟨es, esp, hs⟩ := hs
  obtain ⟨CT1, c1, h1⟩ := h1
  obtain ⟨K, h15⟩ := h15 CT1 c1
  obtain ⟨CT3, h16⟩ := h16
  obtain ⟨C19, e19, L19, c19, e19p, -, L194, k19⟩ := H_19_pt hD CT3
  obtain ⟨cq, C22, v0, e22, L22, cqp, C22p, v0p, e22p, -, L224, k22⟩ := H_22_pt hD CT3
  have mp : (0:ℝ) < mOrd := by unfold mOrd; norm_num
  refine ⟨⟨cq, C19 + C22, v0, mOrd, cqp, by linarith, v0p, mp⟩, fun F hF hτ => ?_⟩
  obtain ⟨t1, h1⟩ := h1 F hF hτ
  obtain ⟨ta, h14a⟩ := h14 1 one_pos F hF hτ
  obtain ⟨tb, h14b⟩ := h14 (1/2) (by norm_num) F hF hτ
  obtain ⟨t5, h15⟩ := h15 F hF hτ
  obtain ⟨t6, h16⟩ := h16 F hF hτ
  have cμ := hM.pos.2.2.2.2
  let t0 : Thr := ⟨2 * M.cμ + 1, fun _ _ _ _ => 0, min es (min e19 e22), lt_min esp (lt_min e19p e22p)⟩
  refine ⟨((t1.sup ta).sup (tb.sup t5)).sup (t6.sup t0), fun q => ?_⟩
  obtain ⟨L1, h1⟩ := h1 q 1 1 one_pos
  obtain ⟨La, h14a⟩ := h14a q
  obtain ⟨Lb, h14b⟩ := h14b q
  obtain ⟨L5, h15⟩ := h15 q
  obtain ⟨L6, h16⟩ := h16 q
  refine ⟨((L1 + La + Lb + L5 + L6 + L19 + L22 : ℕ) : ℝ), fun ε ok R hR hev top β b1 b2 b3 => ?_⟩
  have hR' : L1 + La + Lb + L5 + L6 + L19 + L22 ≤ R := by exact_mod_cast hR
  have o0 := ok.right.right
  have ε0 : 0 < ε := ok.e.1
  have εe : ε ≤ min e19 e22 := o0.e.2.2.2.trans (min_le_right _ _)
  haveI nz : NeZero R := ⟨by omega⟩
  have hN := Nn_pos (L := R)
  have b1' : Nn R ≤ β := b1
  have βp : 0 < β := hN.trans_le b1'
  have low : BLow R β := ⟨b1, b2⟩
  have R1 : (1:ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have al : Allowed D.τ R β := by
    obtain ⟨j, hj⟩ := b3
    have τ0 := hM.pos.1
    refine ⟨j, Nat.pos_of_ne_zero fun h => ?_, ?_⟩
    · rw [h, Nat.cast_zero, mul_zero, div_eq_zero_iff] at hj; rcases hj with h | h <;> linarith
    · rw [← tie.tau, ← hj, mul_div_cancel₀ _ τ0.ne']
  -- slopes
  have e0p : 0 < q.ε₀ := ok.e0.1
  have wb : ∀ μ, InI M F q R μ → |μ| < 1 := fun μ hμ => by
    have a1 : (R:ℝ) ^ (-F.δμ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos R1 (by have := hF.gpos; unfold Fix3.δμ; linarith)
    have a2 : M.cμ * q.ε₀ * (R:ℝ) ^ (-F.δμ) ≤ M.cμ * q.ε₀ := mul_le_of_le_one_right (mul_pos cμ e0p).le a1
    have a3 : q.ε₀ * (2 * M.cμ + 1) ≤ 1 := (mul_le_mul_of_nonneg_left o0.Df.1 e0p.le).trans ok.e0.2.2
    have a4 : |μ| ≤ M.cμ * q.ε₀ + M.cμ * q.ε₀ * (R:ℝ) ^ (-F.δμ) := hμ
    nlinarith
  have sup : ∀ μ, InI M F q R μ → SupH rk M F q ε μ R := fun μ hμ => by
    obtain ⟨m, hm⟩ := hs ε μ ε0 (o0.e.2.2.2.trans (min_le_left _ _)) (wb μ hμ)
    obtain ⟨x, y⟩ := top μ m hμ hm
    exact ⟨(wb μ hμ).le, m, hμ, hm, x, y⟩
  -- the inputs at one slope
  have f14 : ∀ μ, InI M F q R μ → PrS β (Hmu D R ε μ) 1 ≤ 2 * (1 + 1) * Real.exp (-(β * uStar D ε * (1:ℕ))) := fun μ hμ =>
    h14a ε ok.left.left.right R nz hev (by omega) μ (sup μ hμ) β al low 1 le_rfl
  have f15 : ∀ μ, InI M F q R μ → (HI.gib β (Hmu D R ε μ) (HI.fcal (Pop D.bF) fun t => if 0 ≤ t ∧ t ≤ mOrd/4 then 1 else 0)).re ≤ ((Nn R)^4)⁻¹ := fun μ hμ => by
    obtain ⟨a1, m, a2, a3, a4, a5⟩ := sup μ hμ
    exact (h15 ε ok.left.right.right R nz hev (by omega) μ (sup μ hμ) β al low fun j =>
      h1 ε ok.left.left.left R nz hev (by omega) μ m a1 a2 a3 a4 a5 β al (Or.inl low) j _ (Or.inl rfl)).1
  have f16 : ∀ μ, InI M F q R μ → VarQ D R β ε μ + Gcost D R β ε μ ≤ CT3 := fun μ hμ => h16 ε ok.right.left R nz hev (by omega) μ (sup μ hμ) β al low
  obtain ⟨c, W, -, k⟩ := tie.op ε R nz ε0 hev (by omega)
  refine ⟨fun μ hμ => ?_, fun μ hμ => ?_, fun μ v hμ hμv hv => ?_⟩
  · refine k.z1 fun m hm => ?_
    have := h14b ε ok.left.right.left R nz hev (by omega) μ (sup μ hμ) β al low m hm
    rw [show (2:ℝ) * (1 + 1/2) = 3 by norm_num] at this
    have e : uStar D ε = M.g0 / (128 * ε^2) := by unfold uStar; rw [tie.gap]
    rw [← e]; exact this
  · obtain ⟨ψ, E, a, h⟩ := k19 ε ε0 (εe.trans (min_le_left _ _)) R nz hev (by omega) β b1 μ (wb μ hμ).le (f14 μ hμ) (f15 μ hμ) (f16 μ hμ)
    obtain ⟨z, E', k', p1, p2, p3, p4, p5, p6, p7⟩ := k.h46 h
    have sN : (FHG.tor R).N = Nn R := LinkAt.torN
    refine ⟨z, E', k', p1, p2, p3, p4, p5.trans (by show C19 ≤ C19 + C22; linarith), p6.trans ?_, p7⟩
    rw [sN]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by show C19 ≤ C19 + C22; linarith) hN.le) βp.le
  · refine k.h48 hD βp (show C22 ≤ C19 + C22 by linarith) (k22 ε ε0 (εe.trans (min_le_right _ _)) R nz hev (by omega) β b1 b2 μ (wb μ hμ).le (f14 μ hμ) (f15 μ hμ) v hv fun s s0 s1 => f16 _ ?_)
    show |μ + s * v| ≤ _
    have e : μ + s * v = (1 - s) * μ + s * (μ + v) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg s0, abs_of_nonneg (by linarith : 0 ≤ 1 - s)]
    have a1 := mul_le_mul_of_nonneg_left (show |μ| ≤ M.cμ * q.ε₀ + M.cμ * q.ε₀ * (R:ℝ) ^ (-F.δμ) from hμ) (by linarith : 0 ≤ 1 - s)
    have a2 := mul_le_mul_of_nonneg_left (show |μ + v| ≤ M.cμ * q.ε₀ + M.cμ * q.ε₀ * (R:ℝ) ^ (-F.δμ) from hμv) s0
    linarith
end FH.HX
#print axioms FH.HX.partH_of
