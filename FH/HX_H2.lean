/-
FH.HX_H2: (H4) of Lemma H.2: `H_2_4_proof : H_2_4`.
The text uses operator monotonicity of the logarithm.  Here the same bound is obtained from `log x ≤ x - 1` in the two eigenbases.
-/
import FH.HX_Tay
import FH.H_Chain
import FH.HX_Int

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HX
open FH.HI FH.HR
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `Q log(Q/M) ≤ ∑ q_k log p_k` when `∑ q_k/p_k ≤ M` -/
lemma jen {a p : n → ℝ} (ha : ∀ k, 0 ≤ a k) (hp : ∀ k, 0 < p k) {M : ℝ} (hM : 0 < M) (h : ∑ k, a k ≤ M) :
    (∑ k, p k * a k) * Real.log ((∑ k, p k * a k) / M) ≤ ∑ k, p k * a k * Real.log (p k) := by
  set Q := ∑ k, p k * a k with hQ
  have Q0 : 0 ≤ Q := Finset.sum_nonneg fun k _ => mul_nonneg (hp k).le (ha k)
  rcases Q0.eq_or_lt with h0 | h0
  · have z : ∀ k ∈ Finset.univ, p k * a k = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hp k).le (ha k)).mp (hQ ▸ h0.symm)
    rw [← h0, zero_mul]; exact le_of_eq (Finset.sum_eq_zero fun k hk => by rw [z k hk, zero_mul]).symm
  · have t0 : 0 < Q / M := by positivity
    have st : ∀ k, p k * a k * Real.log (Q/M) - p k * a k * Real.log (p k) ≤ Q / M * a k - p k * a k := fun k => by
      have l := Real.log_le_sub_one_of_pos (div_pos t0 (hp k))
      rw [Real.log_div t0.ne' (hp k).ne'] at l
      have := mul_le_mul_of_nonneg_left l (mul_nonneg (hp k).le (ha k))
      calc _ = p k * a k * (Real.log (Q/M) - Real.log (p k)) := by ring
        _ ≤ _ := this
        _ = _ := by have := (hp k).ne'; field_simp
    have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => st k
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← hQ] at this
    have e : Q / M * ∑ k, a k ≤ Q := by
      calc _ ≤ Q / M * M := mul_le_mul_of_nonneg_left h t0.le
        _ = Q := by field_simp
    linarith
lemma opN_iso {U : Matrix n n ℂ} (h : Uᴴ * U = 1) : opN U ≤ 1 := opN_le zero_le_one fun v => by
  have : ‖act U v‖^2 = ‖v‖^2 := by
    have e : (inner ℂ (act U v) (act U v) : ℂ) = inner ℂ v v := by rw [inner_act_left, ← act_mul, h, act_one]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e; exact_mod_cast e
  rw [one_mul]; exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this)
lemma row_le (A : Matrix n n ℂ) (i : n) : ∑ k, ‖A i k‖^2 ≤ opN A ^ 2 := by
  have h := norm_act_le Aᴴ (EuclideanSpace.single i (1:ℂ))
  have e : ‖act Aᴴ (EuclideanSpace.single i (1:ℂ))‖^2 = ∑ k, ‖A i k‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [act_apply]; simp [conjTranspose_apply]
  rw [← e]
  have h1 : ‖act Aᴴ (EuclideanSpace.single i (1:ℂ))‖ ≤ opN A := h.trans (by simpa using opN_star_le A)
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

theorem H4core [Nonempty n] {H G : Matrix n n ℂ} {β : ℝ} (hH : Herm H) (hβ : 0 < β) (hG : G ≠ 0) :
  freeE β H (((dG β H G)⁻¹ : ℂ) • (G * ((pf β H : ℂ)⁻¹ • gexp β H) * Gᴴ)) - freeE β H ((pf β H : ℂ)⁻¹ • gexp β H)
    ≤ EG β H G / dG β H G + β⁻¹ * Real.log ((opN G)^2 / dG β H G) := by
  set p := gw β H hH with hp
  set U := eU H hH with hU
  set Z := pf β H with hZ
  have Z0 : 0 < Z := pf_pos hH β
  have p0 : ∀ k, 0 < p k := gw_pos hH β
  set ρ : Matrix n n ℂ := (Z:ℂ)⁻¹ • gexp β H with hρ
  have ρf : ρ = fcal H fun x => ((Real.exp (-β*x) / Z : ℝ):ℂ) := by
    rw [hρ, gexp, fcal_def hH, fcal_def hH, ← smul_mul_assoc, ← mul_smul_comm]; congr 2
    ext i j; simp only [smul_apply, diagonal_apply]; split_ifs
    · rw [smul_eq_mul]; push_cast; ring
    · simp
  have hρh : Herm ρ := by unfold Herm; rw [ρf, fcal_star hH]; congr 1; funext x; exact Complex.conj_ofReal _
  have ρU : ρ = U * diagonal (fun k => (p k : ℂ)) * Uᴴ := by rw [ρf, fcal_def hH]; rfl
  have HU : H = U * diagonal (fun k => (eE H hH k : ℂ)) * Uᴴ := eU_spec H hH
  have UU : Uᴴ * U = 1 := eU_mul' H hH
  have psum : ∑ k, p k = 1 := by
    have := gib_eq hH β (1 : Matrix n n ℂ)
    have r1 : rot H hH 1 = 1 := by unfold rot; rw [mul_one, eU_mul']
    have g1 : gib β H 1 = 1 := by
      have t := trace_fcal hH (fun x => (Real.exp (-β * x) : ℂ))
      have z : (gexp β H).trace = (Z:ℂ) := by
        refine Complex.ext rfl ?_; rw [Complex.ofReal_im]; unfold gexp; rw [t, Complex.im_sum]; exact Finset.sum_eq_zero fun i _ => Complex.ofReal_im _
      unfold gib; rw [mul_one, z]; exact div_self (by exact_mod_cast Z0.ne')
    rw [g1] at this; simp only [r1, one_apply_eq, mul_one] at this; exact_mod_cast this.symm
  have logp : ∀ k, Real.log (p k) = -β * eE H hH k - Real.log Z := fun k => by
    rw [hp]; unfold gw; rw [Real.log_div (Real.exp_pos _).ne' Z0.ne', Real.log_exp]
  have gibρ : ∀ O, gib β H O = (ρ * O).trace := fun O => by unfold gib; rw [hρ, smul_mul_assoc, trace_smul, smul_eq_mul, ← hZ, div_eq_mul_inv, mul_comm]
  set π := dG β H G with hπ
  have π0 : 0 < π := by
    rw [hπ, dG_eq hH]
    have G0 : rot H hH G ≠ 0 := fun h => hG (by
      have : U * rot H hH G * Uᴴ = G := by
        unfold rot; rw [← hU]; calc _ = (U * Uᴴ) * G * (U * Uᴴ) := by simp only [mul_assoc]
          _ = G := by rw [hU, eU_mul, one_mul, mul_one]
      rw [← this, h, mul_zero, zero_mul])
    obtain ⟨m, i, hmi⟩ : ∃ m i, rot H hH G m i ≠ 0 := by by_contra hc; push_neg at hc; exact G0 (by ext m i; exact hc m i)
    have nn : ∀ i m, 0 ≤ gw β H hH i * ‖rot H hH G m i‖^2 := fun i m => mul_nonneg (p0 i).le (sq_nonneg _)
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun m _ => nn i m) ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun m _ => nn i m) ⟨m, Finset.mem_univ _, ?_⟩⟩
    exact mul_pos (p0 i) (by positivity)
  set σ : Matrix n n ℂ := ((π:ℂ)⁻¹) • (G * ρ * Gᴴ) with hσ
  have hσh : Herm σ := by
    unfold Herm; rw [hσ, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, show ρᴴ = ρ from hρh, ← mul_assoc]
    congr 1; rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  set W := eU σ hσh with hW
  set s := eE σ hσh with hs
  have WW' : Wᴴ * W = 1 := eU_mul' _ _
  have WW2 : W * Wᴴ = 1 := eU_mul _ _
  let M : Matrix n n ℂ := Wᴴ * G * U
  -- diagonal of M f(H) M†
  have dm : ∀ (d : n → ℝ) i, (M * diagonal (fun k => (d k:ℂ)) * Mᴴ) i i = ((∑ k, d k * ‖M i k‖^2 : ℝ) : ℂ) := fun d i => by
    rw [mul_apply, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_diagonal, conjTranspose_apply]
    have h := Complex.mul_conj (M i k); rw [Complex.normSq_eq_norm_sq] at h
    push_cast; push_cast at h; rw [← h]; simp only [Complex.star_def]; ring
  have Mh : Mᴴ = Uᴴ * Gᴴ * W := by simp only [M, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
  have a1 : ∀ i, ∑ k, p k * ‖M i k‖^2 = π * s i := fun i => by
    have h := dm p i
    have e : M * diagonal (fun k => (p k:ℂ)) * Mᴴ = (π:ℂ) • (Wᴴ * σ * W) := by
      rw [hσ, mul_smul_comm, smul_mul_assoc, smul_smul, mul_inv_cancel₀ (by exact_mod_cast π0.ne'), one_smul, Mh, ρU]; simp only [M, mul_assoc]
    have e2 : Wᴴ * σ * W = diagonal fun i => (s i : ℂ) := rot_H hσh
    rw [e, e2, smul_apply, diagonal_apply_eq, smul_eq_mul] at h; exact_mod_cast h.symm
  have a2 : ∀ i, ∑ k, ‖M i k‖^2 ≤ opN G ^ 2 := fun i => by
    refine (row_le M i).trans (pow_le_pow_left₀ (opN_nonneg _) ?_ 2)
    have o1 := opN_iso UU
    have o2 : opN Wᴴ ≤ 1 := (opN_star_le W).trans (opN_iso WW')
    have o3 : opN (Wᴴ * G) ≤ opN G := (opN_mul _ _).trans (by nlinarith [opN_nonneg G])
    exact (opN_mul _ _).trans (by nlinarith [opN_nonneg (Wᴴ * G), opN_nonneg U])
  have GN : 0 < opN G ^ 2 := by
    by_contra hc
    have h0 : ∀ i, π * s i ≤ 0 := fun i => by
      rw [← a1]; have := (a2 i).trans (not_lt.mp hc)
      have z : ∀ k ∈ Finset.univ, ‖M i k‖^2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp (le_antisymm this (Finset.sum_nonneg fun k _ => sq_nonneg _))
      exact le_of_eq (Finset.sum_eq_zero fun k hk => by rw [z k hk, mul_zero])
    have t : ∑ i, π * s i = π := by
      rw [← Finset.sum_congr rfl fun i _ => a1 i]
      have : ((∑ i, ∑ k, p k * ‖M i k‖^2 : ℝ):ℂ) = (π:ℂ) := by
        rw [Complex.ofReal_sum, ← Finset.sum_congr rfl fun i _ => dm p i]
        show (M * diagonal (fun k => (p k:ℂ)) * Mᴴ).trace = _
        have : M * diagonal (fun k => (p k:ℂ)) * Mᴴ = Wᴴ * (G * ρ * Gᴴ) * W := by rw [Mh, ρU]; simp only [M, mul_assoc]
        rw [this, trace_mul_cycle, WW2, one_mul, trace_mul_cycle, trace_mul_comm, ← gibρ]
        exact Complex.ext rfl (by rw [gib_star_mul hH]; rw [Complex.ofReal_im, Complex.im_sum]; refine Finset.sum_eq_zero fun i _ => ?_
                                  rw [Complex.im_sum]; refine Finset.sum_eq_zero fun m _ => ?_
                                  rw [mul_comm (conj _), Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_im])
      exact_mod_cast this
    have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => h0 i
    linarith
  have trM : ∀ d : n → ℝ, ((∑ i, ∑ k, d k * ‖M i k‖^2 : ℝ):ℂ) = (G * (U * diagonal (fun k => (d k:ℂ)) * Uᴴ) * Gᴴ).trace := fun d => by
    rw [Complex.ofReal_sum, ← Finset.sum_congr rfl fun i _ => dm d i]
    show (M * diagonal (fun k => (d k:ℂ)) * Mᴴ).trace = _
    have : M * diagonal (fun k => (d k:ℂ)) * Mᴴ = Wᴴ * (G * (U * diagonal (fun k => (d k:ℂ)) * Uᴴ) * Gᴴ) * W := by rw [Mh]; simp only [M, mul_assoc]
    rw [this, trace_mul_cycle, WW2, one_mul]
  have dGr : (gib β H (Gᴴ * G)) = (π:ℂ) := Complex.ext rfl (by
    rw [gib_star_mul hH]; rw [Complex.ofReal_im, Complex.im_sum]; refine Finset.sum_eq_zero fun i _ => ?_
    rw [Complex.im_sum]; refine Finset.sum_eq_zero fun m _ => ?_
    rw [mul_comm (conj _), Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_im])
  have ssum : ∑ i, s i = 1 := by
    have h := trM p; rw [← ρU, trace_mul_cycle, trace_mul_comm, ← gibρ, dGr] at h
    have h' : ∑ i, ∑ k, p k * ‖M i k‖^2 = π := by exact_mod_cast h
    rw [Finset.sum_congr rfl fun i _ => a1 i, ← Finset.mul_sum] at h'
    exact mul_left_cancel₀ π0.ne' (by rw [h', mul_one])
  have esum : ∑ i, ∑ k, p k * eE H hH k * ‖M i k‖^2 = (gib β H (Gᴴ * (G * H))).re := by
    have h := trM fun k => p k * eE H hH k
    have e : U * diagonal (fun k => ((p k * eE H hH k : ℝ):ℂ)) * Uᴴ = H * ρ := by
      have : H * ρ = (U * diagonal (fun k => (eE H hH k : ℂ)) * Uᴴ) * (U * diagonal (fun k => (p k : ℂ)) * Uᴴ) := by rw [← ρU, ← HU]
      rw [this]
      calc _ = U * (diagonal (fun k => (eE H hH k : ℂ)) * diagonal (fun k => (p k : ℂ))) * Uᴴ := by
              rw [diagonal_mul_diagonal]; congr 3; funext k; push_cast; ring
        _ = U * diagonal (fun k => (eE H hH k : ℂ)) * (1 * (diagonal (fun k => (p k : ℂ)) * Uᴴ)) := by simp only [one_mul, mul_assoc]
        _ = _ := by rw [← UU]; simp only [mul_assoc]
    rw [e] at h
    have : (G * (H * ρ) * Gᴴ).trace = gib β H (Gᴴ * (G * H)) := by
      rw [gibρ, trace_mul_comm ρ, show G * (H * ρ) * Gᴴ = G * (H * ρ * Gᴴ) by simp only [mul_assoc], trace_mul_comm, trace_mul_comm (Gᴴ * (G * H)) ρ, show H * ρ * Gᴴ * G = H * (ρ * (Gᴴ * G)) by simp only [mul_assoc], trace_mul_comm]; simp only [mul_assoc]
    rw [this] at h; rw [← h, Complex.ofReal_re]
  -- free energies
  have f1 : freeE β H ρ = -(β⁻¹ * Real.log Z) := by
    unfold freeE ex
    have hl : (fcal ρ fun x => ((x * Real.log x : ℝ):ℂ)).trace.re = -β * (ρ * H).trace.re - Real.log Z := by
      have c : fcal ρ (fun x => ((x * Real.log x : ℝ):ℂ)) = U * diagonal (fun k => ((p k * Real.log (p k) : ℝ):ℂ)) * Uᴴ := by
        have := cj_fcal (U := U) (by rw [hU]; exact eU_mul H hH) UU (diagonal fun k => (p k : ℂ)) (fun x => ((x * Real.log x : ℝ):ℂ)); rw [fcal_diag] at this; unfold cj at this; rw [← ρU] at this; exact this.symm
      have c2 : (ρ * H).trace = ((∑ k, p k * eE H hH k : ℝ):ℂ) := by
        rw [← gibρ, gib_eq hH, rot_H hH]; push_cast; simp only [diagonal_apply_eq]; rfl
      rw [c, trace_mul_cycle, UU, one_mul, trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re, c2, Complex.ofReal_re]
      rw [Finset.sum_congr rfl fun k _ => by rw [logp k]]
      rw [Finset.mul_sum, show Real.log Z = ∑ k, p k * Real.log Z by rw [← Finset.sum_mul, psum, one_mul], ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, psum]; ring
    rw [hl]; field_simp; ring
  have f2 : freeE β H σ = (gib β H (Gᴴ * (H * G))).re / π + β⁻¹ * ∑ i, s i * Real.log (s i) := by
    unfold freeE ex; rw [trace_fcal hσh, ← Complex.ofReal_sum, Complex.ofReal_re]; congr 1
    have : (σ * H).trace = ((π⁻¹ : ℝ):ℂ) * gib β H (Gᴴ * (H * G)) := by
      rw [hσ, smul_mul_assoc, trace_smul, smul_eq_mul, gibρ]; push_cast; congr 1
      rw [show G * ρ * Gᴴ * H = G * (ρ * Gᴴ * H) by simp only [mul_assoc], trace_mul_comm]; simp only [mul_assoc]
    rw [this, Complex.re_ofReal_mul]; ring
  have j : ∑ i, π * s i * Real.log (π * s i / opN G ^ 2) ≤ ∑ i, ∑ k, p k * ‖M i k‖^2 * Real.log (p k) := Finset.sum_le_sum fun i _ => by
    have := jen (a := fun k => ‖M i k‖^2) (fun k => sq_nonneg _) p0 GN (a2 i); simp only [a1] at this; exact this
  have sn : ∀ i, 0 ≤ s i := fun i => by
    have := a1 i; have h2 : 0 ≤ π * s i := by rw [← this]; exact Finset.sum_nonneg fun k _ => mul_nonneg (p0 k).le (sq_nonneg _)
    exact (mul_nonneg_iff_of_pos_left π0).mp h2
  have r : ∑ i, ∑ k, p k * ‖M i k‖^2 * Real.log (p k) = -β * (gib β H (Gᴴ * (G * H))).re - π * Real.log Z := by
    rw [← esum, Finset.mul_sum, show π * Real.log Z = ∑ i, π * s i * Real.log Z by rw [← Finset.sum_mul, ← Finset.mul_sum, ssum, mul_one], ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← a1, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [logp]; ring
  have l : ∑ i, π * s i * Real.log (π * s i / opN G ^ 2) = π * ∑ i, s i * Real.log (s i) - π * Real.log (opN G ^ 2 / π) := by
    rw [show π * Real.log (opN G ^ 2 / π) = ∑ i, π * s i * Real.log (opN G ^ 2 / π) by rw [← Finset.sum_mul, ← Finset.mul_sum, ssum, mul_one], Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (sn i).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [Real.log_div (by positivity) GN.ne', Real.log_mul π0.ne' h.ne', Real.log_div GN.ne' π0.ne']; ring
  have eg : EG β H G = (gib β H (Gᴴ * (H * G))).re - (gib β H (Gᴴ * (G * H))).re := by
    unfold EG; rw [mul_sub, gibρ, mul_sub, trace_sub, Complex.sub_re, ← gibρ, ← gibρ]
  rw [l, r] at j
  rw [f1, f2, eg]
  have q : ∑ i, s i * Real.log (s i) ≤ -β * (gib β H (Gᴴ * (G * H))).re / π - Real.log Z + Real.log (opN G ^ 2 / π) := by
    have : π * ∑ i, s i * Real.log (s i) ≤ π * (-β * (gib β H (Gᴴ * (G * H))).re / π - Real.log Z + Real.log (opN G ^ 2 / π)) := by
      have e : π * (-β * (gib β H (Gᴴ * (G * H))).re / π - Real.log Z + Real.log (opN G ^ 2 / π)) = -β * (gib β H (Gᴴ * (G * H))).re - π * Real.log Z + π * Real.log (opN G ^ 2 / π) := by field_simp
      rw [e]; linarith
    exact le_of_mul_le_mul_left this π0
  have q2 := mul_le_mul_of_nonneg_left q (inv_pos.mpr hβ).le
  have e : β⁻¹ * (-β * (gib β H (Gᴴ * (G * H))).re / π - Real.log Z + Real.log (opN G ^ 2 / π)) = -(gib β H (Gᴴ * (G * H))).re / π - β⁻¹ * Real.log Z + β⁻¹ * Real.log (opN G ^ 2 / π) := by field_simp
  rw [e] at q2; rw [sub_div]; rw [neg_div] at q2; linarith

theorem H_2_4_proof : H_2_4 := fun n _ _ _ H G β hH hβ hG => H4core hH hβ hG
#print axioms H_2_4_proof
end FH.HX
