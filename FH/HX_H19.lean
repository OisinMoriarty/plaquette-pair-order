/-
FH.HX_H19: **Lemma H.19** from H.3, H.14, H.15, H.16 (`H_19_of`).
-/
import FH.HX_H18p

open Matrix Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

section G
variable {n : Type} [Fintype n] [DecidableEq n]
lemma sum_vst {k : ℕ} {χ : Fin k → Vec n} (ho : Orthonormal ℂ χ) (hs : ∀ v : Vec n, v ∈ Submodule.span ℂ (Set.range χ)) : ∑ i, vst (χ i) = 1 := by
  refine mat_ext fun v => ?_
  rw [act_one, act_sum]; simp only [act_vst]
  induction hs v using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j, rfl⟩ := hv
    rw [Finset.sum_eq_single j]
    · rw [inner_self_eq_norm_sq_to_K, ho.1 j]; simp
    · intro i _ hi; rw [ho.2 hi, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  | zero => simp
  | add v w _ _ hv hw => simp only [inner_add_right, add_smul, Finset.sum_add_distrib]; rw [hv, hw]
  | smul z v _ hv => nth_rewrite 2 [← hv]; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_right, smul_smul]
/-- if `⟨T⟩_β < 1` then some vector of an eigenbasis has `⟨T⟩ < 1` -/
theorem pick [Nonempty n] {H : Matrix n n ℂ} (hH : Herm H) {k : ℕ} {χ : Fin k → Vec n} (ho : Orthonormal ℂ χ) (hs : ∀ v : Vec n, v ∈ Submodule.span ℂ (Set.range χ))
    (he : ∀ i, ∃ z : ℂ, act H (χ i) = z • χ i) (β : ℝ) {T : Matrix n n ℂ} (hT : (gib β H T).re < 1) : ∃ (i : Fin k) (E : ℝ), act H (χ i) = (E:ℂ) • χ i ∧ (ev (χ i) T).re < 1 := by
  have he' : ∀ i, ∃ E : ℝ, act H (χ i) = (E:ℂ) • χ i := fun i => by
    obtain ⟨z, hz⟩ := he i
    have a : ev (χ i) H = z := by unfold ev; rw [hz, inner_smul_right, inner_self_eq_norm_sq_to_K, ho.1 i]; simp
    have b : conj (ev (χ i) H) = ev (χ i) H := by unfold ev; rw [inner_conj_symm, inner_act_left, show Hᴴ = H from hH]
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp b
    exact ⟨r, by rw [hz, ← a, hr]⟩
  choose E hE using he'
  by_contra hc; push_neg at hc
  have tr : ∀ O : Matrix n n ℂ, (gexp β H * O).trace = ∑ i, ((Real.exp (-β * E i) : ℝ):ℂ) * ev (χ i) O := fun O => by
    have e : (gexp β H * O).trace = ∑ i, ev (χ i) (gexp β H * O) := by
      nth_rewrite 1 [← mul_one (gexp β H * O)]; rw [← sum_vst ho hs, Finset.mul_sum, trace_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := ex_vstv (χ i) (gexp β H * O); unfold ex at this; rw [← this, trace_mul_comm]
    rw [e]; refine Finset.sum_congr rfl fun i _ => ?_
    have sg : (gexp β H)ᴴ = gexp β H := by unfold gexp; rw [fcal_star hH]; congr 1; funext x; exact Complex.conj_ofReal _
    unfold ev; rw [act_mul]; nth_rewrite 1 [← sg]; rw [← inner_act_left]; unfold gexp
    rw [fcal_eigv hH _ (hE i), inner_smul_left, Complex.conj_ofReal]
  have Z : pf β H = ∑ i, Real.exp (-β * E i) := by
    have := tr 1; rw [mul_one] at this; unfold pf; rw [this, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold ev; rw [act_one, inner_self_eq_norm_sq_to_K, ho.1 i, Complex.re_ofReal_mul]; simp
  have Zp := pf_pos hH β
  have g : (gib β H T).re = (∑ i, Real.exp (-β * E i) * (ev (χ i) T).re) / pf β H := by
    unfold gib; rw [tr, Complex.div_ofReal_re, Complex.re_sum]; congr 1; exact Finset.sum_congr rfl fun i _ => Complex.re_ofReal_mul _ _
  rw [g, div_lt_one Zp, Z] at hT
  refine absurd hT (not_lt.mpr (Finset.sum_le_sum fun i _ => ?_))
  exact le_mul_of_one_le_right (Real.exp_pos _).le (hc i (E i) (hE i))
lemma gib_add (β : ℝ) (H A B : Matrix n n ℂ) : gib β H (A + B) = gib β H A + gib β H B := by unfold gib; rw [mul_add, trace_add, add_div]
lemma gib_smul (β : ℝ) (H A : Matrix n n ℂ) (z : ℂ) : gib β H (z • A) = z * gib β H A := by unfold gib; rw [mul_smul_comm, trace_smul, smul_eq_mul, mul_div_assoc]
lemma gib_one [Nonempty n] {H : Matrix n n ℂ} (hH : Herm H) (β : ℝ) : gib β H 1 = 1 := by
  have p := pf_pos hH β
  have : ((gexp β H).trace) = (pf β H : ℂ) := by
    have sg : (gexp β H)ᴴ = gexp β H := by unfold gexp; rw [fcal_star hH]; congr 1; funext x; exact Complex.conj_ofReal _
    have c : conj (gexp β H).trace = (gexp β H).trace := by rw [← Complex.star_def, ← trace_conjTranspose, sg]
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp c
    unfold pf; rw [hr, Complex.ofReal_re]
  unfold gib; rw [mul_one, this, div_self (by exact_mod_cast p.ne')]
/-- the spectral projector of `P` on `[0, m/4]` -/
def lowP (B : Matrix n n ℂ) : Matrix n n ℂ := HI.fcal (Bᴴ * B) fun t => if 0 ≤ t ∧ t ≤ mOrd/4 then 1 else 0
lemma low_nn (B : Matrix n n ℂ) (v : Vec n) : 0 ≤ (ev v (lowP B)).re := by
  have s : (lowP B)ᴴ = lowP B := by unfold lowP; rw [fcal_star (P_he B)]; congr 1; funext x; split_ifs <;> simp
  have q : lowP B * lowP B = lowP B := by unfold lowP; rw [fcal_mul (P_he B)]; congr 1; funext x; split_ifs <;> simp
  rw [← q, evsq s]; positivity
lemma low_P {B : Matrix n n ℂ} (h : opN B ≤ 1) {v : Vec n} (h1 : ‖v‖ = 1) (hl : (ev v (lowP B)).re ≤ 1/2) : mOrd / 8 ≤ (ev v (Bᴴ * B)).re := by
  have hP := P_he B
  have mp : (0:ℝ) < mOrd := by unfold mOrd; norm_num
  set S := HI.fcal (Bᴴ * B) fun x => ((Real.sqrt (if x ≤ mOrd/4 then x else x - mOrd/4) : ℝ):ℂ) with hS
  have Ss : Sᴴ = S := by rw [hS, fcal_star hP]; congr 1; funext x; exact Complex.conj_ofReal _
  have e : S * S = Bᴴ * B + (-((mOrd/4 : ℝ):ℂ)) • 1 + ((mOrd/4 : ℝ):ℂ) • lowP B := by
    have a1 := fcal_add hP (fun x => (x:ℂ)) (fun _ => (-((mOrd/4 : ℝ):ℂ)) * 1)
    rw [fcal_smul hP, fcal_one hP, fcal_id hP] at a1
    have a2 := fcal_add hP (fun x => (x:ℂ) + (-((mOrd/4 : ℝ):ℂ)) * 1) (fun x => ((mOrd/4 : ℝ):ℂ) * (if 0 ≤ x ∧ x ≤ mOrd/4 then 1 else 0))
    rw [fcal_smul hP, a1] at a2
    unfold lowP; rw [← a2, hS, fcal_mul hP]; refine fcal_ext hP fun i => ?_
    have p := P_spec h i
    rw [← Complex.ofReal_mul]
    by_cases hx : eE _ hP i ≤ mOrd/4
    · rw [if_pos hx, if_pos ⟨p.1, hx⟩, Real.mul_self_sqrt p.1]; ring
    · rw [if_neg hx, if_neg (fun h => hx h.2), Real.mul_self_sqrt (by linarith)]; push_cast; ring
  have b := evsq Ss v
  have e2 : (ev v (S * S)).re = (ev v (Bᴴ * B)).re - mOrd/4 + mOrd/4 * (ev v (lowP B)).re := by
    rw [e]; unfold ev; rw [act_add, act_add, act_smul, act_smul, act_one, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]
    simp only [Complex.add_re, Complex.re_ofReal_mul]; simp; ring
  rw [e2] at b; nlinarith [sq_nonneg ‖act S v‖]
end G

section M
variable {D : Local} (hD : D.Good)
include hD
/-- joint eigenbasis of `H_μ`, `N_↑`, `N_↓` and the translations -/
lemma jbasis {L : ℕ} [NeZero L] (hL : Even L) (ε μ : ℝ) : ∃ (k : ℕ) (χ : Fin k → Vec (Fock L)), Orthonormal ℂ χ ∧ (∀ v, v ∈ Submodule.span ℂ (Set.range χ)) ∧
    ∀ i, (∃ z : ℂ, act (Hmu D L ε μ) (χ i) = z • χ i) ∧ (∃ a b : ℤ, Cnts (χ i) a b) ∧ IsMom L (χ i) := by
  set 𝒯 : Set (FOp L) := {A | A ∈ TF L ∨ A = Hmu D L ε μ ∨ A = Nup (Site L) ∨ A = Ndn (Site L)} with h𝒯
  have hH := Hmu_herm D L ε μ
  have hc := Hmu_cons hD L ε μ
  have c1 : Hmu D L ε μ * Nup (Site L) = Nup (Site L) * Hmu D L ε μ := hc.h fun p => (p.1 : ℂ)
  have c2 : Hmu D L ε μ * Ndn (Site L) = Ndn (Site L) * Hmu D L ε μ := hc.h fun p => (p.2 : ℂ)
  have c3 : (Nup (Site L)) * Ndn (Site L) = Ndn (Site L) * Nup (Site L) := by unfold Nup Ndn; rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext s; ring
  have s1 : (Nup (Site L))ᴴ = Nup (Site L) := by unfold Nup; rw [diagonal_conjTranspose]; congr 1; funext s; simp
  have s2 : (Ndn (Site L))ᴴ = Ndn (Site L) := by unfold Ndn; rw [diagonal_conjTranspose]; congr 1; funext s; simp
  have tf : ∀ A ∈ TF L, A * Hmu D L ε μ = Hmu D L ε μ * A ∧ A * Nup (Site L) = Nup (Site L) * A ∧ A * Ndn (Site L) = Ndn (Site L) * A := by
    rintro _ ⟨a, rfl | rfl⟩
    · exact ⟨(cj_comm (TT_im a).u2 (cov_Hmu hD (shift_aut a) (TT_im a) ε μ)).1, im_cons (TT_im a)⟩
    · refine ⟨(cj_comm (TT_im a).u2 (cov_Hmu hD (shift_aut a) (TT_im a) ε μ)).2, ?_, ?_⟩
      · have := congrArg conjTranspose (im_cons (TT_im a)).1; rw [conjTranspose_mul, conjTranspose_mul, s1] at this; exact this.symm
      · have := congrArg conjTranspose (im_cons (TT_im a)).2; rw [conjTranspose_mul, conjTranspose_mul, s2] at this; exact this.symm
  have cf : CF 𝒯 := by
    constructor
    · rintro A (hA | rfl | rfl | rfl) B (hB | rfl | rfl | rfl)
      · exact TF_cf.comm A hA B hB
      · exact (tf A hA).1
      · exact (tf A hA).2.1
      · exact (tf A hA).2.2
      · exact (tf B hB).1.symm
      · rfl
      · exact c1
      · exact c2
      · exact (tf B hB).2.1.symm
      · exact c1.symm
      · rfl
      · exact c3
      · exact (tf B hB).2.2.symm
      · exact c2.symm
      · exact c3.symm
      · rfl
    · rintro A (hA | rfl | rfl | rfl)
      · exact Or.inl (TF_cf.star A hA)
      · exact Or.inr (Or.inl hH)
      · exact Or.inr (Or.inr (Or.inl s1))
      · exact Or.inr (Or.inr (Or.inr s2))
  obtain ⟨k, χ, ho, hχ, hs⟩ := joint_basis cf ⊤ fun A _ v _ => Submodule.mem_top
  refine ⟨k, χ, ho, fun v => by rw [← hs]; exact Submodule.mem_top, fun i => ?_⟩
  have j := (hχ i).2
  refine ⟨j _ (Or.inr (Or.inl rfl)), ?_, mom_of (ho.1 i) fun A hA => j A (Or.inl hA)⟩
  obtain ⟨z, hz⟩ := j _ (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨w, hw⟩ := j _ (Or.inr (Or.inr (Or.inr rfl)))
  have dg : ∀ (f : Fock L → ℂ) (z : ℂ), act (diagonal f) (χ i) = z • χ i → ∀ s, χ i s ≠ 0 → f s = z := fun f z h s hs => by
    have := congrArg (fun v : Vec (Fock L) => v s) h
    simp only [act_apply, PiLp.smul_apply, smul_eq_mul] at this
    rw [Finset.sum_eq_single s (fun b _ hb => by rw [diagonal_apply_ne _ (Ne.symm hb), zero_mul]) (by simp), diagonal_apply_eq] at this
    exact mul_right_cancel₀ hs this
  have ne : ∃ s, χ i s ≠ 0 := by
    by_contra h; push_neg at h
    have : χ i = 0 := by ext s; exact h s
    have n1 := ho.1 i; rw [this, norm_zero] at n1; exact zero_ne_one n1
  obtain ⟨s0, h0⟩ := ne
  refine ⟨cnt nup s0, cnt ndn s0, fun s hs => ⟨?_, ?_⟩⟩
  · have := (dg _ _ hz s hs).trans (dg _ _ hz s0 h0).symm; exact_mod_cast this
  · have := (dg _ _ hw s hs).trans (dg _ _ hw s0 h0).symm; exact_mod_cast this
omit hD in
lemma diag_ev {n : Type} [Fintype n] [DecidableEq n] {v : Vec n} (h1 : ‖v‖ = 1) {f : n → ℂ} {z : ℂ} (h : ∀ s, v s ≠ 0 → f s = z) : act (diagonal f) v = z • v ∧ ev v (diagonal f) = z := by
  have a : act (diagonal f) v = z • v := by
    ext s; rw [act_apply, Finset.sum_eq_single s (fun b _ hb => by rw [diagonal_apply_ne _ (Ne.symm hb), zero_mul]) (by simp), diagonal_apply_eq]
    show f s * v s = z * v s
    by_cases hz : v s = 0
    · rw [hz, mul_zero, mul_zero]
    · rw [h s hz]
  exact ⟨a, by unfold ev; rw [a, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]; simp⟩
set_option maxHeartbeats 4000000 in
/-- **Lemma H.19** from (H1), (Z1), (H24) and H.16; the constant depends on `D` and the constant of H.16 only -/
theorem H_19_unif (CT3 : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {CT1 K μs e1 e14 e15 e16 c Cβ : ℝ} {L1 L15 L16 : ℕ}, μs ≤ 1 → 0 < c → 0 < e1 → 0 < e14 → 0 < e15 → 0 < e16 →
    H_1 D CT1 μs e1 c Cβ L1 → H_14 D μs e14 → H_15 D CT1 K μs e15 L15 → H_16 D CT3 μs e16 c Cβ L16 →
    ∃ (ε1 : ℝ) (L0 : ℕ), 0 < ε1 ∧ H_19 D C μs ε1 c Cβ L0 := by
  obtain ⟨C3, e3, c3, he3, -, h3⟩ := H_3_proof hD
  have gp := g_pos hD
  set C3' := C3 + 1
  set V := max CT3 1 with hV
  have V1 : 1 ≤ V := le_max_right _ _
  refine ⟨10 * C3' + 10 * V, by positivity, ?_⟩
  intro CT1 K μs e1 e14 e15 e16 c Cβ L1 L15 L16 hμ1 hc p1 p14 p15 p16 h1 h14 h15 h16
  obtain ⟨L14, h14⟩ := h14 1 one_pos
  refine ⟨min (min (min e1 e14) (min e15 e16)) (min e3 1), L1 + L14 + L15 + L16 + 4 + ⌈1/c⌉₊ + ⌈Cβ⌉₊ + ⌈640 / D.g⌉₊, by positivity, fun ε h0 hl L nz hev hL β hA hB μ hμ => ?_⟩
  simp only [lt_min_iff] at hl
  obtain ⟨⟨⟨l1, l14⟩, ⟨l15, l16⟩⟩, ⟨l3, le1⟩⟩ := hl
  have hN := Nn_pos (L := L)
  have hN1 := N1 (L := L) (by omega)
  have Lr : (4:ℝ) + ⌈1/c⌉₊ + ⌈Cβ⌉₊ + ⌈640 / D.g⌉₊ ≤ L := by exact_mod_cast (by omega : 4 + ⌈1/c⌉₊ + ⌈Cβ⌉₊ + ⌈640 / D.g⌉₊ ≤ L)
  have q1 := Nat.le_ceil (1/c); have q2 := Nat.le_ceil Cβ; have q3 := Nat.le_ceil (640 / D.g)
  have q1' : (0:ℝ) ≤ ⌈1/c⌉₊ := Nat.cast_nonneg _; have q2' : (0:ℝ) ≤ ⌈Cβ⌉₊ := Nat.cast_nonneg _; have q3' : (0:ℝ) ≤ ⌈640/D.g⌉₊ := Nat.cast_nonneg _
  have L4 : (4:ℝ) ≤ L := by linarith
  have NL : (L:ℝ) ≤ Nn L := by unfold Nn; nlinarith
  have n1 : 1/c ≤ Nn L := by linarith
  have n2 : Cβ ≤ Nn L := by linarith
  have n3 : 640 / D.g ≤ Nn L := by linarith
  have n4 : 4 ≤ Nn L := by linarith
  have b1 : Nn L ≤ β := by
    rcases hB with h | h
    · exact h.1
    · refine le_trans ?_ h.1
      rw [div_le_iff₀ hc] at n1
      have : Nn L ≤ (Nn L)^2 := by nlinarith
      calc Nn L ≤ (Nn L)^2 * 1 := by linarith
        _ ≤ (Nn L)^2 * (Nn L * c) := mul_le_mul_of_nonneg_left n1 (by positivity)
        _ = _ := by ring
  have b2 : β ≤ (Nn L)^4 := by
    rcases hB with h | h
    · refine h.2.trans ?_
      have : (2:ℝ) ≤ (Nn L)^3 := by
        calc (2:ℝ) ≤ 4^3 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) n4 3
      calc 2 * Nn L ≤ (Nn L)^3 * Nn L := mul_le_mul_of_nonneg_right this hN.le
        _ = _ := by ring
    · refine h.2.trans ?_
      calc _ ≤ Nn L * (Nn L)^3 := mul_le_mul_of_nonneg_right n2 (by positivity)
        _ = _ := by ring
  have βp : 0 < β := hN.trans_le b1
  have hH := Hmu_herm D L ε μ
  set H := Hmu D L ε μ with hHd
  set g := gs H with hg
  have f3 := (h3 ε h0 l3.le L nz hev (by omega) μ (hμ.trans hμ1)).2.2 β βp
  have f14 := h14 ε h0 l14 L nz hev (by omega) β hA b1 b2 μ hμ 1 le_rfl
  have f15 := (h15 ε h0 l15.le L nz hev (by omega) β hA b1 b2 μ hμ fun j => h1 ε h0 l1 L nz hev (by omega) β hA hB μ hμ j _ (Or.inl rfl)).1
  have f16 := h16 ε h0 l16 L nz hev (by omega) β hA hB μ hμ
  rw [← hHd] at f3 f14 f15
  set x := (gib β H (Qop L)).re with hx
  -- the four pieces
  set T1 := H + (-(g:ℂ)) • 1 with hT1
  set T2 := Qop L * Qop L + ((-(2*x) : ℝ):ℂ) • Qop L + ((x^2 : ℝ):ℂ) • 1 with hT2
  set T3 : FOp L := diagonal fun s => if ((1:ℕ):ℝ) ≤ |spinS L s| then 1 else 0 with hT3
  set T4 := lowP (bp D.bF 0 : FOp L) with hT4
  have G1 : (gib β H T1).re ≤ C3' * Nn L / β := by
    rw [hT1, gib_add, gib_smul, gib_one hH, Complex.add_re, mul_one, Complex.neg_re, Complex.ofReal_re]
    have : C3 * Nn L / β ≤ C3' * Nn L / β := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by simp only [C3']; linarith) hN.le) βp.le
    linarith
  have G2 : (gib β H T2).re ≤ V := by
    have e : (gib β H T2).re = VarQ D L β ε μ := by
      rw [hT2, gib_add, gib_add, gib_smul, gib_smul, gib_one hH, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← hx]
      show _ = (gib β H (Qop L * Qop L)).re - x^2
      simp; ring
    have g0 : 0 ≤ Gcost D L β ε μ := Finset.sum_nonneg fun p _ => by
      split_ifs
      · exact le_rfl
      · refine div_nonneg ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have := dG_eq hH β (npt D L β ε μ p); unfold dG at this; rw [this]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun m _ => mul_nonneg (gw_pos hH β i).le (sq_nonneg _)
    rw [e]; exact (by linarith : VarQ D L β ε μ ≤ CT3).trans (le_max_left _ _)
  have G3 : (gib β H T3).re ≤ 1/10 := by
    refine (le_of_eq ?_).trans (f14.trans ?_)
    · unfold PrS; rfl
    · have u : 5 ≤ β * uStar D ε := by
        have a : D.g / 128 ≤ uStar D ε := by
          unfold uStar; refine div_le_div_of_nonneg_left gp.le (by positivity) ?_
          have : ε^2 ≤ 1 := pow_le_one₀ h0.le le1.le
          linarith
        have b : 5 = 640 / D.g * (D.g / 128) := by field_simp; norm_num
        rw [b]; exact mul_le_mul (n3.trans b1) a (by positivity) βp.le
      have e1 : Real.exp (-(β * uStar D ε * (1:ℕ))) ≤ Real.exp (-5) := Real.exp_le_exp.mpr (by push_cast; linarith)
      have e2 : Real.exp (-5) ≤ 1/40 := by
        rw [Real.exp_neg, inv_eq_one_div]; refine one_div_le_one_div_of_le (by norm_num) ?_
        have a := Real.add_one_le_exp (1:ℝ); have b : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        have c : (2.5:ℝ) ≤ Real.exp 1 := by
          have := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1 by norm_num) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
        rw [b]; refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) c 5); norm_num
      exact (mul_le_mul_of_nonneg_left (e1.trans e2) (by norm_num)).trans (by norm_num)
  have G4 : (gib β H T4).re ≤ 1/20 := by
    refine (le_of_eq ?_).trans (f15.trans ?_)
    · rfl
    · rw [inv_eq_one_div]; refine one_div_le_one_div_of_le (by norm_num) ?_
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) n4 4); norm_num
  set al := β / (10 * C3' * Nn L) with hal
  have C3p : 0 < C3' := by simp only [C3']; linarith
  have alp : 0 < al := by positivity
  set T := (al:ℂ) • T1 + (((10 * V)⁻¹ : ℝ):ℂ) • T2 + T3 + (2:ℝ) • T4 with hT
  have GT : (gib β H T).re < 1 := by
    have e : T = (al:ℂ) • T1 + (((10 * V)⁻¹ : ℝ):ℂ) • T2 + T3 + ((2:ℝ):ℂ) • T4 := by rw [hT]; congr 1
    rw [e, gib_add, gib_add, gib_add, gib_smul, gib_smul, gib_smul, Complex.add_re, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have a1 : al * (gib β H T1).re ≤ 1/10 := by
      refine (mul_le_mul_of_nonneg_left G1 alp.le).trans (le_of_eq ?_); rw [hal]; field_simp
    have a2 : (10 * V)⁻¹ * (gib β H T2).re ≤ 1/10 := by
      refine (mul_le_mul_of_nonneg_left G2 (by positivity)).trans (le_of_eq ?_); field_simp
    linarith
  obtain ⟨k, χ, ho, hs, hχ⟩ := jbasis hD hev ε μ
  obtain ⟨i, E, hE, hlt⟩ := pick hH ho hs (fun i => (hχ i).1) β GT
  have v1 := ho.1 i
  obtain ⟨a, b, hab⟩ := (hχ i).2.1
  set v := χ i
  have q : ∀ s, v s ≠ 0 → (qtot L s : ℂ) = ((((a:ℝ) + b)/2 - Nn L : ℝ):ℂ) := fun s hs => by
    obtain ⟨x1, x2⟩ := hab s hs
    have x1' : (cnt nup s : ℝ) = a := by exact_mod_cast x1
    have x2' : (cnt ndn s : ℝ) = b := by exact_mod_cast x2
    unfold qtot; rw [x1', x2']
  have sp : ∀ s, v s ≠ 0 → spinS L s = (a:ℝ) - b := fun s hs => by
    obtain ⟨x1, x2⟩ := hab s hs
    have x1' : (cnt nup s : ℝ) = a := by exact_mod_cast x1
    have x2' : (cnt ndn s : ℝ) = b := by exact_mod_cast x2
    unfold spinS; rw [x1', x2']
  set y := ((a:ℝ) + b)/2 - Nn L with hy
  have Qv := diag_ev v1 q
  have E1 : (ev v T1).re = E - g := by
    rw [hT1]; unfold ev; rw [act_add, act_smul, act_one, hE, inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, v1]; simp; ring
  have E2 : (ev v T2).re = (y - x)^2 := by
    have : act (Qop L) v = (y:ℂ) • v := Qv.1
    rw [hT2]; unfold ev; rw [act_add, act_add, act_mul, this, act_vsmul, this, act_smul, this, act_smul, act_one]
    simp only [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, v1]
    have : ((y:ℂ) * ((y:ℂ) * (((1:ℝ):ℂ))^2) + ((-(2*x) : ℝ):ℂ) * ((y:ℂ) * (((1:ℝ):ℂ))^2) + ((x^2 : ℝ):ℂ) * (((1:ℝ):ℂ))^2) = (((y-x)^2 : ℝ):ℂ) := by push_cast; ring
    exact (congrArg Complex.re this).trans (Complex.ofReal_re _)
  have E3 : (ev v T3).re = if (1:ℝ) ≤ |(a:ℝ) - b| then 1 else 0 := by
    have := (diag_ev v1 (f := fun s => if ((1:ℕ):ℝ) ≤ |spinS L s| then 1 else 0) (z := if (1:ℝ) ≤ |(a:ℝ) - b| then 1 else 0) fun s hs => by show (if ((1:ℕ):ℝ) ≤ |spinS L s| then (1:ℂ) else 0) = _; rw [sp s hs, Nat.cast_one]).2
    rw [hT3, this]; split_ifs <;> simp
  have E4 := low_nn (bp D.bF 0 : FOp L) v
  have ge : 0 ≤ E - g := by
    have := gs_le H v v1; have e : (ev v H).re = E := by unfold ev; rw [hE, inner_smul_right, inner_self_eq_norm_sq_to_K, v1]; simp
    rw [e] at this; linarith
  have eT : (ev v T).re = al * (E - g) + (10*V)⁻¹ * (y-x)^2 + (if (1:ℝ) ≤ |(a:ℝ) - b| then 1 else 0) + 2 * (ev v T4).re := by
    have e : T = (al:ℂ) • T1 + (((10 * V)⁻¹ : ℝ):ℂ) • T2 + T3 + ((2:ℝ):ℂ) • T4 := by rw [hT]; congr 1
    rw [e, ← E1, ← E2, ← E3]; unfold ev
    rw [act_add, act_add, act_add, act_smul, act_smul, act_smul, inner_add_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, Complex.add_re, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rw [eT] at hlt
  have r1 : 0 ≤ al * (E - g) := mul_nonneg alp.le ge
  have r2 : 0 ≤ (10*V)⁻¹ * (y-x)^2 := by positivity
  have eqab : a = b := by
    by_contra hne
    have : (1:ℝ) ≤ |(a:ℝ) - b| := by
      have h : 1 ≤ |a - b| := Int.one_le_abs (sub_ne_zero.mpr hne)
      exact_mod_cast h
    rw [if_pos this] at hlt; linarith
  have r3 : (0:ℝ) ≤ (if (1:ℝ) ≤ |(a:ℝ) - b| then 1 else 0) := by split_ifs <;> norm_num
  subst eqab
  refine ⟨v, E, a, v1, hE, hab, (hχ i).2.2, ?_, ?_, ?_⟩
  · have h2 : (y-x)^2 < 10*V := by
      have : (10*V)⁻¹ * (y-x)^2 < 1 := by linarith
      rwa [inv_mul_lt_iff₀ (by positivity), mul_one] at this
    have ey : (a:ℝ) - Nn L = y := by rw [hy]; ring
    rw [ey]; refine (abs_le_of_sq_le_sq (h2.le.trans (by have := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 10*V by linarith) (show (0:ℝ) ≤ 10*V by linarith); rw [pow_two]; linarith)) (by linarith) : |y - x| ≤ 10 * V).trans (by linarith)
  · have h2 : al * (E - g) < 1 := by linarith
    have : E - g ≤ 10 * C3' * Nn L / β := by
      rw [le_div_iff₀ βp]; rw [hal, div_mul_eq_mul_div, div_lt_one (by positivity)] at h2; linarith
    refine this.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hN.le) βp.le)
  · exact low_P ((inst hD).le _ (inst hD).b) v1 (by linarith)
/-- **Lemma H.19** from (H1), (Z1), (H24) and H.16 -/
theorem H_19_of {CT1 CT3 K μs e1 e14 e15 e16 c Cβ : ℝ} {L1 L15 L16 : ℕ} (hμ1 : μs ≤ 1) (hc : 0 < c) (p1 : 0 < e1) (p14 : 0 < e14) (p15 : 0 < e15) (p16 : 0 < e16)
    (h1 : H_1 D CT1 μs e1 c Cβ L1) (h14 : H_14 D μs e14) (h15 : H_15 D CT1 K μs e15 L15) (h16 : H_16 D CT3 μs e16 c Cβ L16) :
    ∃ (C ε1 : ℝ) (L0 : ℕ), 0 ≤ C ∧ 0 < ε1 ∧ H_19 D C μs ε1 c Cβ L0 := by
  obtain ⟨C, hC, h⟩ := H_19_unif hD CT3
  obtain ⟨ε1, L0, a, b⟩ := h hμ1 hc p1 p14 p15 p16 h1 h14 h15 h16
  exact ⟨C, ε1, L0, hC, a, b⟩
end M
#print axioms H_19_of
end FH.HX
