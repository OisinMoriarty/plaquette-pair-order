/-
FH.I_App: applications inside Part I of the working text.md.
* `HInput_of`: H.1 + H.21 give the inputs of I.0 (existence of an allowed `β ≍ N³` included).
* `I_4_of`: Lemma I.4 from (H1), with the Hermiticity of `H_μ` proved.
(Lemmas I.11 and I.12 as applications: FH/I_Seed.lean.)
-/
import FH.I_Chain

open Matrix Filter Topology
open scoped ComplexConjugate Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HI

/-! ## The inputs from Part H -/
/-- Corollary G.11 for `[cN³, CN³]`: for large `L` this interval contains an allowed `β`. -/
theorem exists_beta (D : Local) (hτ : 0 < D.τ) {c Cβ : ℝ} (hc : 0 < c) (hcC : c < Cβ) (L : ℕ)
    (hL : 1 + ⌈2 * D.τ / (Cβ - c)⌉₊ ≤ L) : ∃ β, Allowed D.τ L β ∧ BHigh c Cβ L β := by
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hLc : 2 * D.τ / (Cβ - c) ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
  have hd : 0 < Cβ - c := by linarith
  have hN1 : 1 ≤ Nn L := by unfold Nn; nlinarith
  have hstep : D.τ * (2 * L) ≤ (Cβ - c) * (Nn L)^3 := by
    rw [div_le_iff₀ hd] at hLc
    have h5 : (L:ℝ)^2 ≤ (Nn L)^3 := by
      have := pow_le_pow_right₀ hN1 (show 1 ≤ 3 by norm_num)
      rwa [pow_one] at this
    calc D.τ * (2 * L) = (2 * D.τ) * L := by ring
      _ ≤ (L * (Cβ - c)) * L := mul_le_mul_of_nonneg_right hLc (by linarith)
      _ = (Cβ - c) * (L:ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 hd.le
  have hsp : 0 < D.τ * (2 * L) := by positivity
  set k := ⌈c * (Nn L)^3 / (D.τ * (2 * L))⌉₊
  have hkpos : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hk1 : c * (Nn L)^3 / (D.τ * (2 * L)) ≤ k := Nat.le_ceil _
  have hk2 : (k:ℝ) < c * (Nn L)^3 / (D.τ * (2 * L)) + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [div_le_iff₀ hsp] at hk1
  have hk2' : (k:ℝ) * (D.τ * (2 * L)) < c * (Nn L)^3 + D.τ * (2 * L) := by
    have := mul_lt_mul_of_pos_right hk2 hsp
    rwa [add_mul, div_mul_cancel₀ _ hsp.ne', one_mul] at this
  exact ⟨D.τ * (2 * L * k), ⟨k, hkpos, rfl⟩, by linarith, by linarith⟩

/-- H.1 and H.21 on a common window `μs ≤ 1` give `HInput`.  Both are applied at the same `β`. -/
theorem HInput_of (D : Local) (hτ : 0 < D.τ) {CT Ctr μs ε1 ε3 c Cβ : ℝ} {L1 L3 : ℕ} (hc : 0 < c) (hcC : c < Cβ)
    (hμs : μs ≤ 1) (h1 : H_1 D CT μs ε1 c Cβ L1) (h21 : H_21 D Ctr μs ε3 c Cβ L3) :
    HInput D CT Ctr c Cβ (min ε1 ε3) := by
  intro ε h0 hl
  simp only [lt_min_iff] at hl
  refine ⟨L1 + L3 + (1 + ⌈2 * D.τ / (Cβ - c)⌉₊), fun L nz hev hL => ?_⟩
  obtain ⟨β, hA, hB⟩ := exists_beta D hτ hc hcC L (by omega)
  obtain ⟨μ, hμ, ht⟩ := h21 ε h0 hl.2.le L nz hev (by omega) _ hA hB
  exact ⟨μ, hμ.le.trans hμs, ⟨_, hA, hB, fun j => h1 ε h0 hl.1 L nz hev (by omega) _ hA (Or.inr hB) μ hμ.le j _ (Or.inl rfl)⟩, ht⟩

/-! ## Hermiticity -/
section Herm
variable {n : Type*} [Fintype n] [DecidableEq n]
lemma Herm.add {A B : Matrix n n ℂ} (hA : Herm A) (hB : Herm B) : Herm (A + B) := by
  unfold Herm at *; rw [conjTranspose_add, hA, hB]
lemma Herm.sub {A B : Matrix n n ℂ} (hA : Herm A) (hB : Herm B) : Herm (A - B) := by
  unfold Herm at *; rw [conjTranspose_sub, hA, hB]
lemma Herm.neg {A : Matrix n n ℂ} (hA : Herm A) : Herm (-A) := by
  unfold Herm at *; rw [conjTranspose_neg, hA]
lemma Herm.rsmul {A : Matrix n n ℂ} (hA : Herm A) (r : ℝ) : Herm ((r:ℂ) • A) := by
  unfold Herm at *; rw [conjTranspose_smul, hA]; simp
lemma Herm.sum {ι : Type*} (s : Finset ι) {A : ι → Matrix n n ℂ} (h : ∀ i, Herm (A i)) : Herm (∑ i ∈ s, A i) := by
  unfold Herm at *; rw [conjTranspose_sum]; exact Finset.sum_congr rfl fun i _ => h i
lemma herm_one : Herm (1 : Matrix n n ℂ) := conjTranspose_one
lemma herm_symm (A : Matrix n n ℂ) : Herm (A + Aᴴ) := by
  unfold Herm; rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]
lemma herm_self (A : Matrix n n ℂ) : Herm (Aᴴ * A) := by
  unfold Herm; rw [conjTranspose_mul, conjTranspose_conjTranspose]
lemma Herm.conj {A : Matrix n n ℂ} (hA : Herm A) (U : Matrix n n ℂ) : Herm (U * A * Uᴴ) := by
  unfold Herm at *; rw [conjTranspose_mul, conjTranspose_mul, hA, conjTranspose_conjTranspose, mul_assoc]
lemma herm_diag (d : n → ℝ) : Herm (diagonal fun i => (d i : ℂ)) := by
  unfold Herm; rw [diagonal_conjTranspose]; congr 1; funext i; simp
lemma ex_lower {ρ : Matrix n n ℂ} (h : IsState ρ) (H : Matrix n n ℂ) (m : ℝ)
    (hm : ∀ v : Vec n, ‖v‖ = 1 → m ≤ (ev v H).re) : m ≤ (ex ρ H).re := by
  refine le_trans ?_ (ex_ge_gs h H)
  have hne : Nonempty n := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have := h.tr; simp [trace] at this
  have hh := h.herm
  exact le_csInf ⟨_, eV ρ hh hne.some, eV_norm ρ hh _, rfl⟩ (by rintro r ⟨v, hv, rfl⟩; exact hm v hv)
lemma ex_self_nonneg {ρ : Matrix n n ℂ} (h : IsState ρ) (A : Matrix n n ℂ) : 0 ≤ (ex ρ (Aᴴ * A)).re := by
  refine ex_lower h _ 0 fun v _ => ?_
  rw [ev, act_mul, ← inner_act, conjTranspose_conjTranspose]
  have := inner_self_nonneg (𝕜 := ℂ) (x := act A v); simpa using this
end Herm

section Num
variable {S : Type*} [Fintype S] [DecidableEq S]
lemma emb_ne {V : Type*} [Fintype V] [DecidableEq V] {x : S} {O : Matrix V V ℂ} {t s : S → V} (h : emb x O t s ≠ 0) :
    O (t x) (s x) ≠ 0 ∧ ∀ y, y ≠ x → t y = s y := by
  unfold emb prodEmb at h
  rw [Finset.prod_ne_zero_iff] at h
  refine ⟨by simpa using h x (Finset.mem_univ _), fun y hy => ?_⟩
  have := h y (Finset.mem_univ _)
  simp only [if_neg hy, one_apply] at this
  by_contra hne; rw [if_neg hne] at this; exact this rfl

/-- `c†c` is diagonal in the occupation basis -/
lemma num_diag (o : S → ℕ) (x : S) (m : LMode) : ∃ d : (S → Loc) → ℂ, (cOp o x m)ᴴ * cOp o x m = diagonal d := by
  refine ⟨fun s => ((cOp o x m)ᴴ * cOp o x m) s s, ?_⟩
  ext s s'
  by_cases h : s = s'
  · subst h; simp
  · rw [diagonal_apply_ne _ h, mul_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_contra hne
    have key : ∀ r, cOp o x m t r ≠ 0 → r x m = true ∧ t x = Function.update (r x) m false ∧ ∀ y, y ≠ x → t y = r y := by
      intro r hr
      unfold cOp at hr
      rw [diagonal_mul] at hr
      obtain ⟨h1, h2⟩ := emb_ne (right_ne_zero_of_mul hr)
      unfold cLoc at h1
      by_cases hc : r x m = true ∧ t x = Function.update (r x) m false
      · exact ⟨hc.1, hc.2, h2⟩
      · rw [if_neg hc] at h1; exact absurd rfl h1
    have h1 := key s (by intro h0; apply hne; rw [conjTranspose_apply, h0]; simp)
    have h2 := key s' (by intro h0; apply hne; rw [h0]; simp)
    apply h
    funext y
    by_cases hy : y = x
    · subst hy
      funext m'
      by_cases hm : m' = m
      · subst hm; rw [h1.1, h2.1]
      · have e1 := congrFun h1.2.1 m'
        have e2 := congrFun h2.2.1 m'
        rw [Function.update_of_ne hm] at e1 e2
        rw [← e1, ← e2]
    · rw [← h1.2.2 y hy, ← h2.2.2 y hy]

lemma hRaw_herm (o : S → ℕ) (x : S) : Herm (hRaw o x) := by
  unfold hRaw
  refine Herm.add (Herm.neg (Herm.sum _ fun j => Herm.sum _ fun σ => herm_symm _)) ?_
  have : (2:ℂ) = ((2:ℝ):ℂ) := by norm_num
  rw [this]
  refine Herm.rsmul (Herm.sum _ fun j => ?_) 2
  obtain ⟨d, hd⟩ := num_diag o x (j,true)
  obtain ⟨d', hd'⟩ := num_diag o x (j,false)
  have a1 := herm_self (cOp o x (j,true))
  have a2 := herm_self (cOp o x (j,false))
  unfold Herm at *
  rw [conjTranspose_mul, a1, a2, hd, hd', diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; funext i; ring

lemma Wop_herm (o : S → ℕ) (r : ℝ) (x y : S) : Herm (Wop o r x y) := by
  unfold Wop
  exact Herm.neg (Herm.sum _ fun i => Herm.sum _ fun j => Herm.sum _ fun σ => (herm_symm _).rsmul _)
end Num

section Tor
variable (D : Local) (L : ℕ) [NeZero L]
lemma Hel_herm (ε : ℝ) : Herm (Hel D L ε) :=
  Herm.add (Herm.sum _ fun x => hRaw_herm _ x) ((Herm.sum _ fun e => Wop_herm _ _ _ _).rsmul ε)
lemma Qop_herm : Herm (Qop L) := herm_diag _
/-- `H_μ` is Hermitian -/
theorem Hmu_herm (ε μ : ℝ) : Herm (Hmu D L ε μ) := by
  unfold Hmu Hhat
  refine Herm.sub (Herm.rsmul (Herm.sub (Herm.conj (Herm.sub (Herm.sub (Hel_herm D L ε) (herm_one.rsmul _)) ((Qop_herm L).rsmul _)) _)
    (Herm.rsmul (Herm.add (herm_one.rsmul _) ((Qop_herm L).rsmul _)) _)) _) ((Qop_herm L).rsmul _)

variable {L} {C : Type*} [Fintype C] [DecidableEq C]
lemma two_herm {H : Matrix C C ℂ} (hH : Herm H) : Herm (two H) := by
  unfold two l1 l2 Herm at *
  rw [conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, hH]
lemma Jj_herm (b : Site L → Matrix C C ℂ) (j : Bool) : Herm (Jj b j) := by
  unfold Jj
  refine Herm.sum _ fun x => ?_
  unfold Je Herm
  simp only [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
  rw [show star Complex.I = -Complex.I from Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
end Tor

/-! ## Lemma I.4 -/
lemma form_ge_gs {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (v : Vec n) : gs H * ‖v‖^2 ≤ (ev v H).re := by
  by_cases hv : v = 0
  · subst hv; simp [ev, act]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1 := gs_le H (((‖v‖⁻¹ : ℝ) : ℂ) • v) (by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne'])
  rw [ev, act_vsmul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v‖)
  have h3 : ‖v‖⁻¹ * ‖v‖⁻¹ * (inner ℂ v (act H v)).re * ‖v‖^2 = (inner ℂ v (act H v)).re := by field_simp
  rw [h3] at h2; exact h2

lemma card_fock (L : ℕ) [NeZero L] : (Fintype.card (Fock L) : ℝ) = 256 ^ (L^2) := by
  have h1 : Fintype.card (Fock L) = 256 ^ (L^2) := by
    simp [Fintype.card_bool, ZMod.card]; ring_nf
  rw [h1]; norm_num

lemma hN_sq {L : ℕ} (hp : 0 < Nn L) : Nn L * (hN L)^2 = (Nn L)^(-(1/2):ℝ) := by
  unfold hN
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
  nth_rewrite 1 [← Real.rpow_one (Nn L)]
  rw [← Real.rpow_add hp]; norm_num

theorem I_4_of (D : Local) {CT c Cβ : ℝ} (hc : 0 < c) : I_4 D CT c Cβ (CT + 1) (⌈16 / c⌉₊ + 1) := by
  intro ε _ L nz _ hL μ hT j v
  obtain ⟨β, -, hB, hj⟩ := hT
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hLc : 16 / c ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
  have hNL : (L:ℝ) ≤ Nn L := by unfold Nn; nlinarith
  have hp : 0 < Nn L := by linarith
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) hB.1
  set H := Hmu D L ε μ
  have hH : Herm H := Hmu_herm D L ε μ
  set M := two H - (hN L : ℂ) • Jj D.bF j
  have hM : Herm M := (two_herm hH).sub ((Jj_herm _ _).rsmul _)
  have h1 := lower_of_pf hM hβ v
  have h2 := pf_le_of_lower hH hβ.le (form_ge_gs H)
  rw [card_fock] at h2
  have hp1 := pf_pos hM β
  have hp2 := pf_pos hH β
  have h3 : β⁻¹ * Real.log (pf β M / (pf β H)^2) ≤ CT * Nn L * (hN L)^2 := hj j
  rw [Real.log_div hp1.ne' (by positivity), Real.log_pow] at h3
  have h4 : Real.log (pf β H) ≤ Nn L * Real.log 256 - β * gs H := by
    have := Real.log_le_log hp2 h2
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at this
    have e : ((L^2 : ℕ) : ℝ) = Nn L := by unfold Nn; push_cast; rfl
    rw [e] at this; linarith
  have hlog : Real.log 256 ≤ 8 := by
    have : (256:ℝ) = 2^8 := by norm_num
    rw [this, Real.log_pow]; have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); norm_num at this ⊢; linarith
  have h5 : β⁻¹ * Real.log (pf β M) ≤ CT * Nn L * (hN L)^2 + 2 * (β⁻¹ * (Nn L * 8)) - 2 * gs H := by
    have a : β⁻¹ * Real.log (pf β H) ≤ β⁻¹ * (Nn L * 8) - gs H := by
      have : β⁻¹ * Real.log (pf β H) ≤ β⁻¹ * (Nn L * 8 - β * gs H) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (inv_pos.mpr hβ).le
      rw [mul_sub, inv_mul_cancel_left₀ hβ.ne'] at this; exact this
    push_cast at h3; rw [mul_sub] at h3; linarith
  have h6 : 2 * (β⁻¹ * (Nn L * 8)) ≤ Nn L * (hN L)^2 := by
    rw [hN_sq hp]
    have a : β⁻¹ ≤ (c * (Nn L)^3)⁻¹ := inv_anti₀ (by positivity) hB.1
    have b : 2 * (β⁻¹ * (Nn L * 8)) ≤ 16 / c * ((Nn L)^2)⁻¹ := by
      calc _ ≤ 2 * ((c * (Nn L)^3)⁻¹ * (Nn L * 8)) := by gcongr
        _ = _ := by field_simp; ring
    have d : 16 / c * ((Nn L)^2)⁻¹ ≤ (Nn L)⁻¹ := by
      calc _ ≤ Nn L * ((Nn L)^2)⁻¹ := by gcongr; linarith
        _ = _ := by field_simp
    have e : (Nn L)⁻¹ ≤ (Nn L)^(-(1/2):ℝ) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  have hsplit : two (H - (gs H : ℂ) • 1) - (hN L : ℂ) • Jj D.bF j = M - ((2 * gs H : ℝ) : ℂ) • 1 := by
    simp only [M, two, l1, l2]
    rw [show (H - (gs H : ℂ) • (1 : FOp L)) ⊗ₖ (1 : FOp L) = H ⊗ₖ 1 - (gs H : ℂ) • 1 by
        rw [sub_eq_add_neg, add_kronecker, ← neg_smul, smul_kronecker, one_kronecker_one, neg_smul, ← sub_eq_add_neg],
      show (1 : FOp L) ⊗ₖ (H - (gs H : ℂ) • (1 : FOp L)) = 1 ⊗ₖ H - (gs H : ℂ) • 1 by
        rw [sub_eq_add_neg, kronecker_add, ← neg_smul, kronecker_smul, one_kronecker_one, neg_smul, ← sub_eq_add_neg]]
    rw [show ((2 * gs H : ℝ) : ℂ) = (gs H : ℂ) + gs H by push_cast; ring, add_smul]; abel
  rw [hsplit]
  have hev : (ev v (M - ((2 * gs H : ℝ) : ℂ) • 1)).re = (ev v M).re - 2 * gs H * ‖v‖^2 := by
    rw [ev, act_sub, act_smul, act_one, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul,
      inner_self_eq_norm_sq_to_K]
    congr 2; norm_cast
  rw [hev]
  have h7 : β⁻¹ * Real.log (pf β M) + 2 * gs H ≤ (CT + 1) * Nn L * (hN L)^2 := by linarith
  have := mul_le_mul_of_nonneg_right h7 (sq_nonneg ‖v‖)
  linarith

#print axioms HInput_of
#print axioms I_4_of
end FH.HI
