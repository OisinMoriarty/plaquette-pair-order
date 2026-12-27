/-
FH.HX_H4: **Lemma H.4** (corrected statement `H_4'`) and **Lemma H.5** for every good `D`: `H_4_proof`, `H_5_proof`.
(H7) is obtained from (H6) with a cutoff `ψ`: `φψ = 0`, `ψφ' = φ'` give `φ W φ' = (-1)^K φ ad_ψ^K(W) φ'`, in place of the inverse of `T ↦ P_> T - T P_<`.
-/
import FH.HX_Q
import FH.HX_H3

open Matrix Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

/-! ## the class of normalised sums is an instance -/
section S
lemma nF_e {L : ℕ} [NeZero L] (x : Site L) : (nF x : FOp L) = emb x (diagonal fun s : Loc => ((((nup s : ℝ) + ndn s) / 2 - 1 : ℝ) : ℂ)) := by
  ext s s'
  unfold nF; rw [emb_entry]
  by_cases h : s = s'
  · subst h; simp
  · rw [diagonal_apply_ne _ h]; split_ifs with h2
    · rw [diagonal_apply_ne]; intro hx; apply h; funext y; by_cases hy : y = x
      · rw [hy, hx]
      · exact h2 y hy
    · rfl
lemma EvL_smul {O : Matrix Loc Loc ℂ} (h : EvL O) (z : ℂ) : EvL (z • O) := fun s s' hs => h s s' (right_ne_zero_of_mul (by simpa using hs))
lemma EvL_one : EvL (1 : Matrix Loc Loc ℂ) := fun s s' h => by
  by_cases e : s = s'
  · rw [e]
  · exact absurd (one_apply_ne e) h
lemma EvL_mul {A B : Matrix Loc Loc ℂ} (hA : EvL A) (hB : EvL B) : EvL (A * B) := fun s s' h => by
  rw [mul_apply] at h; obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (hA s t (left_ne_zero_of_mul ht)).trans (hB t s' (right_ne_zero_of_mul ht))
/-- site algebra -/
def SA (D : Local) {L : ℕ} [NeZero L] (x : Site L) : Subalgebra ℂ (FOp L) := Algebra.adjoin ℂ ({D.bF x, (D.bF x)ᴴ, nF x, D.qF x} : Set (FOp L))
variable {D : Local} (hD : D.Good) {L : ℕ} [NeZero L]
lemma SA_b (x : Site L) : D.bF x ∈ SA D x := Algebra.subset_adjoin (by simp)
lemma SA_bs (x : Site L) : (D.bF x)ᴴ ∈ SA D x := Algebra.subset_adjoin (by simp)
include hD
/-- elements of the site algebra are even one-site operators -/
lemma site_alg {x : Site L} {m : FOp L} (h : m ∈ SA D x) : ∃ O, EvL O ∧ m = emb x O := by
  unfold SA at h
  induction h using Algebra.adjoin_induction with
  | mem m hm =>
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨_, ev_b hD, rfl⟩
    · exact ⟨_, ev_b' hD, by unfold Local.bF; rw [emb_star, kb_star]⟩
    · exact ⟨_, ev_diag _, nF_e x⟩
    · exact ⟨_, ev_qloc hD, qF_emb hD x⟩
  | algebraMap r => exact ⟨r • 1, EvL_smul EvL_one r, by rw [emb_smul, emb_one, Algebra.algebraMap_eq_smul_one]⟩
  | add a b _ _ ha hb => obtain ⟨A, a1, rfl⟩ := ha; obtain ⟨B, b1, rfl⟩ := hb; exact ⟨A + B, a1.add b1, (emb_add _ _ _).symm⟩
  | mul a b _ _ ha hb => obtain ⟨A, a1, rfl⟩ := ha; obtain ⟨B, b1, rfl⟩ := hb; exact ⟨A * B, EvL_mul a1 b1, emb_mul _ _ _⟩
lemma bs_q (x : Site L) : (D.bF x : FOp L)ᴴ * D.qF x = 0 ∧ D.qF x * (D.bF x : FOp L)ᴴ = 0 := by
  have a := congrArg conjTranspose (q_b hD (S := Site L) x); have b := congrArg conjTranspose (b_q hD (S := Site L) x)
  rw [conjTranspose_mul, qF_star, conjTranspose_zero] at a b; exact ⟨a, b⟩
omit hD in
/-- the class -/
def NS (D : Local) (L : ℕ) [NeZero L] : Set (FOp L) := {U | NormSum D 1 U}
omit hD in
lemma card_N : ((Finset.univ : Finset (Site L)).card : ℝ) = Nn L := by
  rw [Finset.card_univ, Fintype.card_prod, ZMod.card]; unfold Nn; push_cast; ring
theorem inst : Inst (Fock L) (NS D L) (Nn L)⁻¹ (bp D.bF 0) := by
  have hN := Nn_pos (L := L)
  have nN : ‖((Nn L)⁻¹ : ℂ)‖ = (Nn L)⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hN.le]
  have c1 : ∀ x : Site L, ‖conj (chi 0 x)‖ ≤ 1 := fun x => by rw [RCLike.norm_conj, chi_symm, chi_zero, norm_one]
  refine ⟨(inv_pos.mpr hN).le, ?_, ?_, ?_, ?_⟩
  · rintro M ⟨c, m, hc, hm, rfl⟩
    refine (opN_smul' _ _).trans ?_
    rw [nN, inv_mul_le_iff₀ hN, mul_one]
    refine (opN_sum _ _).trans ((Finset.sum_le_sum fun x _ => (opN_smul' _ _).trans (mul_le_one₀ (hc x) (opN_nonneg _) (hm x).2.2)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_N]
  · rintro M ⟨c, m, hc, hm, rfl⟩ M' ⟨c', m', hc', hm', rfl⟩
    refine ⟨((Nn L)⁻¹ : ℂ) • ∑ x, (c x * c' x) • ((1/2:ℂ) • brk (m x) (m' x)), ⟨fun x => c x * c' x, fun x => (1/2:ℂ) • brk (m x) (m' x), fun x => by rw [norm_mul]; exact mul_le_one₀ (hc x) (norm_nonneg _) (hc' x), fun x => ⟨?_, ?_, ?_⟩, rfl⟩, ?_⟩
    · exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (hm x).1 (hm' x).1) (Subalgebra.mul_mem _ (hm' x).1 (hm x).1)) _
    · have a := (hm x).2.1; have b := (hm' x).2.1
      rw [smul_mul_assoc, mul_smul_comm]; congr 1; unfold brk
      rw [sub_mul, mul_sub, mul_assoc, b, ← mul_assoc, a, mul_assoc, mul_assoc (m' x), a, ← mul_assoc (m' x), b, mul_assoc (D.qF x)]
    · refine (opN_smul' _ _).trans ?_
      have := brk_opN (m x) (m' x); have h2 := mul_le_one₀ (hm x).2.2 (opN_nonneg _) (hm' x).2.2
      rw [show ‖(1/2:ℂ)‖ = 1/2 by norm_num]; linarith
    · have cm : ∀ x y, x ≠ y → brk (m x) (m' y) = 0 := fun x y h => by
        obtain ⟨O, -, e⟩ := site_alg hD (hm x).1; obtain ⟨O', -, e'⟩ := site_alg hD (hm' y).1
        unfold brk; rw [e, e', emb_comm h, sub_self]
      have e : brk (((Nn L)⁻¹ : ℂ) • ∑ x, c x • m x) (((Nn L)⁻¹ : ℂ) • ∑ x, c' x • m' x) = ((Nn L)⁻¹ : ℂ) • ((Nn L)⁻¹ : ℂ) • ∑ x, (c x * c' x) • brk (m x) (m' x) := by
        have s1 : ∀ (A B : FOp L) (z w : ℂ), brk (z • A) (w • B) = (z * w) • brk A B := fun A B z w => by unfold brk; rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm w z, smul_sub]
        rw [s1, smul_smul]; congr 1
        rw [brk_suml]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [brk_sumr, Finset.sum_eq_single x]
        · exact s1 _ _ _ _
        · intro y _ hy; rw [s1, cm x y (Ne.symm hy), smul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [e, smul_comm ((2 * (Nn L)⁻¹ : ℝ) : ℂ)]; congr 1
      simp only [smul_comm _ (1/2:ℂ)]; rw [← Finset.smul_sum, smul_smul]; congr 1; push_cast; ring
  · exact ⟨fun x => conj (chi 0 x), D.bF, c1, fun x => ⟨SA_b x, by rw [b_q hD, q_b hD], bF_opN hD x⟩, rfl⟩
  · refine ⟨fun x => star (conj (chi 0 x)), fun x => (D.bF x)ᴴ, fun x => by rw [norm_star]; exact c1 x, fun x => ⟨SA_bs x, by rw [(bs_q hD x).1, (bs_q hD x).2], (opN_star_le _).trans (bF_opN hD x)⟩, ?_⟩
    unfold bp; rw [conjTranspose_smul, conjTranspose_sum]; congr 1
    · rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    · exact Finset.sum_congr rfl fun x _ => conjTranspose_smul _ _
omit hD in
/-- a normalised sum with bound `C0` is a multiple of one with bound 1 -/
lemma NS_scale {C0 : ℝ} {U : FOp L} (h : NormSum D C0 U) : ∃ M ∈ NS D L, U = ((max C0 1 : ℝ):ℂ) • M := by
  obtain ⟨c, m, hc, hm, rfl⟩ := h
  have p : 0 < max C0 1 := lt_max_of_lt_right one_pos
  refine ⟨_, ⟨c, fun x => ((max C0 1 : ℝ):ℂ)⁻¹ • m x, hc, fun x => ⟨Subalgebra.smul_mem _ (hm x).1 _, by rw [smul_mul_assoc, mul_smul_comm, (hm x).2.1], ?_⟩, rfl⟩, ?_⟩
  · refine (opN_smul' _ _).trans ?_
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg p.le, inv_mul_le_iff₀ p, mul_one]; exact (hm x).2.2.trans (le_max_left _ _)
  · rw [smul_comm]; congr 1; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_comm (c x), smul_smul, mul_inv_cancel₀ (by exact_mod_cast p.ne'), one_smul]

/-! ## blocks -/
omit hD in
/-- supported in `X`: commutes with the even one-site operators outside -/
def Loc' (X : Finset (Site L)) (A : FOp L) : Prop := ∀ y ∉ X, ∀ O, EvL O → A * emb y O = emb y O * A
omit hD in
lemma locE {X : Finset (Site L)} {A : FOp L} (h : EvenOn' X A) : Loc' X A := fun y hy O hO => evenOn'_emb h hy hO
theorem blockQ {X : Finset (Site L)} : ∀ (k : ℕ) {A : FOp L}, Loc' X A → X.Nonempty → Q (NS D L) (Nn L)⁻¹ k ((2 * X.card)^k * opN A) A
  | 0, A, _, _ => by rw [pow_zero, one_mul]; exact le_refl (opN A)
  | k+1, A, h, hX => by
    have hN := Nn_pos (L := L)
    have c1 : (1:ℝ) ≤ X.card := by exact_mod_cast hX.card_pos
    refine ⟨le_mul_of_one_le_left (opN_nonneg _) (one_le_pow₀ (by linarith)), ?_⟩
    rintro M ⟨c, m, hc, hm, rfl⟩
    have e : brk (((Nn L)⁻¹ : ℂ) • ∑ x, c x • m x) A = ((Nn L)⁻¹ : ℂ) • ∑ x ∈ X, c x • brk (m x) A := by
      have s1 : ∀ (B : FOp L) (z : ℂ), brk (z • B) A = z • brk B A := fun B z => by unfold brk; rw [smul_mul_assoc, mul_smul_comm, smul_sub]
      rw [s1, brk_suml, ← Finset.sum_subset (Finset.subset_univ X)]
      · simp only [s1]
      · intro y _ hy; obtain ⟨O, hO, e⟩ := site_alg hD (hm y).1
        rw [s1]; unfold brk; rw [e, h y hy O hO, sub_self, smul_zero]
    rw [e]
    have k0 : 0 ≤ (Nn L)⁻¹ := (inv_pos.mpr hN).le
    refine ((Q.sum X fun x hx => ((blockQ k (A := brk (m x) A) (fun y hy O hO => ?_) hX).mono k0 (c' := (2 * X.card)^k * (2 * opN A)) ?_).smul (c x)).smul _).mono k0 ?_
    · obtain ⟨O', -, e⟩ := site_alg hD (hm x).1
      have hxy : x ≠ y := fun e => hy (e ▸ hx)
      have a := h y hy O hO; have b := emb_comm hxy O' O
      unfold brk; rw [e, sub_mul, mul_sub, mul_assoc, a, ← mul_assoc, b, mul_assoc, mul_assoc A, b, ← mul_assoc A, a, mul_assoc (emb y O)]
    · refine mul_le_mul_of_nonneg_left ((brk_opN _ _).trans ?_) (by positivity)
      have := mul_le_mul_of_nonneg_right (hm x).2.2 (opN_nonneg A); linarith
    · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hN.le]
      have : ∑ x ∈ X, ‖c x‖ * ((2 * (X.card:ℝ))^k * (2 * opN A)) ≤ X.card * ((2 * (X.card:ℝ))^k * (2 * opN A)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (by have := opN_nonneg A; positivity) (hc x)
      calc _ ≤ (Nn L)⁻¹ * (X.card * ((2 * (X.card:ℝ))^k * (2 * opN A))) := mul_le_mul_of_nonneg_left this k0
        _ = _ := by rw [pow_succ]; ring
end S

/-! ## the class `𝒩` -/
/-- size and outer bracket, with one constant -/
def OK (D : Local) (L : ℕ) [NeZero L] (k : ℕ) (C : ℝ) (U : FOp L) : Prop :=
  Q (NS D L) (Nn L)⁻¹ k C U ∧ ∀ (c : ℝ) (T : FOp L), Q (NS D L) (Nn L)⁻¹ (k+1) c T → Q (NS D L) (Nn L)⁻¹ k (C * (c * (Nn L)⁻¹)) (brk U T)
section N
variable {D : Local} (hD : D.Good)
lemma kN {L : ℕ} [NeZero L] : 0 ≤ (Nn L)⁻¹ := (inv_pos.mpr Nn_pos).le
lemma OK.mono {L : ℕ} [NeZero L] {k : ℕ} {C C' : ℝ} {U : FOp L} (h : OK D L k C U) (hc : C ≤ C') : OK D L k C' U :=
  ⟨h.1.mono kN hc, fun c T hT => (h.2 c T hT).mono kN (mul_le_mul_of_nonneg_right hc (mul_nonneg hT.nn kN))⟩
lemma OK.mul {L : ℕ} [NeZero L] {k : ℕ} {C C' : ℝ} {U V : FOp L} (h : OK D L k C U) (h' : OK D L k C' V) : OK D L k (3 * 2^k * (C * C')) (U * V) := by
  have p : 0 ≤ C * C' := mul_nonneg h.1.nn h'.1.nn
  have q : 0 ≤ 2^k * (C * C') := by positivity
  refine ⟨(h.1.mul kN h'.1).mono kN (by nlinarith), fun c T hT => ?_⟩
  have r : 0 ≤ c * (Nn L)⁻¹ := mul_nonneg hT.nn kN
  rw [brk_mull]
  refine ((h.1.mul kN (h'.2 c T hT)).add ((h.2 c T hT).mul kN h'.1)).mono kN ?_
  have := mul_nonneg q r; nlinarith
include hD
lemma OK_sum (C0 : ℝ) (k : ℕ) {L : ℕ} [NeZero L] {A : FOp L} (h : NormSum D C0 A) : OK D L k (max C0 1 * 2^k) A := by
  obtain ⟨M, hM, rfl⟩ := NS_scale h
  have p : 0 < max C0 1 := lt_max_of_lt_right one_pos
  have n1 : ‖((max C0 1 : ℝ):ℂ)‖ = max C0 1 := by rw [Complex.norm_real, Real.norm_of_nonneg p.le]
  refine ⟨by have := ((inst hD).m k hM).smul ((max C0 1 : ℝ):ℂ); rwa [n1] at this, fun c T hT => ?_⟩
  have e : brk (((max C0 1 : ℝ):ℂ) • M) T = ((max C0 1 : ℝ):ℂ) • brk M T := by unfold brk; rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  rw [e]; have := (hT.2 M hM).smul ((max C0 1 : ℝ):ℂ); rw [n1] at this
  refine this.mono kN ?_
  have r : 0 ≤ c * (Nn L)⁻¹ := mul_nonneg hT.nn kN
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left r (one_le_pow₀ (by norm_num))) p.le
lemma OK_fn {g : ℝ → ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (_ : NeZero L), OK D L k C (fcal (Pop D.bF) fun t => (g t : ℂ)) := by
  obtain ⟨C, C0, h⟩ := fnQ hg k
  exact ⟨C, C0, fun L _ => h (Fock L) (NS D L) (Nn L)⁻¹ (bp D.bF 0) (inst hD)⟩
lemma OK_G {𝒢 : Set (ℝ → ℝ)} (hf : 𝒢.Finite) (hs : ∀ g ∈ 𝒢, SmoothCpt g) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ 𝒢, ∀ (L : ℕ) (_ : NeZero L), OK D L k C (fcal (Pop D.bF) fun t => (g t : ℂ)) := by
  classical
  have h : ∀ g : ℝ → ℝ, ∃ C : ℝ, 0 ≤ C ∧ (g ∈ 𝒢 → ∀ (L : ℕ) (_ : NeZero L), OK D L k C (fcal (Pop D.bF) fun t => (g t : ℂ))) := fun g => by
    by_cases hg : g ∈ 𝒢
    · obtain ⟨C, C0, h⟩ := OK_fn hD (hs g hg).1 k; exact ⟨C, C0, fun _ => h⟩
    · exact ⟨0, le_rfl, fun h => absurd h hg⟩
  choose C C0 hC using h
  refine ⟨∑ g ∈ hf.toFinset, C g, Finset.sum_nonneg fun g _ => C0 g, fun g hg L _ => (hC g hg L _).mono ?_⟩
  exact Finset.single_le_sum (f := C) (fun g _ => C0 g) (hf.mem_toFinset.mpr hg)
lemma OK_InN (C0 : ℝ) {𝒢 : Set (ℝ → ℝ)} (hf : 𝒢.Finite) (hs : ∀ g ∈ 𝒢, SmoothCpt g) (k : ℕ) : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (_ : NeZero L) (U : FOp L), InN D C0 𝒢 i U → OK D L k C U := by
  intro i
  induction i with
  | zero =>
    refine ⟨1, zero_le_one, fun L _ U h => ?_⟩
    cases h
    have z : ∀ T : FOp L, brk 1 T = 0 := fun T => by unfold brk; rw [one_mul, mul_one, sub_self]
    have z' : ∀ T : FOp L, brk T 1 = 0 := fun T => by unfold brk; rw [one_mul, mul_one, sub_self]
    refine ⟨?_, fun c T hT => by rw [z]; exact Q.zero.mono kN (mul_nonneg zero_le_one (mul_nonneg hT.nn kN))⟩
    cases k with
    | zero => exact opN_one
    | succ k => exact ⟨opN_one, fun M _ => by rw [z']; exact Q.zero.mono kN (mul_nonneg zero_le_one kN)⟩
  | succ i ih =>
    obtain ⟨C, c0, h⟩ := ih
    obtain ⟨C', c0', h'⟩ := OK_G hD hf hs k
    have p : 0 < max C0 1 := lt_max_of_lt_right one_pos
    refine ⟨3 * 2^k * ((max C0 1 * 2^k + C') * C), by positivity, fun L _ U hU => ?_⟩
    cases hU with
    | sum hU hA => exact ((OK_sum hD C0 k hA).mono (by linarith)).mul (h L _ _ hU)
    | fn hU hg => exact ((h' _ hg L _).mono (by have : 0 ≤ max C0 1 * 2^k := by positivity
                                                linarith)).mul (h L _ _ hU)
lemma OK_N (C0 : ℝ) {𝒢 : Set (ℝ → ℝ)} (hf : 𝒢.Finite) (hs : ∀ g ∈ 𝒢, SmoothCpt g) (m k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (_ : NeZero L) (U : FOp L), (∃ i ≤ m, InN D C0 𝒢 i U) → OK D L k C U := by
  choose C c0 h using OK_InN hD C0 hf hs k
  refine ⟨∑ i ∈ Finset.range (m+1), C i, Finset.sum_nonneg fun i _ => c0 i, fun L _ U ⟨i, hi, hU⟩ => (h i L _ U hU).mono ?_⟩
  exact Finset.single_le_sum (f := C) (fun g _ => c0 g) (Finset.mem_range.mpr (by omega))
/-- iterated brackets -/
lemma iterQ (C0 : ℝ) {𝒢 : Set (ℝ → ℝ)} (hf : 𝒢.Finite) (hs : ∀ g ∈ 𝒢, SmoothCpt g) (m : ℕ) : ∀ l k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (_ : NeZero L) (Us : List (FOp L)), Us.length = l → (∀ U ∈ Us, ∃ i ≤ m, InN D C0 𝒢 i U) →
    ∀ (c : ℝ) (T : FOp L), Q (NS D L) (Nn L)⁻¹ (k+l) c T → Q (NS D L) (Nn L)⁻¹ k (C * (c * (Nn L)⁻¹^l)) (iter Us T) := by
  intro l
  induction l with
  | zero =>
    intro k; refine ⟨1, zero_le_one, fun L _ Us hl _ c T hT => ?_⟩
    rw [List.length_eq_zero_iff.mp hl, pow_zero, mul_one, one_mul]; exact hT
  | succ l ih =>
    intro k
    obtain ⟨C, c0, h⟩ := ih (k+1)
    obtain ⟨C', c0', h'⟩ := OK_N hD C0 hf hs m k
    refine ⟨C' * C, by positivity, fun L _ Us hl hU c T hT => ?_⟩
    obtain ⟨U, Us', rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    have a := h L _ Us' (by simpa using hl) (fun V hV => hU V (List.mem_cons_of_mem _ hV)) c T (by rw [show k + 1 + l = k + (l+1) by ring]; exact hT)
    refine ((h' L _ U (hU U List.mem_cons_self)).2 _ _ a).mono kN (le_of_eq ?_)
    rw [pow_succ]; ring
/-- an operator commuting with the site algebras (elements commuting with `π_x`) commutes with `𝒩` -/
lemma com_N {C0 : ℝ} {𝒢 : Set (ℝ → ℝ)} {L : ℕ} [NeZero L] {Z : FOp L} (hZ : ∀ x, ∀ m ∈ SA D x, m * D.qF x = D.qF x * m → m * Z = Z * m) {i : ℕ} {U : FOp L} (h : InN D C0 𝒢 i U) : U * Z = Z * U := by
  have cs : ∀ {C0 : ℝ} {A : FOp L}, NormSum D C0 A → A * Z = Z * A := by
    rintro C0 A ⟨c, m, hc, hm, rfl⟩
    rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [smul_mul_assoc, mul_smul_comm, hZ x _ (hm x).1 (hm x).2.1]
  have I := inst hD (L := L)
  have cP : (Pop D.bF : FOp L) * Z = Z * Pop D.bF := by unfold Pop; rw [mul_assoc, cs I.b, ← mul_assoc, cs I.bs, mul_assoc]
  induction h with
  | one => rw [one_mul, mul_one]
  | sum hU hA ih => rw [mul_assoc, ih, ← mul_assoc, cs hA, mul_assoc]
  | fn hU hg ih => rw [mul_assoc, ih, ← mul_assoc, fcal_comm (show Herm (Pop D.bF : FOp L) from P_he (bp D.bF 0)) _ cP, mul_assoc]
lemma com_QX {L : ℕ} [NeZero L] (X : Finset (Site L)) (x : Site L) (m : FOp L) (hm : m ∈ SA D x) (hq : m * D.qF x = D.qF x * m) : m * D.QX X = D.QX X * m := by
  obtain ⟨O, -, e⟩ := site_alg hD hm
  have p : ∀ y, m * D.pS y = D.pS y * m := fun y => by
    by_cases h : y = x
    · subst h
      have : (D.pS y : FOp L) = 1 - D.qF y := by unfold Local.qF; abel
      rw [this, mul_sub, sub_mul, hq, mul_one, one_mul]
    · rw [e]; unfold Local.pS; exact emb_comm (Ne.symm h) _ _
  have P : m * D.PX X = D.PX X * m := by
    induction X using Finset.induction_on with
    | empty => rw [PX_emp, mul_one, one_mul]
    | insert y X hy ih => rw [PX_ins hD hy, ← mul_assoc, p, mul_assoc, ih, mul_assoc]
  unfold Local.QX; rw [mul_sub, sub_mul, P, mul_one, one_mul]
end N

/-! ## the cutoff -/
theorem cutoff {φ φ' : ℝ → ℝ} {c0 : ℝ} (h0 : 0 < c0) (h : ∀ s ∈ Function.support φ, ∀ t ∈ Function.support φ', c0 ≤ |s - t|) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ ∀ x, 0 ≤ x → x ≤ 1 → (φ x ≠ 0 → ψ x = 0) ∧ (φ' x ≠ 0 → ψ x = 1) := by
  classical
  set w := c0 / 3 with hw
  have w0 : 0 < w := by positivity
  let a : ℕ → ℝ := fun j => ((j:ℝ) - 1) * w
  let η : ℕ → ℝ → ℝ := fun j x => stp ((x - a j) / w) - stp ((x - a (j+1)) / w)
  have as : ∀ j, a (j+1) = a j + w := fun j => by simp only [a]; push_cast; ring
  have ηs : ∀ j x, η j x ≠ 0 → a j ≤ x ∧ x ≤ a j + 2 * w := fun j x hx => by
    constructor
    · by_contra hc; push_neg at hc; apply hx; simp only [η]
      rw [stp_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) w0.le), stp_zero (div_nonpos_of_nonpos_of_nonneg (by rw [as]; linarith) w0.le), sub_zero]
    · by_contra hc; push_neg at hc; apply hx; simp only [η]
      rw [stp_one (by rw [le_div_iff₀ w0]; linarith), stp_one (by rw [le_div_iff₀ w0, as]; linarith), sub_self]
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / w + 1)
  have hM' : 1 ≤ a M := by
    have : 1 / w < (M:ℝ) - 1 := by linarith
    rw [div_lt_iff₀ w0] at this; exact this.le
  let I := (Finset.range M).filter fun j => ∃ t, φ' t ≠ 0 ∧ a j ≤ t ∧ t ≤ a j + 2 * w
  refine ⟨fun x => ∑ j ∈ I, η j x, ?_, fun x x0 x1 => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · refine ContDiff.sum fun j _ => ?_
    exact (stp_smooth.comp ((contDiff_id.sub contDiff_const).div_const _)).sub (stp_smooth.comp ((contDiff_id.sub contDiff_const).div_const _))
  · refine Finset.sum_eq_zero fun j hj => ?_
    by_contra hne
    obtain ⟨-, t, ht, t1, t2⟩ := Finset.mem_filter.mp hj
    obtain ⟨u1, u2⟩ := ηs j x hne
    have := h x hx t ht
    have : |x - t| ≤ 2 * w := by rw [abs_le]; constructor <;> linarith
    linarith
  · show ∑ j ∈ I, η j x = 1
    have e : ∑ j ∈ I, η j x = ∑ j ∈ Finset.range M, η j x := Finset.sum_subset (Finset.filter_subset _ _) fun j hj hn => by
      by_contra hne; exact hn (Finset.mem_filter.mpr ⟨hj, x, hx, ηs j x hne⟩)
    rw [e]
    have tl : ∀ m : ℕ, ∑ j ∈ Finset.range m, η j x = stp ((x - a 0) / w) - stp ((x - a m) / w) := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; simp only [η]; ring
    rw [tl, stp_one (by rw [le_div_iff₀ w0]; simp only [a]; push_cast; linarith), stp_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) w0.le), sub_zero]

/-- `φ W φ' = (-1)^K φ ad_ψ^K(W) φ'` -/
lemma sep {n : Type} [Fintype n] [DecidableEq n] {F F' Ψ : Matrix n n ℂ} (h1 : F * Ψ = 0) (h2 : Ψ * F' = F') : ∀ (K : ℕ) (W : Matrix n n ℂ),
    F * iter (List.replicate K Ψ) W * F' = ((-1:ℂ))^K • (F * W * F')
  | 0, W => by simp [iter]
  | K+1, W => by
    have : iter (List.replicate (K+1) Ψ) W = brk Ψ (iter (List.replicate K Ψ) W) := by rw [List.replicate_succ]; rfl
    rw [this]; unfold brk
    rw [mul_sub, sub_mul, ← mul_assoc F Ψ, h1, zero_mul, zero_mul, zero_sub, ← mul_assoc, mul_assoc _ Ψ, h2, sep h1 h2 K W, pow_succ, mul_neg_one, neg_smul]

lemma sandw {n : Type*} [Fintype n] [DecidableEq n] {U T q : Matrix n n ℂ} (u : U * q = q * U) (h : T = q * T * q) : brk U T = q * brk U T * q := by
  have a : q * (U * T) * q = U * T := by
    calc _ = U * (q * T * q) := by rw [← mul_assoc, ← u]; simp only [mul_assoc]
      _ = _ := by rw [← h]
  have b : q * (T * U) * q = T * U := by
    calc _ = (q * T * q) * U := by rw [mul_assoc, mul_assoc, u]; simp only [mul_assoc]
      _ = _ := by rw [← h]
  unfold brk; rw [mul_sub, sub_mul, a, b]
lemma zp {L : ℕ} [NeZero L] (k : ℕ) : (Nn L)^(-(k:ℤ)) = (Nn L)⁻¹^k := by rw [zpow_neg, zpow_natCast, inv_pow]

/-- **Lemma H.4** (corrected statement `H_4'`) -/
theorem H_4_proof {D : Local} (hD : D.Good) : H_4' D := by
  intro C0 𝒢 m hf hs
  refine ⟨fun k => ?_, ?_, fun φ φ' c0 hφ hφ' h0 hsep K => ?_⟩
  · obtain ⟨C, c0, h⟩ := iterQ hD C0 hf hs m k 0
    refine ⟨C * 2^k + 1, fun L _ _ X A hA Us hl hU => ⟨?_, fun hq => ?_⟩⟩
    · rw [zp]
      have a0 := opN_nonneg A; have k0 := kN (L := L)
      rcases X.eq_empty_or_nonempty with rfl | hX
      · rcases Us with _ | ⟨U, Us⟩
        · simp only [List.length_nil] at hl; subst hl
          show opN A ≤ _; simp; nlinarith
        · have ck : k ≠ 0 := by rw [← hl]; simp
          have com : ∀ V ∈ U :: Us, V * A = A * V := fun V hV => by
            obtain ⟨i, -, hi⟩ := hU V hV
            exact com_N hD (fun x m hm _ => by obtain ⟨O, hO, e⟩ := site_alg hD hm; rw [e]; exact ((locE hA) x (Finset.notMem_empty _) O hO).symm) hi
          have z : ∀ (Us : List (FOp L)) (V : FOp L), (∀ W ∈ V :: Us, W * A = A * W) → iter (V :: Us) A = 0 := by
            intro Us
            induction Us with
            | nil => intro V h; show brk V A = 0; unfold brk; rw [h V List.mem_cons_self, sub_self]
            | cons W Us ih => intro V h; show brk V (iter (W :: Us) A) = 0; rw [ih W fun Z hZ => h Z (List.mem_cons_of_mem _ hZ)]; unfold brk; simp
          rw [z Us U com, opN_zero']; simp [ck]
      · have q := h L _ Us hl hU _ A (by rw [zero_add]; exact blockQ hD k (locE hA) hX)
        refine q.op.trans ?_
        rw [mul_pow]
        have : 0 ≤ (X.card:ℝ)^k * opN A * (Nn L)⁻¹^k := by positivity
        calc _ = C * 2^k * ((X.card:ℝ)^k * opN A * (Nn L)⁻¹^k) := by ring
          _ ≤ (C * 2^k + 1) * ((X.card:ℝ)^k * opN A * (Nn L)⁻¹^k) := by linarith
          _ = _ := by ring
    · have cq : ∀ U ∈ Us, U * D.QX X = D.QX X * U := fun U hU' => by obtain ⟨i, -, hi⟩ := hU U hU'; exact com_N hD (fun x m hm h => com_QX hD X x m hm h) hi
      clear hl hU
      induction Us with
      | nil => exact hq
      | cons U Us ih =>
        have i1 := ih fun V hV => cq V (List.mem_cons_of_mem _ hV)
        have u := cq U List.mem_cons_self
        show brk U (iter Us A) = D.QX X * brk U (iter Us A) * D.QX X
        exact sandw u i1
  · obtain ⟨C1, c1, h1⟩ := OK_N hD C0 hf hs m 1
    obtain ⟨C2, c2, h2⟩ := OK_N hD C0 hf hs m 0
    refine ⟨C2 * C1, fun L _ _ U U' hU hU' => ?_⟩
    have := ((h2 L _ U hU).2 _ _ (h1 L _ U' hU').1).op
    rw [div_eq_mul_inv, mul_assoc]; exact this
  · obtain ⟨ψ, sψ, hψ⟩ := cutoff h0 hsep
    have gf : ({ψ * fun x => stp (x+2) * stp (3-x)} : Set (ℝ → ℝ)).Finite := Set.finite_singleton _
    set ψ' : ℝ → ℝ := fun x => ψ x * (stp (x+2) * stp (3-x)) with hψ'
    have cs : HasCompactSupport ψ' := by
      refine HasCompactSupport.intro (K := Set.Icc (-2) 3) isCompact_Icc fun x hx => ?_
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx; simp only [hψ']
      rcases hx with hx | hx
      · rw [stp_zero (show x+2 ≤ 0 by linarith)]; simp
      · rw [stp_zero (show 3-x ≤ 0 by linarith)]; simp
    have sψ' : SmoothCpt ψ' := ⟨sψ.mul ((stp_smooth.comp (contDiff_id.add contDiff_const)).mul (stp_smooth.comp (contDiff_const.sub contDiff_id))), cs⟩
    have ψe : ∀ x, 0 ≤ x → x ≤ 1 → ψ' x = ψ x := fun x h0 h1 => by simp only [hψ']; rw [stp_one (by linarith), stp_one (by linarith)]; ring
    obtain ⟨C, c, h⟩ := iterQ hD C0 (Set.finite_singleton ψ') (by rintro g rfl; exact sψ') 1 K 0
    obtain ⟨C1, c1, h1⟩ := OK_N hD C0 hf hs m K
    obtain ⟨B, b, hB⟩ := OK_fn hD hφ.1 0
    obtain ⟨B', b', hB'⟩ := OK_fn hD hφ'.1 0
    refine ⟨B * C * (2^K * (2^K * (C1 * 2^K) * C1)) * B', fun L _ _ X A U U' hA hU hU' hX => ?_⟩
    rw [zp]
    set F := fcal (Pop D.bF : FOp L) fun t => (φ t : ℂ) with hF
    set F' := fcal (Pop D.bF : FOp L) fun t => (φ' t : ℂ) with hF'
    set Ψ := fcal (Pop D.bF : FOp L) fun t => (ψ' t : ℂ) with hΨ
    have hP : Herm (Pop D.bF : FOp L) := P_he (bp D.bF 0)
    have sp : ∀ i, 0 ≤ eE _ hP i ∧ eE _ hP i ≤ 1 := P_spec ((inst hD).le _ (inst hD).b)
    have a1 : F * Ψ = 0 := by
      rw [hF, hΨ, fcal_mul hP, fcal_ext hP (g := fun _ => 0) fun i => ?_, fcal_def hP]
      · simp
      · rw [ψe _ (sp i).1 (sp i).2]
        by_cases hz : φ (eE _ hP i) = 0
        · rw [hz]; simp
        · rw [(hψ _ (sp i).1 (sp i).2).1 hz]; simp
    have a2 : Ψ * F' = F' := by
      rw [hF', hΨ, fcal_mul hP]; refine fcal_ext hP fun i => ?_
      rw [ψe _ (sp i).1 (sp i).2]
      by_cases hz : φ' (eE _ hP i) = 0
      · rw [hz]; simp
      · rw [(hψ _ (sp i).1 (sp i).2).2 hz]; simp
    have q := ((((h1 L _ U hU).1.mul kN (blockQ hD K (locE hA) hX))).mul kN (h1 L _ U' hU').1)
    have q2 := (h L _ (List.replicate K Ψ) (List.length_replicate) (fun V hV => by
      rw [List.eq_of_mem_replicate hV]; exact ⟨1, le_rfl, by have := InN.fn (D := D) (C0 := C0) (𝒢 := {ψ'}) (L := L) InN.one (Set.mem_singleton ψ'); rwa [mul_one] at this⟩) _ _ (by rw [zero_add]; exact q)).op
    have s := sep a1 a2 K (U * A * U')
    have e : F * (U * A * U') * F' = ((-1:ℂ))^K • (F * iter (List.replicate K Ψ) (U * A * U') * F') := by
      rw [s, smul_smul, ← mul_pow]; norm_num
    rw [e]
    refine (opN_smul' _ _).trans ?_
    rw [norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have f1 : opN F ≤ B := (hB L _).1.op
    have f2 : opN F' ≤ B' := (hB' L _).1.op
    refine (opN_mul _ _).trans ((mul_le_mul ((opN_mul _ _).trans (mul_le_mul f1 q2 (opN_nonneg _) b)) f2 (opN_nonneg _) (mul_nonneg b ((opN_nonneg _).trans q2))).trans (le_of_eq ?_))
    rw [mul_pow]; ring
#print axioms H_4_proof
end FH.HX
