/-
FH.HX_XX: brackets with the density modes `n_p` of the electron model (`brN`): `[n_p, H]` is of size `|p|` (connected letters, charge conservation), as used in (H41).
-/
import FH.HX_XW
import FH.HX_XN

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX

section S
variable {D : Local} (hD : D.Good) {L : ℕ} [NeZero L]
include hD
lemma b_rel (x : HI.Site L) : (D.bF x : FOp L) * (D.bF x)ᴴ * D.bF x = D.bF x ∧ (D.bF x : FOp L) * D.bF x = 0 := by
  unfold Local.bF; rw [emb_star, kb_star, emb_mul, emb_mul, emb_mul, k44 hD, k22 hD, k42 hD]
  exact ⟨rfl, by ext s s'; rw [emb_entry]; simp⟩
lemma nF_bs (x : HI.Site L) : (nF x : FOp L) * (D.bF x)ᴴ = (D.bF x)ᴴ ∧ (D.bF x : FOp L)ᴴ * nF x = 0 := by
  have pb : D.pS x * (D.bF x)ᴴ = (D.bF x : FOp L)ᴴ := by have := congrArg conjTranspose (b_p hD (S := HI.Site L) x); rwa [conjTranspose_mul, pS_star] at this
  have bp : (D.bF x : FOp L)ᴴ * D.pS x = (D.bF x)ᴴ := by have := congrArg conjTranspose (p_b hD (S := HI.Site L) x); rwa [conjTranspose_mul, pS_star] at this
  have h := b_rel hD (L := L) x
  have h1 := congrArg conjTranspose h.1; have h2 := congrArg conjTranspose h.2
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at h1; rw [conjTranspose_mul, conjTranspose_zero] at h2
  constructor
  · rw [← pb, ← mul_assoc, (nF_p hD x).1, mul_assoc]; rw [pb]; exact h1
  · rw [← bp, mul_assoc, (nF_p hD x).2, ← mul_assoc, h2, zero_mul]
/-- the electron model as a system with densities -/
@[reducible] def sysN (ε μ : ℝ) : SysN L (Fock L) where
  toSys := sysF hD ε μ
  nx := nF
  nx_h := nF_hm
  nx_cc := nF_cc
  nx_le := nF_le
  nx_bs := fun x => (nF_bs hD x).1
  bs_nx := fun x => (nF_bs hD x).2
  nx_c := fun x z h => by show nF x * (D.bF z)ᴴ = (D.bF z)ᴴ * (nF x : FOp L); unfold Local.bF; rw [nF_e, emb_star]; exact emb_comm h _ _
  nx_U := fun a x => by
    have := cov_nF (TT_im (L := L) (-a)) x
    refine this.trans ?_; congr 1; show x + -a = x - a; abel
  nx_N := Qop_sum
/-- density mode -/
def nF' (L : ℕ) [NeZero L] (p : HI.Site L) : FOp L := ((Nn L)⁻¹ : ℂ) • ∑ x, conj (chi p x) • nF x
lemma nF_q (x : HI.Site L) : (nF x : FOp L) * D.qF x = D.qF x * nF x := by
  have d := n_diff hD (L := L) x
  have e : (nF x : FOp L) = (D.bF x)ᴴ * D.bF x + D.qF x * nF x * D.qF x := by rw [← d]; abel
  have a : (nF x : FOp L) * D.qF x = D.qF x * nF x * D.qF x := by
    calc (nF x : FOp L) * D.qF x = ((D.bF x)ᴴ * D.bF x + D.qF x * nF x * D.qF x) * D.qF x := congrArg (· * D.qF x) e
      _ = _ := by rw [add_mul, mul_assoc _ (D.bF x), b_q hD, mul_zero, zero_add, mul_assoc _ (D.qF x) (D.qF x), qF_sq hD]
  have b : D.qF x * (nF x : FOp L) = D.qF x * nF x * D.qF x := by
    calc D.qF x * (nF x : FOp L) = D.qF x * ((D.bF x)ᴴ * D.bF x + D.qF x * nF x * D.qF x) := congrArg (D.qF x * ·) e
      _ = _ := by rw [mul_add, ← mul_assoc (D.qF x) (D.bF x)ᴴ, (bs_q hD x).2, zero_mul, zero_add, mul_assoc (D.qF x) (nF x), ← mul_assoc (D.qF x) (D.qF x) (nF x * _), qF_sq hD]
  exact a.trans b.symm
lemma nF_NS (p : HI.Site L) : ∃ M ∈ NS D L, nF' L p = (3:ℂ) • M := by
  have h : NormSum D 3 (nF' L p) := ⟨fun x => conj (chi p x), fun x => nF x, fun x => by rw [RCLike.norm_conj, chi_n1], fun x => ⟨Algebra.subset_adjoin (by simp), nF_q hD x, nF_le x⟩, rfl⟩
  obtain ⟨M, hM, e⟩ := NS_scale h
  exact ⟨M, hM, by rw [e]; norm_num⟩
lemma cm_NS {M : FOp L} (h : M ∈ NS D L) : Cm D M := by
  have a : InN D 1 ∅ 1 (M * 1 : FOp L) := .sum .one h
  rw [mul_one] at a; exact cm_N hD a
omit hD in
lemma Cm.smul {U : FOp L} (h : Cm D U) (z : ℂ) : Cm D (z • U) := ⟨fun X => by rw [smul_mul_assoc, mul_smul_comm, h.X], fun x A a b c => by rw [smul_mul_assoc, mul_smul_comm, h.o x A a b c]⟩
lemma cm_n (p : HI.Site L) : Cm D (nF' L p) := by obtain ⟨M, hM, e⟩ := nF_NS hD p; rw [e]; exact (cm_NS hD hM).smul _
/-- a bracket with a density mode costs `3κ` -/
lemma Q.nb {k : ℕ} {c : ℝ} {T : FOp L} (h : Q (NS D L) (Nn L)⁻¹ (k+1) c T) (p : HI.Site L) : Q (NS D L) (Nn L)⁻¹ k (3 * (c * (Nn L)⁻¹)) (brk (nF' L p) T) := by
  obtain ⟨M, hM, e⟩ := nF_NS hD p
  have : brk (nF' L p) T = (3:ℂ) • brk M T := by rw [e]; unfold brk; rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  rw [this]; have := (h.2 M hM).smul (3:ℂ); rwa [show ‖(3:ℂ)‖ = 3 by norm_num] at this
/-- **`[n_p, A]` for a letter `A` on a connected set that conserves the charge** -/
lemma RQ {X : Finset (HI.Site L)} {A : FOp L} (l : Loc' X A) (ne : X.Nonempty) (cn : Cn X) (q : A * Qop L = Qop L * A) (p : HI.Site L) :
    Q (NS D L) (Nn L)⁻¹ 1 (12 * pinf p * (Nn L)⁻¹ * ((X.card:ℝ)^6 * opN A)) (brk (nF' L p) A) := by
  obtain ⟨x0, h0⟩ := ne
  have k0 : 0 ≤ (Nn L)⁻¹ := kN
  have p0 : 0 ≤ pinf p := (abs_nonneg _).trans (le_max_left _ _)
  have c1 : (1:ℝ) ≤ X.card := by exact_mod_cast Finset.card_pos.mpr ⟨x0, h0⟩
  have out : ∀ x ∉ X, brk (nF x) A = 0 := fun x hx => by unfold brk; rw [nF_e, l x hx _ (ev_diag _), sub_self]
  have e : brk (nF' L p) A = ((Nn L)⁻¹ : ℂ) • ∑ x ∈ X, (conj (chi p x) - conj (chi p x0)) • brk (nF x) A := by
    have z : ∑ x ∈ X, brk (nF x) A = 0 := by
      rw [Finset.sum_subset (Finset.subset_univ X) fun x _ hx => out x hx, ← brk_suml, ← Qop_sum]; unfold brk; rw [q, sub_self]
    have s1 : brk (nF' L p) A = ((Nn L)⁻¹ : ℂ) • ∑ x, conj (chi p x) • brk (nF x) A := by
      unfold nF'; rw [show ∀ (B : FOp L) (z : ℂ), brk (z • B) A = z • brk B A from fun B z => by unfold brk; rw [smul_mul_assoc, mul_smul_comm, smul_sub], brk_suml]; congr 1
      exact Finset.sum_congr rfl fun x _ => by unfold brk; rw [smul_mul_assoc, mul_smul_comm, smul_sub]
    rw [s1]; congr 1
    simp only [sub_smul]; rw [Finset.sum_sub_distrib, ← Finset.smul_sum, z, smul_zero, sub_zero]
    exact (Finset.sum_subset (Finset.subset_univ X) fun x _ hx => by rw [out x hx, smul_zero]).symm
  have b : ∀ x ∈ X, Q (NS D L) (Nn L)⁻¹ 1 ((2 * X.card)^1 * (6 * opN A)) (brk (nF x) A) := fun x hx => by
    refine (blockQ hD 1 (A := brk (nF x) A) (fun y hy O hO => ?_) ⟨x0, h0⟩).mono k0 (mul_le_mul_of_nonneg_left ((brk_opN _ _).trans ?_) (by positivity))
    · have hxy : x ≠ y := fun e => hy (e ▸ hx)
      have a := l y hy O hO; have b := fun O' => emb_comm (S := HI.Site L) (V := Loc) hxy O' O
      unfold brk; rw [nF_e, sub_mul, mul_sub, mul_assoc, a, ← mul_assoc, b, mul_assoc, mul_assoc A, b, ← mul_assoc A, a, mul_assoc (emb y O)]
    · have := mul_le_mul_of_nonneg_right (nF_le x) (opN_nonneg A); linarith
  rw [e]
  refine ((Q.sum X fun x hx => (b x hx).smul _).smul _).mono k0 ?_
  rw [nNi]
  have d : ∀ x ∈ X, ‖conj (chi p x) - conj (chi p x0)‖ * ((2 * (X.card:ℝ))^1 * (6 * opN A)) ≤ X.card * pinf p * ((2 * (X.card:ℝ))^1 * (6 * opN A)) := fun x hx => by
    refine mul_le_mul_of_nonneg_right ?_ (by have := opN_nonneg A; positivity)
    rw [← map_sub, RCLike.norm_conj]; exact cn.diam h0 hx p
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum d) k0).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have : (X.card:ℝ)^3 ≤ (X.card:ℝ)^6 := pow_le_pow_right₀ c1 (by norm_num)
  have := mul_le_mul_of_nonneg_right this (opN_nonneg A)
  calc _ = 12 * pinf p * (Nn L)⁻¹ * ((X.card:ℝ)^3 * opN A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
end S

section B
variable {D : Local} (hD : D.Good)
include hD
set_option maxHeartbeats 2000000 in
/-- **brackets for (H41)**, uniform in `ε`, `μ`, `L`, the momentum and the state -/
theorem brN : ∃ c ε1 : ℝ, 1 ≤ c ∧ 0 < ε1 ∧ ε1 ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L → ∀ μ, |μ| ≤ 1 → ∀ ρ : FOp L, IsState ρ → ∀ V : FOp L,
    let H := Hmu D L ε μ; let κ := (Nn L)⁻¹; let b : FOp L := bp D.bF 0
    sn ρ (brk H b * V) ≤ c * Zs D ε ρ V ∧ sn ρ (brk b (brk H bᴴ) * V) ≤ c * κ * Zs D ε ρ V ∧ sn ρ (brk bᴴ (brk H b) * V) ≤ c * κ * Zs D ε ρ V ∧
    (∀ q, sn ρ (brk (nF' L q) (brk H bᴴ) * V) ≤ c * κ * Zs D ε ρ V) ∧
    ∀ p, sn ρ (brk (nF' L p) H * V) ≤ c * pinf p * Zs D ε ρ V ∧ sn ρ (brk b (brk (nF' L p) H) * V) ≤ c * pinf p * κ * Zs D ε ρ V ∧
      ∀ q, sn ρ (brk (nF' L q) (brk (nF' L p) H) * V) ≤ c * pinf p * κ * Zs D ε ρ V := by
  obtain ⟨C1, ε1, hC1, he1, he1', HB⟩ := Hmu_Bqc hD
  refine ⟨1 + C1 * 100, ε1, by nlinarith, he1, he1', fun ε e0 el L nz hev hL4 μ hμ ρ st V => ?_⟩
  intro H κ b
  have hN := Nn_pos (L := L)
  have k0 : 0 ≤ κ := kN
  have kn : κ * Nn L = 1 := inv_mul_cancel₀ hN.ne'
  have I := inst hD (L := L)
  have Z0 : 0 ≤ Zs D ε ρ V := by unfold Zs; have := sn_nn (ρ := ρ) V; positivity
  -- transfer
  have tr : ∀ (Ψ : FOp L →ₗ[ℂ] FOp L) (u : ℝ), 0 ≤ u → (∀ x A, EvenOn' {x} A → A * Qop L = Qop L * A → A = D.qF x * A * D.qF x → Ψ A = 0) →
      (∀ X A, Loc' X A → X.Nonempty → Cn X → A * Qop L = Qop L * A → opN (Ψ A) ≤ 100 * u * κ * ((X.card:ℝ)^6 * opN A)) →
      (∀ X A, A = D.QX X * A * D.QX X → Ψ A = D.QX X * Ψ A * D.QX X) → sn ρ (Ψ H * V) ≤ (1 + C1 * 100) * u * Zs D ε ρ V := fun Ψ u u0 a1 a2 a3 => by
    have b := sn_Bq hD st (by positivity) (HB ε e0 el L nz hev hL4 μ hμ Ψ (100 * u * κ) (by positivity) a1 a2 a3) V
    refine b.trans ?_
    have t1 : C1 * (100 * u * κ) * Nn L = C1 * 100 * u := by calc _ = C1 * 100 * u * (κ * Nn L) := by ring
                                                         _ = _ := by rw [kn, mul_one]
    have t2 : C1 * (100 * u * κ) / ε * Real.sqrt (Nn L) * Real.sqrt (fS D ρ V) = C1 * 100 * u * (κ / ε * Real.sqrt (Nn L) * Real.sqrt (fS D ρ V)) := by ring
    rw [t1, t2, ← mul_add]
    exact mul_le_mul_of_nonneg_right (by nlinarith) Z0
  have c1 : ∀ {X : Finset (HI.Site L)}, X.Nonempty → (1:ℝ) ≤ X.card := fun h => by exact_mod_cast h.card_pos
  have X0 : ∀ (X : Finset (HI.Site L)) (A : FOp L), 0 ≤ (X.card:ℝ)^6 * opN A := fun X A => mul_nonneg (by positivity) (opN_nonneg A)
  have pw : ∀ {X : Finset (HI.Site L)} (A : FOp L), X.Nonempty → (2 * (X.card:ℝ))^2 * opN A ≤ 4 * ((X.card:ℝ)^6 * opN A) := fun {X} A h => by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (c1 h) (show 2 ≤ 6 by norm_num)) (opN_nonneg A); rw [mul_pow]; linarith
  have swap : ∀ {k : ℕ} {a : ℝ} {A B : FOp L}, Q (NS D L) κ k a (brk A B) → Q (NS D L) κ k a (brk B A) := fun {k a A B} hq => by
    rw [brk_swap]; have := hq.smul (-1); rwa [norm_neg, norm_one, one_mul] at this
  have z0 : ∀ M : FOp L, brk M (0 : FOp L) = 0 := fun M => by unfold brk; simp
  have com0 : ∀ {A U : FOp L}, U * A = A * U → brk A U = 0 := fun h => by unfold brk; rw [h, sub_self]
  have com0' : ∀ {A U : FOp L}, U * A = A * U → brk U A = 0 := fun h => by unfold brk; rw [h, sub_self]
  have hb := bq_NS hD (L := L) 0
  have cb := cm_b hD (L := L) 0
  -- one bracket with `b`, `b†`
  have QB : ∀ {B : FOp L}, B ∈ NS D L → ∀ {X : Finset (HI.Site L)} {A : FOp L}, Loc' X A → X.Nonempty → Q (NS D L) κ 1 (4 * ((X.card:ℝ)^6 * opN A) * κ) (brk A B) := fun {B} hB {X A} l ne =>
    swap (((blockQ hD 2 l ne).2 _ hB).mono k0 (mul_le_mul_of_nonneg_right (pw A ne) k0))
  have QB' := fun {B : FOp L} (hB : B ∈ NS D L) {X : Finset (HI.Site L)} {A : FOp L} (l : Loc' X A) (ne : X.Nonempty) => (QB hB l ne)
  have two : ∀ {B B' : FOp L}, B ∈ NS D L → B' ∈ NS D L → Cm D B → Cm D B' → sn ρ (brk B' (brk H B) * V) ≤ (1 + C1 * 100) * κ * Zs D ε ρ V := fun {B B'} hB hB' cB cB' => by
    refine tr ((brL B').comp (brR B)) κ k0 (fun x A a1 a2 a3 => by show brk B' (brk A B) = 0; rw [com0 (cB.o x A a1 a2 a3), z0]) (fun X A l ne _ _ => ((QB hB l ne).2 _ hB').op.trans ?_) (fun X A a => sandw (cB'.X X) (sR (cB.X X) a))
    have := X0 X A; have := mul_nonneg (mul_nonneg k0 k0) this; nlinarith
  refine ⟨?_, two hb.2 hb.1 cb.2 cb.1, two hb.1 hb.2 cb.1 cb.2, fun q => ?_, fun p => ⟨?_, ?_, fun q => ?_⟩⟩
  · have := tr (brR b) 1 zero_le_one (fun x A a1 a2 a3 => com0 (cb.1.o x A a1 a2 a3)) (fun X A l ne _ _ => (QB hb.1 l ne).op.trans (by have := mul_nonneg k0 (X0 X A); nlinarith)) (fun X A a => sR (cb.1.X X) a)
    rwa [mul_one] at this
  · refine tr ((brL (nF' L q)).comp (brR bᴴ)) κ k0 (fun x A a1 a2 a3 => by show brk _ (brk A bᴴ) = 0; rw [com0 (cb.2.o x A a1 a2 a3), z0]) (fun X A l ne _ _ => (Q.nb hD (k := 0) (QB hb.2 l ne) q).op.trans ?_) (fun X A a => sandw ((cm_n hD q).X X) (sR (cb.2.X X) a))
    have := X0 X A; have := mul_nonneg (mul_nonneg k0 k0) this; nlinarith
  all_goals have p0 : 0 ≤ pinf p := (abs_nonneg _).trans (le_max_left _ _)
  · refine tr (brL (nF' L p)) (pinf p) p0 (fun x A a1 a2 a3 => com0' ((cm_n hD p).o x A a1 a2 a3)) (fun X A l ne cn q => (RQ hD l ne cn q p).op.trans ?_) (fun X A a => sandw ((cm_n hD p).X X) a)
    have := mul_nonneg (mul_nonneg p0 k0) (X0 X A); nlinarith
  · have := tr ((brL b).comp (brL (nF' L p))) (pinf p * κ) (mul_nonneg p0 k0) (fun x A a1 a2 a3 => by show brk b (brk _ A) = 0; rw [com0' ((cm_n hD p).o x A a1 a2 a3), z0]) (fun X A l ne cn q => ((RQ hD l ne cn q p).2 _ hb.1).op.trans ?_) (fun X A a => sandw (cb.1.X X) (sandw ((cm_n hD p).X X) a))
    · rwa [← mul_assoc] at this
    · have := mul_nonneg (mul_nonneg (mul_nonneg p0 k0) k0) (X0 X A); nlinarith
  · have := tr ((brL (nF' L q)).comp (brL (nF' L p))) (pinf p * κ) (mul_nonneg p0 k0) (fun x A a1 a2 a3 => by show brk _ (brk _ A) = 0; rw [com0' ((cm_n hD p).o x A a1 a2 a3), z0]) (fun X A l ne cn q' => (Q.nb hD (k := 0) (RQ hD l ne cn q' p) q).op.trans ?_) (fun X A a => sandw ((cm_n hD q).X X) (sandw ((cm_n hD p).X X) a))
    · rwa [← mul_assoc] at this
    · have := mul_nonneg (mul_nonneg (mul_nonneg p0 k0) k0) (X0 X A); nlinarith
end B
end FH.HX.Pe
#print axioms FH.HX.Pe.sysN
#print axioms FH.HX.Pe.brN
