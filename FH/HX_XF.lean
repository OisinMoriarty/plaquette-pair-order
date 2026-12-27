/-
FH.HX_XF: the electron model `Hmu D L ε μ` as an instance of `Sys` (`sysF`), and the bounds of all brackets of Proposition H.15 for it, uniform in `ε` (`brF`).
-/
import FH.HX_XB
import FH.HX_XD
import FH.HX_XE
import FH.HX_TJ

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX
open FH.HX.Pm (Pr)

section M
variable {D : Local} (hD : D.Good) {L : ℕ} [NeZero L]
include hD
lemma bq_NS (q : Site L) : bp D.bF q ∈ NS D L ∧ (bp D.bF q)ᴴ ∈ NS D L := by
  refine ⟨⟨fun x => conj (chi q x), D.bF, fun x => by rw [RCLike.norm_conj, chi_n1], fun x => ⟨SA_b x, by rw [b_q hD, q_b hD], bF_opN hD x⟩, rfl⟩,
    fun x => chi q x, fun x => (D.bF x)ᴴ, fun x => (chi_n1 _ _).le, fun x => ⟨SA_bs x, by rw [(bs_q hD x).1, (bs_q hD x).2], (opN_star_le _).trans (bF_opN hD x)⟩, ?_⟩
  unfold bp; rw [conjTranspose_smul, conjTranspose_sum]; congr 1
  · rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  · exact Finset.sum_congr rfl fun x _ => by rw [conjTranspose_smul, Complex.star_def, Complex.conj_conj]
lemma qF_QX (x : Site L) : (D.QX {x} : FOp L) = D.qF x := by
  have := PX_insert (D := D) hD (TT_im (L := L) 0) (x := x) (X := (∅ : Finset (Site L))) (Finset.notMem_empty x)
  rw [PX_emp, mul_one] at this
  unfold Local.QX Local.qF; rw [← this]; rfl
/-- the electron system -/
@[reducible] def sysF (ε μ : ℝ) : Sys L (Fock L) where
  H := Hmu D L ε μ
  b := D.bF
  U := fun a => TT (-a)
  N := Qop L
  hh := Hmu_herm D L ε μ
  u1 := fun a => (TT_im (-a)).u1
  u2 := fun a => (TT_im (-a)).u2
  UH := fun a => cov_Hmu hD (shift_aut (-a)) (TT_im (-a)) ε μ
  Ub := fun a x => by
    have := cov_b hD (TT_im (L := L) (-a)) x
    refine this.trans ?_; congr 1; show x + -a = x - a; abel
  Nh := Qop_herm L
  NH := ((Hmu_cons hD L ε μ).commQ L).symm
  Nb := fun x => by
    have h := congrArg conjTranspose (Qb hD x)
    rw [FH.HX.Pm.brk_star, conjTranspose_conjTranspose, show (Qop L)ᴴ = Qop L from Qop_herm L] at h
    rw [brk_swap, h]
  b1 := bF_opN hD
  cm := fun q => by
    have := (((inst hD (L := L)).m 1 (bq_NS hD q).1).2 _ (bq_NS hD q).2).op
    rwa [pow_one, ← div_eq_mul_inv] at this
/-- operators built from `b_q`, `b_q†` and functions of `P` -/
structure Cm (D : Local) {L : ℕ} [NeZero L] (U : FOp L) : Prop where
  X : ∀ X, U * D.QX X = D.QX X * U
  o : ∀ x A, EvenOn' {x} A → A * Qop L = Qop L * A → A = D.qF x * A * D.qF x → U * A = A * U
omit hD in
lemma Cm.mul {U V : FOp L} (h : Cm D U) (h' : Cm D V) : Cm D (U * V) :=
  ⟨fun X => by rw [mul_assoc, h'.X, ← mul_assoc, h.X, mul_assoc], fun x A a b c => by rw [mul_assoc, h'.o x A a b c, ← mul_assoc, h.o x A a b c, mul_assoc]⟩
omit hD in
lemma Cm.add {U V : FOp L} (h : Cm D U) (h' : Cm D V) : Cm D (U + V) :=
  ⟨fun X => by rw [add_mul, mul_add, h.X, h'.X], fun x A a b c => by rw [add_mul, mul_add, h.o x A a b c, h'.o x A a b c]⟩
omit hD in
lemma Cm.one : Cm D (1 : FOp L) := ⟨fun X => by rw [mul_one, one_mul], fun x A _ _ _ => by rw [mul_one, one_mul]⟩
omit hD in
lemma Cm.sub {U V : FOp L} (h : Cm D U) (h' : Cm D V) : Cm D (U - V) :=
  ⟨fun X => by rw [sub_mul, mul_sub, h.X, h'.X], fun x A a b c => by rw [sub_mul, mul_sub, h.o x A a b c, h'.o x A a b c]⟩
lemma Cm.q {U : FOp L} (h : Cm D U) (x : Site L) : U * D.qF x = D.qF x * U := by have := h.X {x}; rwa [qF_QX hD] at this
lemma cm_N {C0 : ℝ} {𝒢 : Set (ℝ → ℝ)} {i : ℕ} {U : FOp L} (h : InN D C0 𝒢 i U) : Cm D U :=
  ⟨fun X => com_N hD (fun x m hm h => com_QX hD X x m hm h) h, fun x A h1 h2 h3 => com_N hD (fun y m hm _ => onsite hD h1 h2 h3 y m hm) h⟩
lemma cm_g (φ : ℝ → ℝ) : Cm D (fnP (bp D.bF 0) φ : FOp L) := by
  have : InN D 1 {φ} 1 (fcal (Pop D.bF) (fun t => (φ t : ℂ)) * 1 : FOp L) := .fn .one rfl
  rw [mul_one] at this; exact cm_N hD this
lemma cm_b (q : Site L) : Cm D (bp D.bF q) ∧ Cm D (bp D.bF q : FOp L)ᴴ := by
  have a : InN D 1 ∅ 1 (bp D.bF q * 1 : FOp L) := .sum .one (bq_NS hD q).1
  have b : InN D 1 ∅ 1 ((bp D.bF q)ᴴ * 1 : FOp L) := .sum .one (bq_NS hD q).2
  rw [mul_one] at a b; exact ⟨cm_N hD a, cm_N hD b⟩
omit hD in
/-- `A ↦ [M, A]` -/
def brL (M : FOp L) : FOp L →ₗ[ℂ] FOp L where
  toFun := fun A => brk M A
  map_add' := brk_add' M
  map_smul' := fun z A => brk_smul' M A z
omit hD in
/-- `A ↦ [A, M]` -/
def brR (M : FOp L) : FOp L →ₗ[ℂ] FOp L where
  toFun := fun A => brk A M
  map_add' := fun A B => by unfold brk; rw [add_mul, mul_add]; abel
  map_smul' := fun z A => by unfold brk; simp only [smul_mul_assoc, mul_smul_comm, smul_sub, RingHom.id_apply]
omit hD in
/-- `A ↦ M A R` -/
def cutL (M R : FOp L) : FOp L →ₗ[ℂ] FOp L where
  toFun := fun A => M * A * R
  map_add' := fun A B => by rw [mul_add, add_mul]
  map_smul' := fun z A => by simp only [smul_mul_assoc, mul_smul_comm, RingHom.id_apply]
omit hD in
lemma cutL_ap (M R A : FOp L) : cutL M R A = M * A * R := rfl
omit hD in
/-- size of `V` with its failures, on the scale of `ε` -/
def Zs (D : Local) {L : ℕ} [NeZero L] (ε : ℝ) (ρ V : FOp L) : ℝ := sn ρ V + (Nn L)⁻¹ / ε * Real.sqrt (Nn L) * Real.sqrt (fS D ρ V)
omit hD in
lemma sR {U A q : FOp L} (u : U * q = q * U) (h : A = q * A * q) : brk A U = q * brk A U * q := by
  rw [brk_swap A U, mul_smul_comm, smul_mul_assoc]; congr 1; exact sandw u h
end M

section B
variable {D : Local} (hD : D.Good)
include hD
set_option maxHeartbeats 4000000 in
/-- **all brackets of the proof of H.15**, uniform in `ε`, `μ`, `L` and the state -/
theorem brF {φ φ' : ℝ → ℝ} {w : ℝ} (h : Pr φ φ' w) : ∃ c ε1 : ℝ, 1 ≤ c ∧ 0 < ε1 ∧ ε1 ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L → ∀ μ, |μ| ≤ 1 → ∀ ρ : FOp L, IsState ρ → ∀ V : FOp L,
    let H := Hmu D L ε μ; let g : FOp L := fnP (bp D.bF 0) φ; let g' : FOp L := fnP (bp D.bF 0) φ'; let κ := (Nn L)⁻¹
    sn ρ (brk H g * V) ≤ c * Zs D ε ρ V ∧ sn ρ (brk g (brk H g) * V) ≤ c * κ * Zs D ε ρ V ∧ sn ρ ((1 - g') * H * g * V) ≤ c * κ^5 * Zs D ε ρ V ∧
    ∀ A ∈ NS D L, Aᴴ ∈ NS D L → Cm D A → Cm D Aᴴ → opN (brk g A) ≤ c * κ ∧ opN (brk Aᴴ (brk g A)) ≤ c * κ^2 ∧ opN (g * A * (1 - g')) ≤ c * κ^5 ∧
      sn ρ (brk A (brk H g) * V) ≤ c * κ * Zs D ε ρ V ∧ sn ρ (brk Aᴴ (brk H A) * V) ≤ c * κ * Zs D ε ρ V := by
  obtain ⟨C1, ε1, hC1, he1, he1', HB⟩ := Hmu_Bq hD
  obtain ⟨F0, h0, f0⟩ := fnQ h.sm 0
  obtain ⟨F2, h2, f2⟩ := fnQ h.sm 2
  have bb : ∀ t, |φ t| ≤ 1 := fun t => by rw [abs_of_nonneg (h.b t).1]; exact (h.b t).2
  have bb' : ∀ t, |1 - φ' t| ≤ 1 := fun t => by have := h.b' t; rw [abs_of_nonneg (by linarith)]; linarith
  obtain ⟨S1, s1, q1⟩ := sepQ (φ := fun t => 1 - φ' t) (φ' := φ) h.w0 (fun s hs t ht => by rw [abs_sub_comm]; exact h.sep t s ht (fun e => hs (by show 1 - φ' s = 0; rw [e, sub_self]))) (fun t _ _ => bb' t) (fun t _ _ => bb t) 6
  obtain ⟨S2, s2, q2⟩ := sepQ (φ := φ) (φ' := fun t => 1 - φ' t) h.w0 (fun s hs t ht => h.sep s t hs (fun e => ht (by show 1 - φ' t = 0; rw [e, sub_self]))) (fun t _ _ => bb t) (fun t _ _ => bb' t) 6
  obtain ⟨K, hK⟩ : ∃ K, K = 8 * F2 + 8 * F0 * F2 + 64 * S1 + 64 * S2 + 4 := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have hh := mul_nonneg h0 h2
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + K + C1 * K := ⟨_, rfl⟩
  refine ⟨c, ε1, by rw [hc]; nlinarith [mul_nonneg hC1 K0], he1, he1', fun ε e0 el L nz hev hL4 μ hμ ρ st V => ?_⟩
  intro H g g' κ
  have hN := Nn_pos (L := L)
  have k0 : 0 ≤ κ := kN
  have kn : κ * Nn L = 1 := inv_mul_cancel₀ hN.ne'
  have N1 : 1 ≤ Nn L := by
    have : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
    unfold Nn; exact one_le_pow₀ this
  have k1 : κ ≤ 1 := inv_le_one_of_one_le₀ N1
  have I := inst hD (L := L)
  have G0 := (f0 _ _ _ _ I).2
  have G2 := (f2 _ _ _ _ I).2
  have cg : Cm D g := cm_g hD φ
  have cg' : Cm D (1 - g') := Cm.one.sub (cm_g hD φ')
  have e1 : 1 - g' = fnP (bp D.bF 0) fun t => 1 - φ' t := by rw [← fnP_one (bp D.bF 0), fnP_sub]
  have Z0 : 0 ≤ Zs D ε ρ V := by unfold Zs; have := sn_nn (ρ := ρ) V; positivity
  have hcK : 0 ≤ C1 * K := mul_nonneg hC1 K0
  -- transfer
  have tr : ∀ (Ψ : FOp L →ₗ[ℂ] FOp L) (k : ℕ), (∀ x A, EvenOn' {x} A → A * Qop L = Qop L * A → A = D.qF x * A * D.qF x → Ψ A = 0) → (∀ X A, Loc' X A → X.Nonempty → opN (Ψ A) ≤ K * κ^(k+1) * ((X.card:ℝ)^6 * opN A)) →
      (∀ X A, A = D.QX X * A * D.QX X → Ψ A = D.QX X * Ψ A * D.QX X) → sn ρ (Ψ H * V) ≤ c * κ^k * Zs D ε ρ V := fun Ψ k a1 a2 a3 => by
    have b := sn_Bq hD st (by positivity) (HB ε e0 el L nz hev hL4 μ hμ Ψ (K * κ^(k+1)) (by positivity) a1 a2 a3) V
    refine b.trans ?_
    have t1 : C1 * (K * κ^(k+1)) * Nn L = C1 * K * κ^k := by rw [pow_succ]; calc _ = C1 * K * κ^k * (κ * Nn L) := by ring
                                                           _ = _ := by rw [kn, mul_one]
    have t2 : C1 * (K * κ^(k+1)) / ε * Real.sqrt (Nn L) * Real.sqrt (fS D ρ V) = C1 * K * κ^k * (κ / ε * Real.sqrt (Nn L) * Real.sqrt (fS D ρ V)) := by rw [pow_succ]; ring
    rw [t1, t2, ← mul_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [hc]; linarith) (by positivity)) Z0
  have c1 : ∀ {X : Finset (Site L)}, X.Nonempty → (1:ℝ) ≤ X.card := fun h => by exact_mod_cast h.card_pos
  have pw : ∀ {X : Finset (Site L)}, X.Nonempty → ∀ k ≤ 6, (2 * (X.card:ℝ))^k ≤ 2^k * (X.card:ℝ)^6 := fun h k hk => by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (c1 h) hk) (by positivity)
  have swap : ∀ {k : ℕ} {a : ℝ} {A B : FOp L}, Q (NS D L) κ k a (brk A B) → Q (NS D L) κ k a (brk B A) := fun {k a A B} hq => by
    rw [brk_swap]; have := hq.smul (-1); rwa [norm_neg, norm_one, one_mul] at this
  -- one bracket with g
  have QG : ∀ {X : Finset (Site L)} {A : FOp L}, Loc' X A → X.Nonempty → Q (NS D L) κ 2 (F2 * ((2^3 * ((X.card:ℝ)^6 * opN A)) * κ)) (brk A g) := fun {X A} l ne =>
    swap (G2 _ _ ((blockQ hD 3 l ne).mono k0 (by have := mul_le_mul_of_nonneg_right (pw ne 3 (by norm_num)) (opN_nonneg A); linarith)))
  have X0 : ∀ (X : Finset (Site L)) (A : FOp L), 0 ≤ (X.card:ℝ)^6 * opN A := fun X A => mul_nonneg (by positivity) (opN_nonneg A)
  have z0 : ∀ M : FOp L, brk M (0 : FOp L) = 0 := fun M => by unfold brk; simp
  have com0 : ∀ {A U : FOp L}, U * A = A * U → brk A U = 0 := fun h => by unfold brk; rw [h, sub_self]
  refine ⟨?_, ?_, ?_, fun A hA hA' cA cA' => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · have := tr (brR g) 0 (fun x A a1 a2 a3 => com0 (cg.o x A a1 a2 a3)) (fun X A l ne => (QG l ne).op.trans ?_) (fun X A a => sR (cg.X X) a)
    · rwa [pow_zero, mul_one] at this
    · rw [zero_add, pow_one]
      calc _ = 8 * F2 * κ * ((X.card:ℝ)^6 * opN A) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [hK]; linarith) k0) (X0 X A)
  · have := tr ((brL g).comp (brR g)) 1 (fun x A a1 a2 a3 => by show brk g (brk A g) = 0; rw [com0 (cg.o x A a1 a2 a3), z0]) (fun X A l ne => ((G0 _ _ ((QG l ne).le (by norm_num))).op).trans ?_) (fun X A a => sandw (cg.X X) (sR (cg.X X) a))
    · rwa [pow_one] at this
    · calc _ = 8 * (F0 * F2) * κ^(1+1) * ((X.card:ℝ)^6 * opN A) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [hK]; linarith) (by positivity)) (X0 X A)
  · refine tr (cutL (1 - g') g) 5 (fun x A a1 a2 a3 => ?_) (fun X A l ne => ?_) (fun X A a => ?_)
    · show (1 - g') * A * g = 0
      rw [mul_assoc, ← cg.o x A a1 a2 a3, ← mul_assoc, e1, fnP_mul, show (fun t => (1 - φ' t) * φ t) = fun _ => 0 from ?_, fnP_zero, zero_mul]
      funext t; by_cases z : φ t = 0
      · rw [z, mul_zero]
      · rw [h.one t z, sub_self, zero_mul]
    · have q := q1 _ _ _ _ I _ _ (blockQ hD 6 l ne)
      rw [← e1] at q
      rw [cutL_ap]; refine q.trans ?_
      have := mul_le_mul_of_nonneg_right (pw ne 6 le_rfl) (opN_nonneg A)
      calc _ ≤ S1 * (2^6 * (X.card:ℝ)^6 * opN A * κ^6) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity)) s1
        _ = 64 * S1 * κ^(5+1) * ((X.card:ℝ)^6 * opN A) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [hK]; linarith) (by positivity)) (X0 X A)
    · rw [cutL_ap]
      calc (1 - g') * A * g = (1 - g') * (D.QX X * A * D.QX X) * g := by rw [← a]
        _ = ((1 - g') * D.QX X) * A * (D.QX X * g) := by simp only [mul_assoc]
        _ = _ := by rw [cg'.X, ← cg.X]; simp only [mul_assoc]
  · refine ((G2 _ _ (I.m 3 hA)).op).trans ?_
    calc _ = 8 * F2 * κ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hc]; linarith) k0
  · refine (((G2 _ _ (I.m 3 hA)).2 _ hA').op).trans ?_
    calc _ = 8 * F2 * κ^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hc]; linarith) (by positivity)
  · rw [e1]; refine (q2 _ _ _ _ I _ _ (I.m 6 hA)).trans ?_
    have : κ^6 ≤ κ^5 := pow_le_pow_of_le_one k0 k1 (by norm_num)
    calc S2 * (2^6 * κ^6) ≤ S2 * (2^6 * κ^5) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by norm_num)) s2
      _ = 64 * S2 * κ^5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hc]; linarith) (by positivity)
  · have := tr ((brL A).comp (brR g)) 1 (fun x B a1 a2 a3 => by show brk A (brk B g) = 0; rw [com0 (cg.o x B a1 a2 a3), z0]) (fun X B l ne => (((QG l ne).2 _ hA).op).trans ?_) (fun X B a => sandw (cA.X X) (sR (cg.X X) a))
    · rwa [pow_one] at this
    · calc _ = 8 * F2 * κ^(1+1) * ((X.card:ℝ)^6 * opN B) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [hK]; linarith) (by positivity)) (X0 X B)
  · have := tr ((brL Aᴴ).comp (brR A)) 1 (fun x B a1 a2 a3 => by show brk Aᴴ (brk B A) = 0; rw [com0 (cA.o x B a1 a2 a3), z0]) (fun X B l ne => ((swap (((blockQ hD 2 l ne).2 _ hA))).2 _ hA').op.trans ?_) (fun X B a => sandw (cA'.X X) (sR (cA.X X) a))
    · rwa [pow_one] at this
    · have := mul_le_mul_of_nonneg_right (pw ne 2 (by norm_num)) (opN_nonneg B)
      calc _ = (2 * (X.card:ℝ))^2 * opN B * κ^2 := by ring
        _ ≤ (2^2 * (X.card:ℝ)^6 * opN B) * κ^2 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = 4 * κ^(1+1) * ((X.card:ℝ)^6 * opN B) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [hK]; linarith) (by positivity)) (X0 X B)
end B
end FH.HX.Pe
#print axioms FH.HX.Pe.sysF
#print axioms FH.HX.Pe.brF
