/-
FH.HX_H5: **Lemma H.5** (double brackets in a state) for every good `D`: `H_5_proof`.
-/
import FH.HX_H4

open Matrix Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

/-- `|σ(QTQ)| ≤ ‖T‖σ(Q)` without Hermiticity -/
lemma ex_sandC {n : Type*} [Fintype n] [DecidableEq n] {ω A Q : Matrix n n ℂ} (h : IsState ω) (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) (hA : A = Q * A * Q) : ‖ex ω A‖ ≤ opN A * (ex ω Q).re := by
  by_cases z : ex ω A = 0
  · rw [z, norm_zero]; exact mul_nonneg (opN_nonneg _) (by have := ex_sq_nn h Q; rwa [hQ, hQQ] at this)
  · have nz : (‖ex ω A‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr z
    set w : ℂ := conj (ex ω A) / ‖ex ω A‖ with hw
    have w1 : ‖w‖ = 1 := by rw [hw, norm_div, RCLike.norm_conj]; simp [z]
    have w2 : w * ex ω A = (‖ex ω A‖ : ℂ) := by rw [hw, div_mul_eq_mul_div, div_eq_iff nz, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    have := ex_sand h hQ hQQ (A := w • A) (by rw [mul_smul_comm, smul_mul_assoc, ← hA])
    rw [ex_smul', w2, Complex.ofReal_re, abs_of_nonneg (norm_nonneg _)] at this
    refine this.trans (mul_le_mul_of_nonneg_right ((opN_smul' _ _).trans (by rw [w1, one_mul])) (by have := ex_sq_nn h Q; rwa [hQ, hQQ] at this))
lemma sum_letters {L : ℕ} [NeZero L] {k : ℕ} (Y : Fin k → Finset (Site L)) (w : Fin k → ℝ) (c : ℝ) (hw : ∀ i, 0 ≤ w i) (hY : ∀ i, (Y i).Nonempty)
    (h : ∀ x, ∑ i, (if x ∈ Y i then ((Y i).card:ℝ)^2 * w i else 0) ≤ c) : ∑ i, ((Y i).card:ℝ)^2 * w i ≤ c * Nn L := by
  have := inc Y w c hw h (r := fun _ => 1) (fun _ => zero_le_one) 2 le_rfl
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_N] at this
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) this
  have h1 : (1:ℝ) ≤ (Y i).card := by exact_mod_cast (hY i).card_pos
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (hw i)) h1

section M
variable {D : Local} (hD : D.Good)
include hD
/-- one letter -/
lemma dblN (C0 : ℝ) {𝒢 : Set (ℝ → ℝ)} (hf : 𝒢.Finite) (hs : ∀ g ∈ 𝒢, SmoothCpt g) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (_ : NeZero L) (U U' : FOp L), (∃ i ≤ m, InN D C0 𝒢 i U) → (∃ i ≤ m, InN D C0 𝒢 i U') →
    ∀ (X : Finset (Site L)) (A : FOp L), Loc' X A → X.Nonempty → opN (brk U (brk A U')) ≤ C * (Nn L)⁻¹^2 * ((X.card:ℝ)^2 * opN A) := by
  obtain ⟨C1, c1, h1⟩ := OK_N hD C0 hf hs m 1
  obtain ⟨C2, c2, h2⟩ := OK_N hD C0 hf hs m 0
  refine ⟨C2 * C1 * 4, by positivity, fun L _ U U' hU hU' X A hA hX => ?_⟩
  have a := ((h2 L _ U hU).2 _ _ ((h1 L _ U' hU').2 _ _ (blockQ hD 2 hA hX))).op
  have e : brk U (brk A U') = (-1:ℂ) • brk U (brk U' A) := by rw [brk_swap A U', brk_smul']
  rw [e]; refine (opN_smul' _ _).trans ?_
  rw [norm_neg, norm_one, one_mul]; exact a.trans (le_of_eq (by ring))
/-- on-site terms commute with `𝒩` -/
lemma onsite {L : ℕ} [NeZero L] {x : Site L} {A : FOp L} (h1 : EvenOn' {x} A) (h2 : A * Qop L = Qop L * A) (h3 : A = D.qF x * A * D.qF x) (y : Site L) (m : FOp L) (hm : m ∈ SA D y) : m * A = A * m := by
  by_cases h : y = x
  · subst h
    have qA : D.qF y * A = A := by nth_rewrite 1 [h3]; rw [← mul_assoc, ← mul_assoc, qF_sq hD]; exact h3.symm
    have Aq : A * D.qF y = A := by nth_rewrite 1 [h3]; rw [mul_assoc, qF_sq hD]; exact h3.symm
    have nn : A * nF y = nF y * A := by
      have o : ∀ z ∈ Finset.univ.erase y, A * nF z = nF z * A := fun z hz => by rw [nF_e]; exact locE h1 z (by simpa using Finset.ne_of_mem_erase hz) _ (ev_diag _)
      have s : (nF y : FOp L) = Qop L - ∑ z ∈ Finset.univ.erase y, nF z := by rw [Qop_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ y)]; abel
      rw [s, mul_sub, sub_mul, h2, Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl o]
    unfold SA at hm
    induction hm using Algebra.adjoin_induction with
    | mem m hm =>
      rcases hm with rfl | rfl | rfl | rfl
      · rw [← qA, ← mul_assoc, b_q hD, zero_mul, qA, ← Aq, mul_assoc, q_b hD, mul_zero]
      · rw [← qA, ← mul_assoc, (bs_q hD y).1, zero_mul, qA, ← Aq, mul_assoc, (bs_q hD y).2, mul_zero]
      · exact nn.symm
      · rw [qA, Aq]
    | algebraMap r => exact Algebra.commutes r A
    | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
    | mul a b _ _ ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  · obtain ⟨O, hO, rfl⟩ := site_alg hD hm; exact (locE h1 y (by simpa using h) O hO).symm

set_option maxHeartbeats 1000000 in
/-- **Lemma H.5** -/
theorem H_5_proof : ∃ ε1 : ℝ, 0 < ε1 ∧ H_5 D ε1 := by
  obtain ⟨C1, e1, hC1, he1, hI⟩ := I_1z_proof hD
  refine ⟨min (e1/2) 1, by positivity, fun C0 𝒢 m hf hs => ?_⟩
  obtain ⟨C, c, hd⟩ := dblN hD C0 hf hs m
  refine ⟨C * (16 + 3 + C1 + C1), fun ε h0 hl L nz hev hL4 μ hμ σ st U U' hU hU' => ?_⟩
  have l1 : ε < e1 := lt_of_le_of_lt (hl.trans (min_le_left _ _)) (by linarith)
  have l0 : ε ≤ 1 := hl.trans (min_le_right _ _)
  have hN := Nn_pos (L := L)
  have d := hd L nz U U' hU hU'
  obtain ⟨a, nD, nV, X, DX, X', VX, e, pa, pD, pV, bD, bV⟩ := hI ε h0 l1 L nz hev hL4 μ
  set κ := (Nn L)⁻¹ with hκ
  have k0 : 0 ≤ κ := kN
  have kn : κ * Nn L = 1 := inv_mul_cancel₀ hN.ne'
  let Φ : FOp L → ℂ := fun A => ex σ (brk U (brk A U'))
  have bl : ∀ (A B : FOp L), brk (A + B) U' = brk A U' + brk B U' := fun A B => by unfold brk; rw [add_mul, mul_add]; abel
  have bz : ∀ (A : FOp L) (z : ℂ), brk (z • A) U' = z • brk A U' := fun A z => by unfold brk; rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  have Φa : ∀ A B, Φ (A + B) = Φ A + Φ B := fun A B => by simp only [Φ]; rw [bl, brk_add', ex_add']
  have Φz : ∀ (z : ℂ) A, Φ (z • A) = z * Φ A := fun z A => by simp only [Φ]; rw [bz, brk_smul', ex_smul']
  have Φs : ∀ {ι : Type} (s : Finset ι) (F : ι → FOp L), Φ (∑ i ∈ s, F i) = ∑ i ∈ s, Φ (F i) := fun s F => by simp only [Φ]; rw [brk_suml, brk_sumr, ex_sum']
  have Φn : ∀ A, ‖Φ A‖ ≤ opN (brk U (brk A U')) := fun A => ex_norm_le st _
  have Φ0 : ∀ A, A * U' = U' * A → Φ A = 0 := fun A h => by
    simp only [Φ]; rw [show brk A U' = 0 by unfold brk; rw [h, sub_self], show brk U (0 : FOp L) = 0 by unfold brk; simp]; unfold ex; simp
  -- on-site
  have za : ∀ x, Φ (a x) = 0 := fun x => by
    obtain ⟨i, -, hi⟩ := hU'
    exact Φ0 _ (com_N hD (fun y m hm _ => onsite hD (pa x).2.1 (pa x).2.2.1 (pa x).2.2.2.1 y m hm) hi).symm
  -- exchange
  have tE : ‖Φ (Exch D.bF)‖ ≤ C * κ * 16 := by
    have loc : ∀ l : Link L, Loc' l.set ((D.bF l.fst)ᴴ * D.bF l.snd + (D.bF l.snd)ᴴ * D.bF l.fst : FOp L) := fun l y hy O hO => by
      simp only [Link.set, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      have c1 : ∀ z, y ≠ z → (D.bF z : FOp L) * emb y O = emb y O * D.bF z := fun z h => by unfold Local.bF; exact emb_comm (Ne.symm h) _ _
      have c2 : ∀ z, y ≠ z → (D.bF z : FOp L)ᴴ * emb y O = emb y O * (D.bF z)ᴴ := fun z h => by unfold Local.bF; rw [emb_star]; exact emb_comm (Ne.symm h) _ _
      rw [add_mul, mul_add, mul_assoc, c1 _ hy.2, ← mul_assoc, c2 _ hy.1, mul_assoc, mul_assoc, c1 _ hy.1, ← mul_assoc _ᴴ, c2 _ hy.2, mul_assoc]
    have ho : ∀ l : Link L, opN ((D.bF l.fst : FOp L)ᴴ * D.bF l.snd + (D.bF l.snd)ᴴ * D.bF l.fst) ≤ 2 := fun l => by
      have m : ∀ x y : Site L, opN ((D.bF x : FOp L)ᴴ * D.bF y) ≤ 1 := fun x y => (opN_mul _ _).trans (mul_le_one₀ ((opN_star_le _).trans (bF_opN hD x)) (opN_nonneg _) (bF_opN hD y))
      have := m l.fst l.snd; have := m l.snd l.fst; exact (opN_add _ _).trans (by linarith)
    have each : ∀ l : Link L, ‖Φ ((D.bF l.fst)ᴴ * D.bF l.snd + (D.bF l.snd)ᴴ * D.bF l.fst)‖ ≤ C * κ^2 * 8 := fun l => by
      refine ((Φn _).trans (d l.set _ (loc l) (set_ne l))).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hc : (l.set.card : ℝ) ≤ 2 := by exact_mod_cast set_card l
      have := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2) (ho l) (opN_nonneg _) (by norm_num); linarith
    unfold Exch; rw [← neg_smul, Φz, Φs, norm_mul, norm_neg, show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
    have hc : ((Finset.univ : Finset (Link L)).card : ℝ) = 2 * Nn L := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]; unfold Nn; push_cast; ring
    have hs := (norm_sum_le Finset.univ fun l : Link L => Φ ((D.bF l.fst)ᴴ * D.bF l.snd + (D.bF l.snd)ᴴ * D.bF l.fst)).trans (Finset.sum_le_sum fun l _ => each l)
    rw [Finset.sum_const, nsmul_eq_mul, hc] at hs
    calc _ ≤ 1/2 * (2 * Nn L * (C * κ^2 * 8)) := mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = C * κ * 8 * (κ * Nn L) := by ring
      _ ≤ _ := by rw [kn]; nlinarith [mul_nonneg c k0]
  -- slope
  have tQ : ‖Φ (Qop L)‖ ≤ C * κ * 3 := by
    have each : ∀ x : Site L, ‖Φ (nF x)‖ ≤ C * κ^2 * 3 := fun x => by
      refine ((Φn _).trans (d {x} _ (fun y hy O hO => by rw [nF_e]; exact emb_comm (fun h => hy (by simp [h])) _ _) (Finset.singleton_nonempty x))).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [Finset.card_singleton]; have := nF_le x; simpa using this
    rw [Qop_sum, Φs]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => each x).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, card_N]
    calc _ = C * κ * 3 * (κ * Nn L) := by ring
      _ ≤ _ := by rw [kn, mul_one]
  -- `V`
  have tV : ‖Φ (∑ i, VX i)‖ ≤ C * κ * C1 := by
    rw [Φs]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (Φn _).trans (d (X' i) _ (locE (pV i).2.1) (pV i).2.2.2)).trans ?_)
    rw [← Finset.mul_sum]
    have := sum_letters X' (fun i => opN (VX i)) _ (fun i => opN_nonneg _) (fun i => (pV i).2.2.2) bV
    calc _ ≤ C * κ^2 * (C1 * ε * Nn L) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = C * κ * (C1 * ε) * (κ * Nn L) := by ring
      _ ≤ _ := by rw [kn, mul_one]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hC1 l0) (by positivity)
  -- `Q`-letters
  have r0 : 0 ≤ failD D σ := mul_nonneg k0 (Finset.sum_nonneg fun x _ => q_nn hD st x)
  have tD : ‖Φ (∑ i, DX i)‖ ≤ C * κ * (C1 * (failD D σ / ε)) := by
    have each : ∀ i, ‖Φ (DX i)‖ ≤ C * κ^2 * (((X i).card:ℝ)^2 * opN (DX i) * ∑ x ∈ X i, (ex σ (D.qF x)).re) := fun i => by
      rcases (X i).eq_empty_or_nonempty with hX | hX
      · have z : DX i = 0 := by rw [(pD i).2.2.2, hX]; unfold Local.QX; rw [PX_emp, sub_self]; simp
        rw [hX, z, Φ0 0 (by simp), norm_zero]; simp
      · obtain ⟨j, -, hj⟩ := hU; obtain ⟨j', -, hj'⟩ := hU'
        have cq : U * D.QX (X i) = D.QX (X i) * U := com_N hD (fun x m hm h => com_QX hD _ x m hm h) hj
        have cq' : U' * D.QX (X i) = D.QX (X i) * U' := com_N hD (fun x m hm h => com_QX hD _ x m hm h) hj'
        have s1 : brk (DX i) U' = D.QX (X i) * brk (DX i) U' * D.QX (X i) := by
          rw [brk_swap (DX i) U', mul_smul_comm, smul_mul_assoc]; congr 1; exact sandw cq' (pD i).2.2.2
        have s2 := sandw cq s1
        refine (ex_sandC st (QX_herm D _) (QX_sq hD _) s2).trans ?_
        have q0 := Q_ex hD st (X i)
        have qn : 0 ≤ ∑ x ∈ X i, (ex σ (D.qF x)).re := Finset.sum_nonneg fun x _ => q_nn hD st x
        calc _ ≤ opN (brk U (brk (DX i) U')) * ∑ x ∈ X i, (ex σ (D.qF x)).re := mul_le_mul_of_nonneg_left q0 (opN_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right (d (X i) _ (locE (pD i).2.1) hX) qn
          _ = _ := by ring
    rw [Φs]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => each i).trans ?_)
    rw [← Finset.mul_sum]
    have := inc X (fun i => opN (DX i)) _ (fun i => opN_nonneg _) bD (fun x => q_nn hD st x) 2 le_rfl
    calc _ ≤ C * κ^2 * (C1 / ε * ∑ x, (ex σ (D.qF x)).re) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by unfold failD; rw [← hκ]; ring
  have tot : ex σ (brk U (brk (Hmu D L ε μ) U')) = Φ (Exch D.bF) + (-(μ:ℂ)) * Φ (Qop L) + Φ (∑ i, DX i) + Φ (∑ i, VX i) := by
    show Φ (Hmu D L ε μ) = _
    rw [e, sub_eq_add_neg, ← neg_smul, Φa, Φa, Φa, Φa, Φa, Φz, Φz, Φs _ a, Finset.sum_eq_zero fun x _ => za x]; simp
  rw [tot]
  have tQ' : ‖(-(μ:ℂ)) * Φ (Qop L)‖ ≤ C * κ * 3 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]; exact (mul_le_of_le_one_left (norm_nonneg _) hμ).trans tQ
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add tE tQ')) tD)) tV).trans ?_)
  have p1 : 0 ≤ C * κ := by positivity
  have p2 : 0 ≤ failD D σ / ε := by positivity
  rw [show C * (16 + 3 + C1 + C1) / Nn L = C * (16 + 3 + C1 + C1) * κ from div_eq_mul_inv _ _]
  have : C * κ * (16 + 3 + C1 * (failD D σ / ε) + C1) ≤ C * κ * ((16 + 3 + C1 + C1) * (1 + failD D σ / ε)) := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hC1 p2]) p1
  calc _ = C * κ * (16 + 3 + C1 * (failD D σ / ε) + C1) := by ring
    _ ≤ _ := this
    _ = _ := by ring
end M
#print axioms H_5_proof
end FH.HX
