/-
FH.HX_XW: linear images of `Hmu D L ε μ` as in `Hmu_Bq`, where the bound on local letters is asked for connected supports and charge-conserving letters only (`Hmu_Bqc`).
-/
import FH.HX_XV
import FH.HX_XF

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX

lemma nF_cc {L : ℕ} [NeZero L] (x y : HI.Site L) : (nF x : FOp L) * nF y = nF y * nF x := by
  unfold nF; rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext s; ring
section H
variable {D : Local} (hD : D.Good)
include hD
set_option maxHeartbeats 1000000 in
/-- linear images of the Hamiltonian -/
theorem Hmu_Bqc : ∃ C1 ε1 : ℝ, 0 ≤ C1 ∧ 0 < ε1 ∧ ε1 ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L → ∀ μ, |μ| ≤ 1 → ∀ (Ψ : FOp L →ₗ[ℂ] FOp L) (s : ℝ), 0 ≤ s →
    (∀ x A, EvenOn' {x} A → A * Qop L = Qop L * A → A = D.qF x * A * D.qF x → Ψ A = 0) → (∀ X A, Loc' X A → X.Nonempty → Cn X → A * Qop L = Qop L * A → opN (Ψ A) ≤ s * ((X.card:ℝ)^6 * opN A)) →
    (∀ X A, A = D.QX X * A * D.QX X → Ψ A = D.QX X * Ψ A * D.QX X) → Bq D (C1 * s * Nn L) (C1 * s / ε) (Ψ (Hmu D L ε μ)) := by
  obtain ⟨C1, e1, hC1, he1, hI⟩ := I_1c_proof hD
  refine ⟨131 + C1, min (e1/2) 1, by positivity, by positivity, min_le_right _ _, fun ε h0 hl L nz hev hL4 μ hμ Ψ s s0 onz loc san => ?_⟩
  have l1 : ε < e1 := lt_of_le_of_lt (hl.trans (min_le_left _ _)) (by linarith)
  have l0 : ε ≤ 1 := hl.trans (min_le_right _ _)
  have hN := Nn_pos (L := L)
  obtain ⟨a, nD, nV, X, DX, X', VX, e, pa, pD, pV, bD, bV⟩ := hI ε h0 l1 L nz hev hL4 μ
  have za : ∀ x, Ψ (a x) = 0 := fun x => onz x _ (pa x).2.1 (pa x).2.2.1 (pa x).2.2.2.1
  have locV : ∀ X A, Loc' X A → X.Nonempty → (A ≠ 0 → Cn X) → A * Qop L = Qop L * A → opN (Ψ A) ≤ s * ((X.card:ℝ)^6 * opN A) := fun X A h1 h2 h3 h4 => by
    by_cases z : A = 0
    · rw [z, map_zero, opN_zero', mul_zero, mul_zero]
    · exact loc X A h1 h2 (h3 z) h4
  have tE : opN (Ψ (Exch D.bF)) ≤ 128 * s * Nn L := by
    have lo : ∀ l : Link L, Loc' l.set ((D.bF l.fst)ᴴ * D.bF l.snd + (D.bF l.snd)ᴴ * D.bF l.fst : FOp L) := fun l y hy O hO => by
      simp only [Link.set, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      have c1 : ∀ z, y ≠ z → (D.bF z : FOp L) * emb y O = emb y O * D.bF z := fun z h => by unfold Local.bF; exact emb_comm (Ne.symm h) _ _
      have c2 : ∀ z, y ≠ z → (D.bF z : FOp L)ᴴ * emb y O = emb y O * (D.bF z)ᴴ := fun z h => by unfold Local.bF; rw [emb_star]; exact emb_comm (Ne.symm h) _ _
      rw [add_mul, mul_add, mul_assoc, c1 _ hy.2, ← mul_assoc, c2 _ hy.1, mul_assoc, mul_assoc, c1 _ hy.1, ← mul_assoc _ᴴ, c2 _ hy.2, mul_assoc]
    have hq : ∀ l : Link L, ((D.bF l.fst)ᴴ * D.bF l.snd + (D.bF l.snd)ᴴ * D.bF l.fst : FOp L) * Qop L = Qop L * ((D.bF l.fst)ᴴ * D.bF l.snd + (D.bF l.snd)ᴴ * D.bF l.fst) := fun l => by
      have q := fun x : HI.Site L => Qb hD (L := L) x
      have q' := fun x : HI.Site L => (sysF hD (1:ℝ) (0:ℝ) (L := L)).Nb x
      have h1 : ∀ x y : HI.Site L, brk (Qop L) ((D.bF x : FOp L)ᴴ * D.bF y) = 0 := fun x y => by
        rw [brk_mul', q x, show brk (Qop L) (D.bF y) = (-1:ℂ) • D.bF y from q' y, mul_smul_comm, neg_one_smul, add_neg_cancel]
      have h2 := brk_add' (Qop L) ((D.bF l.fst : FOp L)ᴴ * D.bF l.snd) ((D.bF l.snd : FOp L)ᴴ * D.bF l.fst)
      rw [h1, h1, add_zero] at h2; exact (sub_eq_zero.mp h2).symm
    have ho : ∀ l : Link L, opN ((D.bF l.fst : FOp L)ᴴ * D.bF l.snd + (D.bF l.snd)ᴴ * D.bF l.fst) ≤ 2 := fun l => by
      have m : ∀ x y : HI.Site L, opN ((D.bF x : FOp L)ᴴ * D.bF y) ≤ 1 := fun x y => (opN_mul _ _).trans (mul_le_one₀ ((opN_star_le _).trans (bF_opN hD x)) (opN_nonneg _) (bF_opN hD y))
      have := m l.fst l.snd; have := m l.snd l.fst; exact (opN_add _ _).trans (by linarith)
    have each : ∀ l : Link L, opN (Ψ ((D.bF l.fst)ᴴ * D.bF l.snd + (D.bF l.snd)ᴴ * D.bF l.fst)) ≤ s * 128 := fun l => by
      refine (loc l.set _ (lo l) (set_ne l) (cn_edge l) (hq l)).trans (mul_le_mul_of_nonneg_left ?_ s0)
      have hc : (l.set.card : ℝ) ≤ 2 := by exact_mod_cast set_card l
      have := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 6) (ho l) (opN_nonneg _) (by norm_num); linarith
    unfold Exch; rw [← neg_smul, map_smul, map_sum]
    refine (opN_smul' _ _).trans ?_
    rw [norm_neg, show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
    have hc : ((Finset.univ : Finset (Link L)).card : ℝ) = 2 * Nn L := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]; unfold Nn; push_cast; ring
    have hs := (opN_sum Finset.univ fun l : Link L => Ψ ((D.bF l.fst)ᴴ * D.bF l.snd + (D.bF l.snd)ᴴ * D.bF l.fst)).trans (Finset.sum_le_sum fun l _ => each l)
    rw [Finset.sum_const, nsmul_eq_mul, hc] at hs
    calc _ ≤ 1/2 * (2 * Nn L * (s * 128)) := mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = _ := by ring
  have tQ : opN (Ψ (Qop L)) ≤ 3 * s * Nn L := by
    have each : ∀ x : HI.Site L, opN (Ψ (nF x)) ≤ s * 3 := fun x => by
      refine (loc {x} _ (fun y hy O hO => by rw [nF_e]; exact emb_comm (fun h => hy (by simp [h])) _ _) (Finset.singleton_nonempty x) (cn_sing x) (by rw [nF_e, Qop_sum, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by rw [← nF_e]; exact nF_cc x y)).trans (mul_le_mul_of_nonneg_left ?_ s0)
      rw [Finset.card_singleton]; have := nF_le x; simpa using this
    rw [Qop_sum, map_sum]
    refine (opN_sum _ _).trans ((Finset.sum_le_sum fun x _ => each x).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, card_N]; exact le_of_eq (by ring)
  have w6 : ∀ {k : ℕ} (Y : Fin k → Finset (HI.Site L)) (w : Fin k → ℝ) (c : ℝ), (∀ i, 0 ≤ w i) → (∀ i, (Y i).Nonempty) → (∀ x, ∑ i, (if x ∈ Y i then ((Y i).card:ℝ)^6 * w i else 0) ≤ c) → ∑ i, ((Y i).card:ℝ)^6 * w i ≤ c * Nn L := fun {k} Y w c hw hY h => by
    have : ∑ i, ((Y i).card:ℝ)^6 * w i ≤ ∑ i, ∑ x, (if x ∈ Y i then ((Y i).card:ℝ)^6 * w i else 0) := Finset.sum_le_sum fun i _ => by
      obtain ⟨x, hx⟩ := hY i
      have := Finset.single_le_sum (f := fun x => if x ∈ Y i then ((Y i).card:ℝ)^6 * w i else 0) (fun x _ => by dsimp only; split_ifs; exacts [mul_nonneg (by positivity) (hw i), le_rfl]) (Finset.mem_univ x)
      dsimp only at this; rwa [if_pos hx] at this
    refine this.trans ?_
    rw [Finset.sum_comm]; refine (Finset.sum_le_sum fun x _ => h x).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, card_N, mul_comm]
  have tV : opN (Ψ (∑ i, VX i)) ≤ C1 * s * Nn L := by
    rw [map_sum]
    refine (opN_sum _ _).trans ((Finset.sum_le_sum fun i _ => locV (X' i) _ (locE (pV i).2.1) (pV i).2.2.2.1 (pV i).2.2.2.2 (pV i).2.2.1).trans ?_)
    rw [← Finset.mul_sum]
    have := w6 X' (fun i => opN (VX i)) _ (fun i => opN_nonneg _) (fun i => (pV i).2.2.2.1) bV
    calc _ ≤ s * (C1 * ε * Nn L) := mul_le_mul_of_nonneg_left this s0
      _ = (C1 * s * Nn L) * ε := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) l0
  refine ⟨nD, X, Ψ (Exch D.bF) + (-(μ:ℂ)) • Ψ (Qop L) + Ψ (∑ i, VX i), fun i => Ψ (DX i), ?_, ?_, fun i => san _ _ (pD i).2.2.2.1, fun x => ?_⟩
  · rw [e, sub_eq_add_neg, ← neg_smul]
    simp only [map_add, map_smul, map_sum, za]; simp; abel
  · have tQ' : opN ((-(μ:ℂ)) • Ψ (Qop L)) ≤ 3 * s * Nn L := by
      refine (opN_smul' _ _).trans ?_
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; exact (mul_le_of_le_one_left (opN_nonneg _) hμ).trans tQ
    refine (opN_add _ _).trans ((add_le_add ((opN_add _ _).trans (add_le_add tE tQ')) tV).trans (le_of_eq (by ring)))
  · have b := bD x
    calc _ ≤ ∑ i, s * (if x ∈ X i then ((X i).card:ℝ)^6 * opN (DX i) else 0) := Finset.sum_le_sum fun i _ => by
          split_ifs with hx
          · exact locV (X i) _ (locE (pD i).2.1) ⟨x, hx⟩ (pD i).2.2.2.2 (pD i).2.2.1
          · rw [mul_zero]
      _ ≤ s * (C1 / ε) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left b s0
      _ ≤ _ := by
          rw [mul_div_assoc', mul_comm s]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) s0) h0.le
end H
end FH.HX.Pe
#print axioms FH.HX.Pe.Hmu_Bqc
