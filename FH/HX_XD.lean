/-
FH.HX_XD: operators `T = T₀ + ∑ Q_X T_X Q_X` with a bounded part and large letters on failures: bounds in the seminorm `sn ρ` by the failures of the state
(`sn_Bq`), and the decomposition of linear images of `Hmu D L ε μ` (`Hmu_Bq`), uniform in `ε`.
-/
import FH.HX_XC
import FH.HX_H5
import FH.HX_TB

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX

section F
lemma ev_neg' {n : Type*} [Fintype n] [DecidableEq n] (χ : Vec n) (A : Matrix n n ℂ) : ev χ (-A) = - ev χ A := by have := ev_smul χ (-1) A; simpa using this
variable {D : Local} (hD : D.Good) {L : ℕ} [NeZero L] {ρ : FOp L}
/-- failures of `V ρ V†` -/
def fS (D : Local) {L : ℕ} [NeZero L] (ρ V : FOp L) : ℝ := ∑ x, sn ρ (D.qF x * V) ^ 2
lemma fS_nn (V : FOp L) : 0 ≤ fS D ρ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
/-- a bounded part and letters on failures -/
def Bq (D : Local) {L : ℕ} [NeZero L] (c w : ℝ) (T : FOp L) : Prop := ∃ (k : ℕ) (X : Fin k → Finset (Site L)) (T0 : FOp L) (T1 : Fin k → FOp L),
  T = T0 + ∑ i, T1 i ∧ opN T0 ≤ c ∧ (∀ i, T1 i = D.QX (X i) * T1 i * D.QX (X i)) ∧ ∀ x, ∑ i, (if x ∈ X i then opN (T1 i) else 0) ≤ w
include hD
lemma snQ (st : IsState ρ) (X : Finset (Site L)) (V : FOp L) : sn ρ (D.QX X * V) ^ 2 ≤ ∑ x ∈ X, sn ρ (D.qF x * V) ^ 2 := by
  have g := ex_nonneg st (A := Vᴴ * (∑ x ∈ X, D.qF x - D.QX X) * V) fun v => by
    have e : ev v (Vᴴ * (∑ x ∈ X, D.qF x - D.QX X) * V) = ev (act V v) (∑ x ∈ X, D.qF x - D.QX X) := by
      unfold ev; rw [mul_assoc, act_mul, act_mul, inner_act_left]
    have h := QX_le hD X (act V v)
    rw [proj_sq (QX_herm D X) (QX_sq hD X)] at h
    have s : (ev (act V v) (∑ x ∈ X, D.qF x)).re = ∑ x ∈ X, (ev (act V v) (D.qF x)).re := by
      have : ev (act V v) (∑ x ∈ X, D.qF x) = ∑ x ∈ X, ev (act V v) (D.qF x) := by unfold ev; rw [act_sum, inner_sum]
      rw [this, Complex.re_sum]
    rw [e, sub_eq_add_neg, ev_add, ev_neg', Complex.add_re, Complex.neg_re, s]; linarith
  have e1 : ∀ q : FOp L, qᴴ = q → q * q = q → sn ρ (q * V) ^ 2 = (ex ρ (Vᴴ * q * V)).re := fun q h1 h2 => by
    rw [sn_sq st, conjTranspose_mul, h1]; congr 2
    calc Vᴴ * q * (q * V) = Vᴴ * (q * q) * V := by simp only [mul_assoc]
      _ = _ := by rw [h2]
  rw [e1 _ (QX_herm D X) (QX_sq hD X), Finset.sum_congr rfl fun x _ => e1 _ (qF_star (D := D) x) (qF_sq hD x)]
  have e2 : ex ρ (Vᴴ * (∑ x ∈ X, D.qF x - D.QX X) * V) = ∑ x ∈ X, ex ρ (Vᴴ * D.qF x * V) - ex ρ (Vᴴ * D.QX X * V) := by
    rw [mul_sub, sub_mul, ex_sub', Finset.mul_sum, Finset.sum_mul, ex_sum']
  rw [e2, Complex.sub_re, Complex.re_sum] at g; linarith
theorem sn_Bq (st : IsState ρ) {c w : ℝ} (hw : 0 ≤ w) {T : FOp L} (h : Bq D c w T) (V : FOp L) : sn ρ (T * V) ≤ c * sn ρ V + w * Real.sqrt (Nn L) * Real.sqrt (fS D ρ V) := by
  obtain ⟨k, X, T0, T1, rfl, h0, h1, h2⟩ := h
  have hN := Nn_pos (L := L)
  set a := fun x => sn ρ (D.qF x * V) ^ 2 with ha
  have a0 : ∀ x, 0 ≤ a x := fun x => sq_nonneg _
  set t := fun i => opN (T1 i) with ht
  have t0 : ∀ i, 0 ≤ t i := fun i => opN_nonneg _
  set s := fun i => ∑ x ∈ X i, a x with hs
  have s0 : ∀ i, 0 ≤ s i := fun i => Finset.sum_nonneg fun x _ => a0 x
  have each : ∀ i, sn ρ (T1 i * V) ≤ Real.sqrt (t i) * Real.sqrt (t i * s i) := fun i => by
    have e : T1 i * V = D.QX (X i) * T1 i * (D.QX (X i) * V) := by nth_rewrite 1 [h1 i]; rw [mul_assoc]
    have e' : D.QX (X i) * T1 i = T1 i := by
      nth_rewrite 1 [h1 i]; rw [← mul_assoc, ← mul_assoc, QX_sq hD]; exact (h1 i).symm
    rw [e, e']; refine (sn_mul st _ _).trans ?_
    have q : sn ρ (D.QX (X i) * V) ≤ Real.sqrt (s i) := Real.le_sqrt_of_sq_le (snQ hD st _ _)
    rw [Real.sqrt_mul (t0 i), ← mul_assoc, Real.mul_self_sqrt (t0 i)]
    exact mul_le_mul_of_nonneg_left q (t0 i)
  have st1 : ∑ i, t i ≤ w * Nn L := by
    have : ∑ i, t i ≤ ∑ i, ∑ x, (if x ∈ X i then t i else 0) := Finset.sum_le_sum fun i _ => by
      rcases (X i).eq_empty_or_nonempty with he | ⟨x, hx⟩
      · have z : T1 i = 0 := by rw [h1 i, he]; unfold Local.QX; rw [PX_emp, sub_self]; simp
        simp only [ht, z, he]; rw [opN_zero']; simp
      · have := Finset.single_le_sum (f := fun x => if x ∈ X i then t i else 0) (fun x _ => by dsimp only; split_ifs; exacts [t0 i, le_rfl]) (Finset.mem_univ x)
        dsimp only at this; rwa [if_pos hx] at this
    refine this.trans ?_
    rw [Finset.sum_comm]; refine (Finset.sum_le_sum fun x _ => h2 x).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, card_N, mul_comm]
  have st2 : ∑ i, t i * s i ≤ w * fS D ρ V := by
    have : ∑ i, t i * s i = ∑ x, a x * ∑ i, (if x ∈ X i then t i else 0) := by
      simp only [Finset.mul_sum, hs]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ X i), Finset.sum_eq_zero (s := Finset.univ.filter fun x => x ∉ X i) (fun x hx => by rw [if_neg (Finset.mem_filter.mp hx).2, mul_zero]), add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_congr rfl fun x hx => by rw [if_pos hx, mul_comm]
    rw [this]; unfold fS; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by rw [mul_comm w]; exact mul_le_mul_of_nonneg_left (h2 x) (a0 x)
  rw [add_mul, Finset.sum_mul]
  refine (sn_add st _ _).trans (add_le_add ((sn_mul st _ _).trans (mul_le_mul_of_nonneg_right h0 (sn_nn _))) ?_)
  refine (sn_sum st _ _).trans ((Finset.sum_le_sum fun i _ => each i).trans ?_)
  refine (Real.sum_sqrt_mul_sqrt_le _ t0 (fun i => mul_nonneg (t0 i) (s0 i))).trans ?_
  refine (mul_le_mul (Real.sqrt_le_sqrt st1) (Real.sqrt_le_sqrt st2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
  rw [Real.sqrt_mul hw, Real.sqrt_mul hw]
  calc _ = Real.sqrt w * Real.sqrt w * (Real.sqrt (Nn L) * Real.sqrt (fS D ρ V)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hw]; ring
omit hD in
/-- operators that commute with the flags do not create failures -/
lemma fS_mul (st : IsState ρ) {A : FOp L} (hA : ∀ x, A * D.qF x = D.qF x * A) (V : FOp L) : fS D ρ (A * V) ≤ opN A ^ 2 * fS D ρ V := by
  unfold fS; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_assoc, ← hA x, mul_assoc, ← mul_pow]
  exact pow_le_pow_left₀ (sn_nn _) (sn_mul st _ _) 2
lemma fS_one (st : IsState ρ) : fS D ρ 1 = Nn L * failD D ρ := by
  unfold fS failD; rw [mul_inv_cancel_left₀ Nn_pos.ne']
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_one, sn_sq st, qF_star, qF_sq hD]
/-- failures of the normalised state -/
lemma fS_st (st : IsState ρ) {V : FOp L} (h : 0 < (ex ρ (Vᴴ * V)).re) : fS D ρ V = Nn L * ((ex ρ (Vᴴ * V)).re * failD D ((((ex ρ (Vᴴ * V)).re)⁻¹ : ℂ) • (V * ρ * Vᴴ))) := by
  set p := (ex ρ (Vᴴ * V)).re
  unfold fS failD
  have : ∀ x, (ex (((p)⁻¹ : ℂ) • (V * ρ * Vᴴ)) (D.qF x)).re = p⁻¹ * sn ρ (D.qF x * V) ^ 2 := fun x => by
    rw [ex_smull, ← Complex.ofReal_inv, Complex.re_ofReal_mul, sn_sq st]; congr 2
    rw [conjTranspose_mul, qF_star]; unfold ex
    calc _ = (V * (ρ * (Vᴴ * D.qF x))).trace := by simp only [mul_assoc]
      _ = _ := by
        rw [trace_mul_comm]
        congr 1
        calc ρ * (Vᴴ * D.qF x) * V = ρ * (Vᴴ * (D.qF x) * V) := by simp only [mul_assoc]
          _ = ρ * (Vᴴ * (D.qF x * D.qF x) * V) := by rw [qF_sq hD]
          _ = _ := by simp only [mul_assoc]
  simp only [this]; rw [← Finset.mul_sum]; field_simp [Nn_pos.ne', h.ne']
end F

section H
variable {D : Local} (hD : D.Good)
include hD
set_option maxHeartbeats 1000000 in
/-- linear images of the Hamiltonian -/
theorem Hmu_Bq : ∃ C1 ε1 : ℝ, 0 ≤ C1 ∧ 0 < ε1 ∧ ε1 ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L → ∀ μ, |μ| ≤ 1 → ∀ (Ψ : FOp L →ₗ[ℂ] FOp L) (s : ℝ), 0 ≤ s →
    (∀ x A, EvenOn' {x} A → A * Qop L = Qop L * A → A = D.qF x * A * D.qF x → Ψ A = 0) → (∀ X A, Loc' X A → X.Nonempty → opN (Ψ A) ≤ s * ((X.card:ℝ)^6 * opN A)) →
    (∀ X A, A = D.QX X * A * D.QX X → Ψ A = D.QX X * Ψ A * D.QX X) → Bq D (C1 * s * Nn L) (C1 * s / ε) (Ψ (Hmu D L ε μ)) := by
  obtain ⟨C1, e1, hC1, he1, hI⟩ := I_1s_proof hD
  refine ⟨131 + C1, min (e1/2) 1, by positivity, by positivity, min_le_right _ _, fun ε h0 hl L nz hev hL4 μ hμ Ψ s s0 onz loc san => ?_⟩
  have l1 : ε < e1 := lt_of_le_of_lt (hl.trans (min_le_left _ _)) (by linarith)
  have l0 : ε ≤ 1 := hl.trans (min_le_right _ _)
  have hN := Nn_pos (L := L)
  obtain ⟨a, nD, nV, X, DX, X', VX, e, pa, pD, pV, bD, bV⟩ := hI ε h0 l1 L nz hev hL4 μ
  have za : ∀ x, Ψ (a x) = 0 := fun x => onz x _ (pa x).2.1 (pa x).2.2.1 (pa x).2.2.2.1
  have tE : opN (Ψ (Exch D.bF)) ≤ 128 * s * Nn L := by
    have lo : ∀ l : Link L, Loc' l.set ((D.bF l.fst)ᴴ * D.bF l.snd + (D.bF l.snd)ᴴ * D.bF l.fst : FOp L) := fun l y hy O hO => by
      simp only [Link.set, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      have c1 : ∀ z, y ≠ z → (D.bF z : FOp L) * emb y O = emb y O * D.bF z := fun z h => by unfold Local.bF; exact emb_comm (Ne.symm h) _ _
      have c2 : ∀ z, y ≠ z → (D.bF z : FOp L)ᴴ * emb y O = emb y O * (D.bF z)ᴴ := fun z h => by unfold Local.bF; rw [emb_star]; exact emb_comm (Ne.symm h) _ _
      rw [add_mul, mul_add, mul_assoc, c1 _ hy.2, ← mul_assoc, c2 _ hy.1, mul_assoc, mul_assoc, c1 _ hy.1, ← mul_assoc _ᴴ, c2 _ hy.2, mul_assoc]
    have ho : ∀ l : Link L, opN ((D.bF l.fst : FOp L)ᴴ * D.bF l.snd + (D.bF l.snd)ᴴ * D.bF l.fst) ≤ 2 := fun l => by
      have m : ∀ x y : Site L, opN ((D.bF x : FOp L)ᴴ * D.bF y) ≤ 1 := fun x y => (opN_mul _ _).trans (mul_le_one₀ ((opN_star_le _).trans (bF_opN hD x)) (opN_nonneg _) (bF_opN hD y))
      have := m l.fst l.snd; have := m l.snd l.fst; exact (opN_add _ _).trans (by linarith)
    have each : ∀ l : Link L, opN (Ψ ((D.bF l.fst)ᴴ * D.bF l.snd + (D.bF l.snd)ᴴ * D.bF l.fst)) ≤ s * 128 := fun l => by
      refine (loc l.set _ (lo l) (set_ne l)).trans (mul_le_mul_of_nonneg_left ?_ s0)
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
    have each : ∀ x : Site L, opN (Ψ (nF x)) ≤ s * 3 := fun x => by
      refine (loc {x} _ (fun y hy O hO => by rw [nF_e]; exact emb_comm (fun h => hy (by simp [h])) _ _) (Finset.singleton_nonempty x)).trans (mul_le_mul_of_nonneg_left ?_ s0)
      rw [Finset.card_singleton]; have := nF_le x; simpa using this
    rw [Qop_sum, map_sum]
    refine (opN_sum _ _).trans ((Finset.sum_le_sum fun x _ => each x).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, card_N]; exact le_of_eq (by ring)
  have w6 : ∀ {k : ℕ} (Y : Fin k → Finset (Site L)) (w : Fin k → ℝ) (c : ℝ), (∀ i, 0 ≤ w i) → (∀ i, (Y i).Nonempty) → (∀ x, ∑ i, (if x ∈ Y i then ((Y i).card:ℝ)^6 * w i else 0) ≤ c) → ∑ i, ((Y i).card:ℝ)^6 * w i ≤ c * Nn L := fun {k} Y w c hw hY h => by
    have : ∑ i, ((Y i).card:ℝ)^6 * w i ≤ ∑ i, ∑ x, (if x ∈ Y i then ((Y i).card:ℝ)^6 * w i else 0) := Finset.sum_le_sum fun i _ => by
      obtain ⟨x, hx⟩ := hY i
      have := Finset.single_le_sum (f := fun x => if x ∈ Y i then ((Y i).card:ℝ)^6 * w i else 0) (fun x _ => by dsimp only; split_ifs; exacts [mul_nonneg (by positivity) (hw i), le_rfl]) (Finset.mem_univ x)
      dsimp only at this; rwa [if_pos hx] at this
    refine this.trans ?_
    rw [Finset.sum_comm]; refine (Finset.sum_le_sum fun x _ => h x).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, card_N, mul_comm]
  have tV : opN (Ψ (∑ i, VX i)) ≤ C1 * s * Nn L := by
    rw [map_sum]
    refine (opN_sum _ _).trans ((Finset.sum_le_sum fun i _ => loc (X' i) _ (locE (pV i).2.1) (pV i).2.2.2).trans ?_)
    rw [← Finset.mul_sum]
    have := w6 X' (fun i => opN (VX i)) _ (fun i => opN_nonneg _) (fun i => (pV i).2.2.2) bV
    calc _ ≤ s * (C1 * ε * Nn L) := mul_le_mul_of_nonneg_left this s0
      _ = (C1 * s * Nn L) * ε := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) l0
  refine ⟨nD, X, Ψ (Exch D.bF) + (-(μ:ℂ)) • Ψ (Qop L) + Ψ (∑ i, VX i), fun i => Ψ (DX i), ?_, ?_, fun i => san _ _ (pD i).2.2.2, fun x => ?_⟩
  · rw [e, sub_eq_add_neg, ← neg_smul]
    simp only [map_add, map_smul, map_sum, za]; simp; abel
  · have tQ' : opN ((-(μ:ℂ)) • Ψ (Qop L)) ≤ 3 * s * Nn L := by
      refine (opN_smul' _ _).trans ?_
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; exact (mul_le_of_le_one_left (opN_nonneg _) hμ).trans tQ
    refine (opN_add _ _).trans ((add_le_add ((opN_add _ _).trans (add_le_add tE tQ')) tV).trans (le_of_eq (by ring)))
  · have b := bD x
    calc _ ≤ ∑ i, s * (if x ∈ X i then ((X i).card:ℝ)^6 * opN (DX i) else 0) := Finset.sum_le_sum fun i _ => by
          split_ifs with hx
          · exact loc (X i) _ (locE (pD i).2.1) ⟨x, hx⟩
          · rw [mul_zero]
      _ ≤ s * (C1 / ε) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left b s0
      _ ≤ _ := by
          rw [mul_div_assoc', mul_comm s]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) s0) h0.le
end H
end FH.HX.Pe
#print axioms FH.HX.Pe.sn_Bq
#print axioms FH.HX.Pe.fS_st
#print axioms FH.HX.Pe.Hmu_Bq
