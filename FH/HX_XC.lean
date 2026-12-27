/-
FH.HX_XC: Lemma I.1 with `|X|^6` in place of `|X|^2` in the incident sums (`I_1s`): needed for the cut-off estimate (H7) with an error `N^{-5}` uniform in `ε`.
The proof is that of FH.HX_I1z; the source (`SW`, Lemma A.4) has exponential weights.
-/
import FH.HX_I1z

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR
lemma six_le (m : ℕ) : (m:ℝ)^6 ≤ 1100 * 2^m := by
  have h : m^6 ≤ 1100 * 2^m := by
    rcases Nat.lt_or_ge m 9 with h | h
    · interval_cases m <;> norm_num
    · induction m, h using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have : (k+1)^6 ≤ 2 * k^6 := by
          have a : 9 * (k+1) ≤ 10 * k := by omega
          have b := Nat.pow_le_pow_left a 6
          rw [mul_pow, mul_pow] at b
          have : 10^6 ≤ 2 * 9^6 := by norm_num
          have := Nat.mul_le_mul_right (k^6) this
          norm_num at b this ⊢; omega
        rw [pow_succ 2]; omega
  exact_mod_cast h

/-- `I_1s` with the sixth power of the size of the support -/
def I_1s (D : Local) (C ε1 : ℝ) : Prop :=
  ∀ ε, 0 < ε → ε < ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L → ∀ μ : ℝ,
    ∃ (a : Site L → FOp L) (nD nV : ℕ) (X : Fin nD → Finset (Site L)) (DX : Fin nD → FOp L)
      (X' : Fin nV → Finset (Site L)) (VX : Fin nV → FOp L),
      Hmu D L ε μ = ((0:ℝ):ℂ) • 1 + ∑ x, a x + Exch D.bF - (μ:ℂ) • Qop L + ∑ i, DX i + ∑ i, VX i ∧
      (∀ x, Herm (a x) ∧ EvenOn' {x} (a x) ∧ a x * Qop L = Qop L * a x ∧ a x = D.qF x * a x * D.qF x ∧
        ∀ v, D.g / ε^2 * (ev v (D.qF x)).re ≤ (ev v (a x)).re) ∧
      (∀ i, Herm (DX i) ∧ EvenOn' (X i) (DX i) ∧ DX i * Qop L = Qop L * DX i ∧ DX i = D.QX (X i) * DX i * D.QX (X i)) ∧
      (∀ i, Herm (VX i) ∧ EvenOn' (X' i) (VX i) ∧ VX i * Qop L = Qop L * VX i ∧ (X' i).Nonempty) ∧
      (∀ x, ∑ i, (if x ∈ X i then ((X i).card:ℝ)^6 * opN (DX i) else 0) ≤ C / ε) ∧
      ∀ x, ∑ i, (if x ∈ X' i then ((X' i).card:ℝ)^6 * opN (VX i) else 0) ≤ C * ε

set_option maxHeartbeats 1000000 in
/-- **Lemma I.1** with `c_L = 0` and sixth powers -/
theorem I_1s_proof {D : Local} (hD : D.Good) : ∃ C1 ε1 : ℝ, 0 ≤ C1 ∧ 0 < ε1 ∧ I_1s D C1 ε1 := by
  obtain ⟨C, ε1, hC, h1, h1', hSW⟩ := SW hD
  have Jne : D.Js ≠ 0 := by have := hD.Jval.2; intro h; rw [h] at this; norm_num at this
  have ha : 0 < D.aStar := by unfold Local.aStar; positivity
  have w0 := wc_nn D; have a0 := aB_nn D; have c0 := cF_nn D
  refine ⟨(256 * wc' D + 262144 * aB D + 256 * cF D + 1100 * C) / D.aStar, ε1, by positivity, h1, fun ε h0 hl L nz hE hL μ => ?_⟩
  have e1 : ε ≤ 1 := (hl.trans_le h1').le
  obtain ⟨V, vo, vn, ve⟩ := hSW ε h0 hl L
  set κ : ℝ := (D.aStar * ε^2)⁻¹ with hκ
  have k0 : 0 < κ := by positivity
  have k1 : κ * ε = 1 / (D.aStar * ε) := by rw [hκ]; field_simp
  have k2 : κ * ε^2 = 1 / D.aStar := by rw [hκ]; field_simp
  have k2' : κ * ε^2 ≤ 1 / (D.aStar * ε) := by rw [k2]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have kJ : κ * ε^2 * (2 * D.Js) = -1 := by
    rw [k2]; unfold Local.aStar; rw [abs_of_neg (by have := hD.Jval.2; norm_num at this ⊢; linarith)]; field_simp
  let eD := (Fintype.equivFin (Ix L)).symm
  let eV := (Fintype.equivFin {X : Finset (Site L) // X.Nonempty}).symm
  -- facts on the letters
  have hal : ∀ i : Ix L, Al (oT L) (ixX i) false (ixB D L κ ε i) := by
    rintro (e | p | e)
    · exact .smul _ (We_al e)
    · exact .smul _ (A2_al hD _ _)
    · exact .smul _ (ph_al e)
  have hcs : ∀ i : Ix L, Cons (ixB D L κ ε i) := by
    rintro (e | p | e)
    · exact (We_cs e).smul _
    · exact (A2_cs hD _ _).smul _
    · exact (ph_cs e).smul _
  have hhm : ∀ i : Ix L, Herm (ixB D L κ ε i) := by
    rintro (e | p | e)
    · exact (We_hm e).rsmul _
    · exact (A2_herm D L _ _).rsmul _
    · exact (ph_hm e).rsmul _
  have qq : ∀ X, D.QX X * D.QX X = (D.QX X : FOp L) := QX_sq hD
  have hF : ∀ i, opN (ixF D L κ ε i) ≤ opN (ixB D L κ ε i) := fun i => by
    have := tri_le hD (QX_le1 hD (ixX i)) (le_refl (opN (ixB D L κ ε i))) (QX_le1 hD (ixX i)); unfold ixF; linarith
  have hx_q : ∀ x : Site L, D.hx (oT L) x = D.qF x * D.hx (oT L) x * D.qF x := fun x => by
    have a := hx_p hD (o := oT L) x
    have b : D.pS x * D.hx (oT L) x = 0 := by have := congrArg conjTranspose a; rwa [conjTranspose_mul, pS_star, show (D.hx (oT L) x)ᴴ = _ from hx_herm D _ _, conjTranspose_zero] at this
    unfold Local.qF; rw [mul_sub, mul_one, sub_mul, one_mul, b, sub_zero, a, sub_zero]
  refine ⟨fun x => (κ:ℂ) • D.hx (oT L) x, _, _, fun i => ixX (eD i), fun i => ixF D L κ ε (eD i), fun i => (eV i).1, fun i => (κ:ℂ) • V (eV i).1, ?_, fun x => ⟨?_, ?_, ?_, ?_, fun v => ?_⟩, fun i => ⟨?_, ?_, ?_, ?_⟩, fun i => ⟨?_, ?_, ?_, (eV i).2⟩, fun x => ?_, fun x => ?_⟩
  · -- the identity
    have sV : ∑ i, (κ:ℂ) • V (eV i).1 = (κ:ℂ) • tot V := by
      rw [Equiv.sum_comp eV (fun X => (κ:ℂ) • V X.1), ← Finset.smul_sum]; congr 1; unfold tot
      refine (Finset.sum_map Finset.univ (Function.Embedding.subtype fun X : Finset (Site L) => X.Nonempty) V).symm.trans (Finset.sum_subset (Finset.subset_univ _) fun X _ hX => ?_)
      have : X = ∅ := by
        by_contra hc; exact hX (Finset.mem_map.mpr ⟨⟨X, Finset.nonempty_iff_ne_empty.mpr hc⟩, Finset.mem_univ _, rfl⟩)
      rw [this]; exact vo.emp
    have sD : ∑ i, ixF D L κ ε (eD i) = ((κ * ε : ℝ):ℂ) • ∑ e, (We D L e - Oe D L e) + (((κ * ε^2 : ℝ):ℂ) • ∑ p, D.QX (pU p) * A2' D L p * D.QX (pU p) + ((-(κ * ε^2) : ℝ):ℂ) • ∑ e : Link L, D.QX e.set * phiE D L e * D.QX e.set) := by
      rw [Equiv.sum_comp eD (ixF D L κ ε), Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun e _ => ?_
        have d := FH.AR.diag_part (D.PX e.set) (We D L e)
        rw [PWP hD (by omega) e, zero_add] at d
        show D.QX e.set * (_ • We D L e) * D.QX e.set = _
        rw [mul_smul_comm, smul_mul_assoc]; congr 1; exact d.symm
      · congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_
        · show D.QX (pU e) * (_ • A2' D L e) * D.QX (pU e) = _; rw [mul_smul_comm, smul_mul_assoc]
        · show D.QX e.set * (_ • phiE D L e) * D.QX e.set = _; rw [mul_smul_comm, smul_mul_assoc]
    have cjd : Urot D L ε * (Hel D L ε - ((Nn L * D.E2 : ℝ):ℂ) • 1 - ((2 * D.muAt : ℝ):ℂ) • Qop L) * (Urot D L ε)ᴴ = cj (Urot D L ε) (H0 D L + (ε:ℂ) • WW D L) := by rw [Hel_split]; rfl
    unfold Hmu Hhat; rw [cjd, ve, second_order hD (by omega), sV, sD, ← Finset.smul_sum, ← hκ]
    exact assemble kJ _ _ _ _ _ _ _ _ _
  · exact (hx_herm D _ _).rsmul _
  · exact (Al.smul _ (Al.hx x (Finset.mem_singleton_self x))).even
  · exact ((hx_cons _ x).smul _).commQ
  · rw [mul_smul_comm, smul_mul_assoc, ← hx_q]
  · have g := hx_gap hD (o := oT L) x v
    have e : ev v ((κ:ℂ) • D.hx (oT L) x) = (κ:ℂ) * ev v (D.hx (oT L) x) := by unfold ev; rw [act_smul, inner_smul_right]
    rw [e, Complex.re_ofReal_mul]
    have : D.g / ε^2 = κ * 0.018 := by rw [hκ]; unfold Local.g; field_simp
    rw [this, mul_assoc]; exact mul_le_mul_of_nonneg_left g k0.le
  · show Herm (D.QX _ * _ * D.QX _); unfold Herm
    rw [conjTranspose_mul, conjTranspose_mul, show (D.QX (ixX (eD i)))ᴴ = _ from QX_herm D _, show (ixB D L κ ε (eD i))ᴴ = _ from hhm _, mul_assoc]
  · have q := Al.QX (o := oT L) hD (X := ixX (eD i)); exact ((q.mul' (hal _)).mul' q).even
  · exact (((QX_cons hD _).mul (hcs _)).mul (QX_cons hD _)).commQ
  · show D.QX _ * _ * D.QX _ = D.QX _ * (D.QX _ * _ * D.QX _) * D.QX _
    simp only [mul_assoc, qq]; simp only [← mul_assoc, qq]
  · exact (show Herm (V (eV i).1) by simpa using vo.sy (eV i).1).rsmul _
  · exact (Al.smul _ (vo.al _)).even
  · exact ((vo.cs _).smul _).commQ
  · -- incident sums of the `Q`-letters
    rw [Equiv.sum_comp eD fun i => if x ∈ ixX i then ((ixX i).card:ℝ)^6 * opN (ixF D L κ ε i) else 0, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have ke : 0 < 1 / (D.aStar * ε) := by positivity
    have s1 : ∀ e : Link L, (if x ∈ e.set then (e.set.card:ℝ)^6 * opN (ixF D L κ ε (.inl e)) else 0) ≤ if x ∈ e.set then 2^6 * (1 / (D.aStar * ε) * wc' D) else 0 := fun e => by
      split_ifs
      · refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast set_card e) 6) ((hF _).trans ((opN_smul' _ _).trans ?_)) (opN_nonneg _) (by positivity)
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), k1]; exact mul_le_mul_of_nonneg_left (We_le e) ke.le
      · exact le_rfl
    have s3 : ∀ e : Link L, (if x ∈ e.set then (e.set.card:ℝ)^6 * opN (ixF D L κ ε (.inr (.inr e))) else 0) ≤ if x ∈ e.set then 2^6 * (1 / (D.aStar * ε) * cF D) else 0 := fun e => by
      split_ifs
      · refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast set_card e) 6) ((hF _).trans ((opN_smul' _ _).trans ?_)) (opN_nonneg _) (by positivity)
        rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]; exact mul_le_mul k2' (ph_le e) (opN_nonneg _) ke.le
      · exact le_rfl
    have s2 : ∀ p : Link L × Link L, (if x ∈ pU p then ((pU p).card:ℝ)^6 * opN (ixF D L κ ε (.inr (.inl p))) else 0) ≤ if x ∈ p.1.set ∪ p.2.set ∧ Mt p.1 p.2 then 4^6 * (1 / (D.aStar * ε) * aB D) else 0 := fun p => by
      by_cases hm : Mt p.1 p.2
      · by_cases hx : x ∈ pU p
        · rw [if_pos hx, if_pos ⟨hx, hm⟩]
          refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast pU_card p) 6) ((hF _).trans ((opN_smul' _ _).trans ?_)) (opN_nonneg _) (by positivity)
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact mul_le_mul k2' (A2_le hD _ _) (opN_nonneg _) ke.le
        · rw [if_neg hx, if_neg fun h => hx h.1]
      · have z : ixF D L κ ε (.inr (.inl p)) = 0 := by
          show D.QX (pU p) * (_ • A2 D L p.1 p.2) * D.QX (pU p) = 0; rw [A2_far hD hm]; simp
        rw [z, opN_zero', mul_zero, ite_self, if_neg fun h => hm h.2]
    have t1 := (Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => s1 e).trans (edges_at x (by positivity))
    have t2 := (Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => s2 e).trans (pairs_at x (by positivity))
    have t3 := (Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => s3 e).trans (edges_at x (by positivity))
    refine (add_le_add t1 (add_le_add t2 t3)).trans ?_
    rw [div_div]
    have : (256 * wc' D + 262144 * aB D + 256 * cF D + 1100 * C) / (D.aStar * ε) = 1 / (D.aStar * ε) * (256 * wc' D + 262144 * aB D + 256 * cF D + 1100 * C) := by ring
    rw [this]; nlinarith [mul_nonneg ke.le hC]
  · -- incident sums of `V`
    rw [Equiv.sum_comp eV fun X => if x ∈ X.1 then (X.1.card:ℝ)^6 * opN ((κ:ℂ) • V X.1) else 0]
    have s : ∑ X : {X : Finset (Site L) // X.Nonempty}, (if x ∈ X.1 then (X.1.card:ℝ)^6 * opN ((κ:ℂ) • V X.1) else 0) ≤ ∑ X : Finset (Site L), (if x ∈ X then (X.card:ℝ)^6 * opN ((κ:ℂ) • V X) else 0) := by
      refine (Finset.sum_map Finset.univ (Function.Embedding.subtype _) fun X : Finset (Site L) => if x ∈ X then (X.card:ℝ)^6 * opN ((κ:ℂ) • V X) else 0).symm.le.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun X _ _ => ?_)
      split_ifs
      · have := opN_nonneg ((κ:ℂ) • V X); positivity
      · exact le_rfl
    refine s.trans ?_
    calc _ ≤ ∑ X : Finset (Site L), 1100 * κ * (if x ∈ X then 2^X.card * opN (V X) else 0) := by
          refine Finset.sum_le_sum fun X _ => ?_
          split_ifs
          · have a := six_le X.card; have b := opN_smul' (κ:ℂ) (V X)
            rw [Complex.norm_real, Real.norm_of_nonneg k0.le] at b
            calc _ ≤ (1100 * 2^X.card) * (κ * opN (V X)) := mul_le_mul a b (opN_nonneg _) (by positivity)
              _ = _ := by ring
          · simp
      _ ≤ 1100 * κ * (C * ε^3) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (vn x) (by positivity)
      _ = 1100 * C / D.aStar * ε := by rw [hκ]; field_simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ ha.le) h0.le; linarith
#print axioms I_1s_proof
end FH.HX
