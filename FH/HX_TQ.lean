/-
FH.HX_TQ: Proposition H.15 for the pure model with a small field: `H15p`.
-/
import FH.HX_TP
import FH.HX_Bump

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

section S
variable {L : ℕ} [NeZero L]
lemma Hz_pure' {μ M : ℝ} (β : ℝ) (hβ : 0 < β) (hM : 0 < M) (hML : M^4 = L) : Hz L β μ M 8 := Hz_pure hβ hM hML
/-- positivity of functions of `P` -/
lemma gP_nn {ρ : SOp L} (st : IsState ρ) {h : ℝ → ℝ} (h0 : ∀ t, 0 ≤ h t) : 0 ≤ (ex ρ (gP L h)).re := by
  have e : gP L h = (gP L fun t => Real.sqrt (h t))ᴴ * gP L fun t => Real.sqrt (h t) := by
    rw [gP_fn, gP_fn, fnP_h, fnP_mul]; congr 1; funext t; exact (Real.mul_self_sqrt (h0 t)).symm
  rw [e]; exact ex_sq_nn st _
lemma gP_mono {ρ : SOp L} (st : IsState ρ) {h h' : ℝ → ℝ} (e : ∀ t, h t ≤ h' t) : (ex ρ (gP L h)).re ≤ (ex ρ (gP L h')).re := by
  have := gP_nn st (h := fun t => h' t - h t) fun t => sub_nonneg.mpr (e t)
  have k : gP L (fun t => h' t - h t) = gP L h' - gP L h := by rw [gP_fn, gP_fn, gP_fn, fnP_sub]
  rw [k, ex_sub', Complex.sub_re] at this; linarith
lemma gP_one : gP L (fun _ => 1) = 1 := by rw [gP_fn, fnP_one]
lemma dG_gP (β μ : ℝ) (φ : ℝ → ℝ) : dG β (Hm L μ) (gP L φ) = (ex (rG β (Hm L μ)) (gP L fun t => φ t * φ t)).re := by
  unfold dG; rw [gib_rG, gP_fn, fnP_h, fnP_mul]; rfl
lemma dG_one (β μ : ℝ) : dG β (Hm L μ) (1 : SOp L) = 1 := by
  unfold dG; rw [gib_rG, conjTranspose_one, one_mul]; unfold ex; rw [mul_one, (rG_state (Hm_h μ) β).tr]; simp
lemma gP_id : gP L (fun t => t) = Pop (bS L) := by unfold gP; exact fcal_id Pop_h
/-- the zero mode under a low filter -/
lemma dG_b0 (β μ : ℝ) {φ : ℝ → ℝ} {a : ℝ} (h : ∀ t, a < t → φ t = 0) : dG β (Hm L μ) (bp (bS L) 0 * gP L φ) ≤ a * dG β (Hm L μ) (gP L φ) := by
  have st := rG_state (Hm_h (L := L) μ) β
  have e : dG β (Hm L μ) (bp (bS L) 0 * gP L φ) = (ex (rG β (Hm L μ)) (gP L fun t => φ t * (t * φ t))).re := by
    unfold dG; rw [gib_rG, conjTranspose_mul, mul_assoc, ← mul_assoc (bp (bS L) 0)ᴴ, show (bp (bS L) 0)ᴴ * bp (bS L) 0 = Pop (bS L) from rfl, ← gP_id, gP_fn, gP_fn, fnP_h, fnP_mul, fnP_mul]; rfl
  have e2 : a * dG β (Hm L μ) (gP L φ) = (ex (rG β (Hm L μ)) (gP L fun t => a * (φ t * φ t))).re := by
    rw [dG_gP, ← Complex.re_ofReal_mul, ← ex_smul']; congr 2
    have : gP L (fun t => a * (φ t * φ t)) = gP L (fun _ => a) * gP L (fun t => φ t * φ t) := by rw [gP_fn, gP_fn, gP_fn, fnP_mul]
    have k : gP L (fun _ => a) = (a:ℂ) • 1 := by unfold gP; rw [fcal_def Pop_h, show (diagonal fun i => (a:ℂ)) = (a:ℂ) • (1 : SOp L) from (smul_one_eq_diagonal _).symm, mul_smul_comm, mul_one, smul_mul_assoc, eU_mul]
    rw [this, k, smul_mul_assoc, one_mul]
  rw [e, e2]; refine gP_mono st fun t => ?_
  by_cases k : a < t
  · rw [h t k]; simp
  · nlinarith [mul_self_nonneg (φ t)]
end S
/-- one filter pair -/
lemma one_pair {φ φ' : ℝ → ℝ} {w : ℝ} (h : Pr φ φ' w) (hs : ∀ t, (0.01:ℝ) < t → φ t = 0) : ∃ μ1 : ℝ, 0 < μ1 ∧ ∃ L1 : ℕ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ β μ M : ℝ,
    |μ| ≤ μ1 → Nn L ≤ β → 0 < M → M^4 = L → ((Nn L)⁻¹)^4 ≤ dG β (Hm L μ) (gP L φ) → dG β (Hm L μ) (gP L φ') ≤ M * dG β (Hm L μ) (gP L φ) → False := by
  obtain ⟨c, hc, H⟩ := cutC h
  obtain ⟨μ1, h1, L1, S⟩ := seed_zero (C0 := 7 * c^2 + 8 + 8) (by nlinarith)
  refine ⟨min μ1 1, lt_min h1 one_pos, max L1 4, fun L nz hev hL β μ M hμ hβ hM hML hp hpp => ?_⟩
  obtain ⟨K, Le⟩ := H L nz μ (hμ.trans (min_le_right _ _))
  have N0 := Nn_pos (L := L)
  obtain ⟨J, W⟩ := wdOf hc (by norm_num) ((le_max_right _ _).trans hL) hβ hM hML (Hz_pure (N0.trans_le hβ) hM hML) K Le hp hpp
  have a := S L nz hev ((le_max_left _ _).trans hL) β μ M _ J (hμ.trans (min_le_left _ _)) W
  have b := dG_b0 (L := L) β μ hs
  have p0 : 0 < dG β (Hm L μ) (gP L φ) := lt_of_lt_of_le (by positivity) hp
  linarith
/-- finitely many thresholds -/
lemma fin_thr (P : ℕ → ℝ → ℕ → Prop) (h : ∀ i, ∃ μ1 : ℝ, 0 < μ1 ∧ ∃ L1 : ℕ, ∀ μ : ℝ, |μ| ≤ μ1 → ∀ L, L1 ≤ L → P i μ L) (n : ℕ) :
    ∃ μ1 : ℝ, 0 < μ1 ∧ ∃ L1 : ℕ, ∀ i < n, ∀ μ : ℝ, |μ| ≤ μ1 → ∀ L, L1 ≤ L → P i μ L := by
  induction n with
  | zero => exact ⟨1, one_pos, 0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨a, a0, A, hA⟩ := ih; obtain ⟨b, b0, B, hB⟩ := h n
    refine ⟨min a b, lt_min a0 b0, max A B, fun i hi μ hμ L hL => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with k | k
    · exact hA i k μ (hμ.trans (min_le_left _ _)) L ((le_max_left _ _).trans hL)
    · rw [k]; exact hB μ (hμ.trans (min_le_right _ _)) L ((le_max_right _ _).trans hL)
/-- the filters -/
def wd : ℝ := 0.005/68
def ph (i : ℕ) (t : ℝ) : ℝ := 1 - stp ((t - (0.005 + 2 * i * wd)) / wd)
lemma ph_one {i : ℕ} {t : ℝ} (h : t ≤ 0.005 + 2 * i * wd) : ph i t = 1 := by
  unfold ph; rw [stp_zero, sub_zero]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by unfold wd; norm_num)
lemma ph_zero {i : ℕ} {t : ℝ} (h : 0.005 + 2 * i * wd + wd ≤ t) : ph i t = 0 := by
  have w0 : 0 < wd := by unfold wd; norm_num
  unfold ph; rw [stp_one, sub_self]; rw [le_div_iff₀ w0]; linarith
lemma ph_b (i : ℕ) (t : ℝ) : 0 ≤ ph i t ∧ ph i t ≤ 1 := by unfold ph; constructor <;> linarith [stp_nn ((t - (0.005 + 2 * i * wd)) / wd), stp_le ((t - (0.005 + 2 * i * wd)) / wd)]
lemma ph_pr (i : ℕ) : Pr (ph i) (ph (i+1)) wd where
  w0 := by unfold wd; norm_num
  sm := by unfold ph; exact contDiff_const.sub (stp_smooth.comp ((contDiff_id.sub contDiff_const).div_const _))
  b := ph_b i
  b' := ph_b (i+1)
  one := fun t h => ph_one (by
    have w0 : 0 < wd := by unfold wd; norm_num
    by_contra k; push_neg at k; push_cast at k; exact h (ph_zero (by linarith)))
  sep := fun s t h h' => by
    have w0 : 0 < wd := by unfold wd; norm_num
    have a : s < 0.005 + 2 * i * wd + wd := by by_contra k; exact h (ph_zero (not_lt.mp k))
    have b : 0.005 + 2 * ((i+1 : ℕ):ℝ) * wd < t := by by_contra k; exact h' (ph_one (not_lt.mp k))
    push_cast at b; rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
/-- pigeonhole along the filters -/
lemma pig (p : ℕ → ℝ) {M : ℝ} (hM : 1 ≤ M) (h0 : 0 < p 0) (n : ℕ) : (∃ i < n, p 0 ≤ p i ∧ p (i+1) ≤ M * p i) ∨ M^n * p 0 ≤ p n := by
  induction n with
  | zero => right; simp
  | succ n ih =>
    rcases ih with ⟨i, hi, h⟩ | h
    · exact Or.inl ⟨i, by omega, h⟩
    · by_cases k : p (n+1) ≤ M * p n
      · refine Or.inl ⟨n, by omega, ?_, k⟩
        exact (le_mul_of_one_le_left h0.le (one_le_pow₀ hM)).trans h
      · right; push_neg at k; rw [pow_succ']; have := mul_le_mul_of_nonneg_left h (show 0 ≤ M by linarith); rw [mul_assoc]; linarith

/-- **Proposition H.15 for the pure model**, `|μ| ≤ μ1` -/
theorem H15p : ∃ μ1 : ℝ, 0 < μ1 ∧ ∃ K : ℝ, 0 ≤ K ∧ ∃ L1 : ℕ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ β μ : ℝ, |μ| ≤ μ1 → Nn L ≤ β → HI.H24 (bS L) (Hm L μ) β K := by
  obtain ⟨μa, ha, La, A⟩ := fin_thr (fun i μ L => ∀ _ : NeZero L, Even L → ∀ β M : ℝ, i < 32 → Nn L ≤ β → 0 < M → M^4 = L → ((Nn L)⁻¹)^4 ≤ dG β (Hm L μ) (gP L (ph i)) → dG β (Hm L μ) (gP L (ph (i+1))) ≤ M * dG β (Hm L μ) (gP L (ph i)) → False) (fun i => by
    by_cases hi : i < 32
    · obtain ⟨μ1, h1, L1, S⟩ := one_pair (ph_pr i) (fun t ht => ph_zero (by
        have w0 : 0 < wd := by unfold wd; norm_num
        have : (i:ℝ) ≤ 31 := by exact_mod_cast (by omega : i ≤ 31)
        have : (i:ℝ) * wd ≤ 31 * wd := mul_le_mul_of_nonneg_right this w0.le
        have e : wd = 0.005/68 := rfl
        nlinarith))
      exact ⟨μ1, h1, L1, fun μ hμ L hL nz hev β M _ => S L nz hev hL β μ M hμ⟩
    · exact ⟨1, one_pos, 0, fun μ _ L _ _ _ β M h => absurd h hi⟩) 32
  have P1 : Pr (fun _ => (1:ℝ)) (fun _ => 1) 1 := ⟨one_pos, contDiff_const, fun _ => ⟨zero_le_one, le_rfl⟩, fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ => rfl, fun _ _ _ h => absurd rfl h⟩
  obtain ⟨c, hc, H⟩ := cutC P1
  obtain ⟨μb, hb, Lb, S⟩ := seed_zero (C0 := 7 * c^2 + 8 + 8) (by nlinarith)
  have K4 := KW_nn (7 * c^2 + 8 + 8)
  refine ⟨min (min μa μb) 1, lt_min (lt_min ha hb) one_pos, 8 * KW (7 * c^2 + 8 + 8) + 4, by linarith, max (max La Lb) 4, fun L nz hev hL β μ hμ hβ => ?_⟩
  have hμa := (hμ.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hμb := (hμ.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hLa := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hLb := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have L4 := (le_max_right _ _).trans hL
  have L4r : (4:ℝ) ≤ L := by exact_mod_cast L4
  have N0 := Nn_pos (L := L)
  have β0 := N0.trans_le hβ
  have st := rG_state (Hm_h (L := L) μ) β
  obtain ⟨M, hM1, hML⟩ : ∃ M : ℝ, 1 ≤ M ∧ M^4 = L := by
    refine ⟨Real.sqrt (Real.sqrt L), ?_, ?_⟩
    · rw [Real.one_le_sqrt, Real.one_le_sqrt]; linarith
    · rw [show (4:ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
  have M0 : 0 < M := by linarith
  have hz := Hz_pure (L := L) (μ := μ) β0 M0 hML
  have NM : (Nn L)^4 = M^32 := by unfold Nn; rw [← hML]; ring
  have d1 := dG_one (L := L) β μ
  obtain ⟨K, Le⟩ := H L nz μ (hμ.trans (min_le_right _ _))
  have N1 : ((Nn L)⁻¹)^4 ≤ 1 := pow_le_one₀ (inv_pos.mpr N0).le (inv_le_one_of_one_le₀ (by unfold Nn; nlinarith))
  obtain ⟨J, W⟩ := wdOf hc (by norm_num) L4 hβ M0 hML hz K Le (by rw [gP_one, d1]; exact N1) (by rw [gP_one, d1]; linarith)
  rw [gP_one] at W
  refine ⟨?_, ?_, fun u hu hu2 => ?_⟩
  · -- low mass
    by_contra hcon; push_neg at hcon
    rw [gib_rG, show (HI.fcal (Pop (bS L)) fun t => if 0 ≤ t ∧ t ≤ mOrd/4 then 1 else 0) = gP L (fun t => if 0 ≤ t ∧ t ≤ mOrd/4 then 1 else 0) by
      unfold gP; congr 1; funext t; rw [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]] at hcon
    set p : ℕ → ℝ := fun i => dG β (Hm L μ) (gP L (ph i)) with hp
    have p0 : ((Nn L)^4)⁻¹ < p 0 := hcon.trans_le (by
      simp only [hp]; rw [dG_gP]; refine gP_mono st fun t => ?_
      split_ifs with h
      · rw [ph_one]; norm_num; have := h.2; unfold mOrd at this; norm_num at this ⊢; linarith
      · exact mul_self_nonneg _)
    have p0' : 0 < p 0 := lt_trans (by positivity) p0
    rcases pig p hM1 p0' 32 with ⟨i, hi, h1, h2⟩ | h
    · exact A i hi μ hμa L hLa nz hev β M hi hβ M0 hML (by rw [inv_pow]; exact p0.le.trans h1) h2
    · have : p 32 ≤ 1 := by
        simp only [hp]; rw [dG_gP]
        have := gP_mono (L := L) st (h := fun t => ph 32 t * ph 32 t) (h' := fun _ => 1) fun t => mul_le_one₀ (ph_b 32 t).2 (ph_b 32 t).1 (ph_b 32 t).2
        refine this.trans ?_; rw [gP_one]; unfold ex; rw [mul_one, st.tr]; simp
      have k := mul_lt_mul_of_pos_left p0 (show 0 < (Nn L)^4 by positivity)
      rw [mul_inv_cancel₀ (by positivity), NM] at k; linarith
  · have a := S L nz hev hLb β μ M 1 J hμb W
    rw [d1, mul_one, mul_one] at a
    have e : dG β (Hm L μ) (bp (bS L) 0) = (HI.gib β (Hm L μ) (Pop (bS L))).re := rfl
    rw [e] at a; unfold mOrd; norm_num at a ⊢; linarith
  · have a := mode_sum W hu hu2
    have b := card_disk (L := L) hu
    rw [d1, mul_one] at a; simp only [mul_one] at a
    rw [← Real.sqrt_eq_rpow]
    have t : ∀ q : HI.Site L, (HI.gib β (Hm L μ) ((bp (bS L) q)ᴴ * bp (bS L) q)).re + (HI.gib β (Hm L μ) (bp (bS L) q * (bp (bS L) q)ᴴ)).re ≤ 2 * dG β (Hm L μ) (bp (bS L) q) + 2 / Nn L := fun q => by
      have k := d_diff (β := β) (μ := μ) (g := (1 : SOp L)) q
      rw [d1, mul_one, mul_one, mul_one] at k
      have k2 := (abs_le.mp k).1
      have e : dG β (Hm L μ) (bp (bS L) q)ᴴ = (HI.gib β (Hm L μ) (bp (bS L) q * (bp (bS L) q)ᴴ)).re := by unfold dG; rw [conjTranspose_conjTranspose]
      have e' : dG β (Hm L μ) (bp (bS L) q) = (HI.gib β (Hm L μ) ((bp (bS L) q)ᴴ * bp (bS L) q)).re := rfl
      linarith
    have s := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ.filter fun q : HI.Site L => 0 < pinf q ∧ pinf q ≤ u) => t q
    rw [Finset.sum_add_distrib (f := fun q => 2 * dG β (Hm L μ) (bp (bS L) q)), ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at s
    have c2 : ((Finset.univ.filter fun q : HI.Site L => 0 < pinf q ∧ pinf q ≤ u).card : ℝ) * (2 / Nn L) ≤ 4 * u^2 := by
      rw [mul_div_assoc', div_le_iff₀ N0]; linarith
    have us : u^2 ≤ Real.sqrt u := by
      refine Real.le_sqrt_of_sq_le ?_; have : u^3 ≤ 1 := pow_le_one₀ hu.le (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left this hu.le]
    have r0 := Real.sqrt_nonneg u
    refine (le_of_eq ?_).trans (s.trans (by linarith))
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : 0 < pinf q ∧ pinf q ≤ u
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
end FH.HX.Pm
#print axioms FH.HX.Pm.H15p
