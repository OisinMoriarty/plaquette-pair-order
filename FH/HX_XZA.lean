/-
FH.HX_XZA: the fields `h1`, `h14` of FH.R5_All REDUCED to their expansion statements.
* `H14x_of`: `H14x` from `S14x`: `Z(±u_*) ≤ (1+δ) Z(0)` (what the expansion of Part H.7 gives), with the same order of constants;
* `H1hypU_of`: `H1hypU` from its case `h = +h_N` (gauge transformation `(-1)^Q` of one layer).
-/
import FH.HX_XZ

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HI
/-- (Z1) at one point from the ratio of partition functions at the same point; the proof is that of `H_14_of` in FH.H_Chain -/
theorem Z1_at (D : Local) (hg : 0 ≤ D.g) (hcons : Conserve D) {δ ε μ β : ℝ} (hδ : 0 < δ) {L : ℕ} [NeZero L] (hb1 : Nn L ≤ β)
    (H : ∀ u, (u = uStar D ε ∨ u = -uStar D ε) → pf β (Hmu D L ε μ - (u:ℂ) • Sop L) ≤ (1 + δ) * pf β (Hmu D L ε μ)) {m : ℕ} (hm : 1 ≤ m) :
    PrS β (Hmu D L ε μ) m ≤ 2 * (1 + δ) * Real.exp (-(β * uStar D ε * m)) := by
  have hNp : 0 < Nn L := by unfold Nn; have := Lpos (L := L); positivity
  have hβ : 0 < β := by linarith
  have hH := Hmu_herm D L ε μ
  have hu : 0 ≤ uStar D ε := by unfold uStar; positivity
  have hcS : Hmu D L ε μ * Sop L = Sop L * Hmu D L ε μ := by
    unfold Hmu; rw [sub_mul, mul_sub, (hcons L inferInstance ε).2, smul_mul_assoc, mul_smul_comm]
    congr 2; unfold Qop Sop; rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext s; ring
  have p1 := chernoff hH (spinS L) hcS (m := m) hβ hu (H _ (Or.inl rfl))
  have hneg : diagonal (fun s => ((-spinS L s : ℝ) : ℂ)) = -Sop L := by
    unfold Sop; ext a b; by_cases h : a = b
    · subst h; simp
    · simp [h]
  have p2 := chernoff hH (fun s => -spinS L s) (by rw [hneg, mul_neg, neg_mul, hcS]) (m := m) (δ := δ) hβ hu (by
    have := H _ (Or.inr rfl)
    rw [hneg, smul_neg, ← neg_smul]; push_cast at this; exact this)
  have h0' : Hmu D L ε μ = Hmu D L ε μ - ((0:ℝ):ℂ) • diagonal fun s => (spinS L s : ℂ) := by simp
  unfold PrS
  have cast : (diagonal fun s => if (m:ℝ) ≤ |spinS L s| then (1:ℂ) else 0) = diagonal fun s => ((if (m:ℝ) ≤ |spinS L s| then 1 else 0 : ℝ) : ℂ) := by
    congr 1; funext s; split_ifs <;> simp
  rw [cast]
  have union : ∀ s, (if (m:ℝ) ≤ |spinS L s| then (1:ℝ) else 0) ≤ (if (m:ℝ) ≤ spinS L s then 1 else 0) + if (m:ℝ) ≤ -spinS L s then 1 else 0 := by
    intro s; by_cases h : (m:ℝ) ≤ |spinS L s|
    · rw [if_pos h]
      rcases le_abs.mp h with h | h
      · rw [if_pos h]; split_ifs <;> norm_num
      · rw [if_pos h]; split_ifs <;> norm_num
    · rw [if_neg h]; split_ifs <;> norm_num
  have g3 : ∀ g : Fock L → ℝ, (gib β (Hmu D L ε μ) (diagonal fun s => (g s : ℂ))).re = (∑ s, dw β (Hmu D L ε μ) s * g s) / ∑ s, dw β (Hmu D L ε μ) s := by
    intro g; conv_lhs => rw [h0']
    rw [charge_gib hH (spinS L) hcS]; simp
  rw [g3] at p1 p2 ⊢
  have Wp : 0 < ∑ s, dw β (Hmu D L ε μ) s := Finset.sum_pos (fun s _ => (gexp_diag hH β s).2) Finset.univ_nonempty
  have hsum : (∑ s, dw β (Hmu D L ε μ) s * (if (m:ℝ) ≤ |spinS L s| then (1:ℝ) else 0)) / ∑ s, dw β (Hmu D L ε μ) s
      ≤ (∑ s, dw β (Hmu D L ε μ) s * (if (m:ℝ) ≤ spinS L s then (1:ℝ) else 0)) / ∑ s, dw β (Hmu D L ε μ) s
        + (∑ s, dw β (Hmu D L ε μ) s * (if (m:ℝ) ≤ -spinS L s then (1:ℝ) else 0)) / ∑ s, dw β (Hmu D L ε μ) s := by
    rw [← add_div, ← Finset.sum_add_distrib]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => ?_) Wp.le
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (union s) (gexp_diag hH β s).2.le
  linarith
end FH.HI
namespace FH.HX.Pe
open FH FHG FH.HI FH.HR FH.HX FH.T.U FH.T.U.X
variable [FHGR.U.Item3]
/-- NAMED: the expansion statement behind Theorem H.14 (l. 2413): `Z(±u_*)/Z(0) ≤ 1 + δ`; hypotheses and order of constants of `H14x` -/
def S14x (rk : FHG.RankRule) (D : Local) (M : Model) : Prop :=
  ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, ∀ δ > 0, ∃ L1 : ℕ, ∀ ε, Par.Ok F t { q with ε := ε } → ∀ L : ℕ, ∀ nz : NeZero L, Even L → L1 ≤ L →
    ∀ μ, SupH rk M F q ε μ L → ∀ β, Allowed D.τ L β → (Nn L ≤ β ∧ β ≤ (Nn L)^4) → ∀ u, (u = uStar D ε ∨ u = -uStar D ε) → pf β (Hmu D L ε μ - (u:ℂ) • Sop L) ≤ (1 + δ) * pf β (Hmu D L ε μ)
/-- **the field `h14` from `S14x`** -/
theorem H14x_of {D : Local} (hD : D.Good) (rk : FHG.RankRule) {M : Model} (h : S14x rk D M) : H14x rk D M := by
  intro F hF hτ
  obtain ⟨t, h⟩ := h F hF hτ
  refine ⟨t, fun q δ hδ => ?_⟩
  obtain ⟨L1, h⟩ := h q δ hδ
  exact ⟨L1, fun ε ok L nz ev hL μ hS β hA hr m hm => Z1_at D (g_pos hD).le (conserve hD) hδ hr.1 (h ε ok L nz ev hL μ hS β hA hr) hm⟩
/-- NAMED: Theorem H.1 for `h = +h_N` only -/
def H1p (rk : FHG.RankRule) (D : Local) (M : Model) : Prop :=
  ∃ CT : ℝ, 0 < CT ∧ ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ (q : Par) (c Cβ : ℝ), 0 < c → ∃ L1 : ℕ,
    ∀ ε, FHG.Par.Ok F t { q with ε := ε } → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ μ, SupH rk M F q ε μ L →
    ∀ β, Allowed D.τ L β → (BLow L β ∨ BHigh c Cβ L β) → ∀ j : Bool, H1at D CT ε μ β (hN L) L j
/-- **the field `h1` from `H1p`** -/
theorem H1hypU_of {D : Local} (hD : D.Good) (rk : FHG.RankRule) {M : Model} (h : H1p rk D M) : H1hypU rk D M := by
  obtain ⟨CT, h0, h⟩ := h
  refine ⟨CT, h0, fun F hF hτ => ?_⟩
  obtain ⟨t, h⟩ := h F hF hτ
  refine ⟨t, fun q c Cβ hc => ?_⟩
  obtain ⟨L1, h⟩ := h q c Cβ hc
  refine ⟨L1, fun ε ok L nz ev hL μ m h1 a b d e β hA hr j x hx => ?_⟩
  have k := h ε ok L nz ev hL μ ⟨h1, m, a, b, d, e⟩ β hA hr j
  rcases hx with e | e
  · rw [e]; exact k
  · have hJ : Herm (Jj D.bF j : Matrix (Fock L × Fock L) (Fock L × Fock L) ℂ) := Jj_herm _ j
    have k' := pf_even (N := Qop L) (q := fun s => qtot L s) rfl (Hmu_herm D L ε μ) ((Hmu_cons hD L ε μ).commQ L).symm (b := D.bF) (sysF hD (L := L) ε μ).Nb j hJ (hN L) β
    unfold H1at at k ⊢; rw [e, k']; exact k
/-- the fields `h1`, `h14`, `h15`, `h16` for `modelP`, any prefix, from the three expansion statements `H1p`, `S14x`, `H13x` -/
theorem partH_modelP {D : Local} (hD : D.Good) (rk : FHG.RankRule) (pref) {ℓ : ℝ × ℝ → ℝ} (hℓ : Profile ℓ) (h1 : H1p rk D (FH.P.modelP D pref)) (h14 : S14x rk D (FH.P.modelP D pref))
    (h13 : H13x rk D (FH.P.modelP D pref) ℓ) : H1hypU rk D (FH.P.modelP D pref) ∧ H14x rk D (FH.P.modelP D pref) ∧ H15x rk D (FH.P.modelP D pref) ∧ H16x rk D (FH.P.modelP D pref) :=
  ⟨H1hypU_of hD rk h1, H14x_of hD rk h14, h15_modelP hD rk pref, h16_modelP hD rk pref hℓ (H1hypU_of hD rk h1) h13⟩
end FH.HX.Pe
#print axioms FH.HX.Pe.H14x_of
#print axioms FH.HX.Pe.H1hypU_of
#print axioms FH.HX.Pe.partH_modelP
