/-
FH.HX_RE: the field `near` of `FH.T.U.Y.OnD` from Lemma H.3 (`H_3_proof`), given exactly three inputs:
`TieN` (the scalar of `Tie` is `O(ε)` per site and unit time; `Tie` leaves it free), `G1v` (one clause of Lemma G.1) and `UpX` ((G5) for the pure model on tori).
Half filling, positivity and the limit `g_X` are proved here.
-/
import FH.HX_A1z
import FH.T_Std
import FH.G_Stmt1

open Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

/-- `Tie` with a normalised scalar -/
structure TieN (D : Local) (M : FHG.Model) (Ca : ℝ) : Prop where
  tau : M.τ = D.τ
  tr : ∀ ε μ (L : ℕ) (_ : NeZero L), 0 < ε → Even L → 4 ≤ L → |μ| ≤ 1 → ∃ a : ℝ, |a| ≤ Ca * ε * (D.τ * Nn L) ∧ ∀ J : ℕ, 0 < J →
    pf (D.τ * J) (Hmu D L ε μ) = Real.exp (a * J) * FHG.trE (M.τ * J) ((M.lay ε (FHG.tor L)).K μ 0 0)
/-- the clause of Lemma G.1 that is used -/
def G1v (M : FHG.Model) : Prop := ∃ ε₁ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₁ → ∀ μ, |μ| ≤ 1 → ∀ L : ℕ, Even L → 4 ≤ L → ∀ β, 1 ≤ β →
  |(M.lay ε (FHG.tor L)).pr β μ 0 0 - FHG.pinf M ε μ| ≤ C * ((L : ℝ)⁻¹ + β⁻¹)
lemma G1v_of {M : FHG.Model} (h : FHG.G_1 M) : G1v M := by
  obtain ⟨e, he, C, hC, h⟩ := h
  exact ⟨e, he, C, hC, fun ε a b μ hμ L ev hL β hβ => ((h ε a b).2 μ hμ L ev hL β hβ).2⟩
/-- (G5) on tori after completing the square: `e_X(v) ≥ E_X - vN/2 - K v² N - C L` -/
def UpX : Prop := ∃ K C : ℝ, 0 ≤ K ∧ ∃ LX : ℕ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → LX ≤ L → ∀ v, |v| ≤ 1 → EX L - v / 2 * Nn L - K * v ^ 2 * Nn L - C * L ≤ eX L v

/-- minus the energy per site of the pure layer -/
def gL (L : ℕ) [NeZero L] (v : ℝ) : ℝ := -eX L v / Nn L
lemma eX0 (L : ℕ) [NeZero L] : eX L 0 = EX L := by unfold eX EX; simp
/-- half filling of a ground state -/
lemma eX_half {L : ℕ} [NeZero L] (hE : Even L) (hL : 4 ≤ L) (v : ℝ) : eX L v ≤ EX L - v / 2 * Nn L := by
  obtain ⟨ψ, n1, h1, h2⟩ := half hE hL
  have h := gs_le (HX L - (v:ℂ) • nS L) ψ n1
  have o : (Inner.inner ℂ ψ ψ : ℂ) = 1 := by rw [inner_self_eq_norm_sq_to_K, n1]; simp
  have e : act (nS L) ψ = ((Nn L / 2 : ℝ):ℂ) • ψ := by
    rw [nS_diag]; ext s; rw [act_dg]; show _ = _ * ψ s
    by_cases hs : ψ s = 0
    · rw [hs]; simp
    · have : (2:ℝ) * occ s = (L:ℝ)^2 := by exact_mod_cast h2 s hs
      congr 2; unfold Nn; linarith
  have : (ev ψ (HX L - (v:ℂ) • nS L)).re = EX L - v / 2 * Nn L := by
    unfold ev; rw [act_sub, act_smul, h1, e, inner_sub_right, inner_smul_right, inner_smul_right, inner_smul_right, o, mul_one, mul_one, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]; ring
  unfold eX; linarith
lemma pf_bd {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {H : Matrix n n ℂ} (hH : Herm H) {β : ℝ} (hβ : 0 < β) :
    -(β * gs H) ≤ Real.log (pf β H) ∧ Real.log (pf β H) ≤ Real.log (Fintype.card n) - β * gs H := by
  have Z := pf_pos hH β
  have c0 : (0:ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  constructor
  · have g : -(β⁻¹ * Real.log (pf β H)) ≤ gs H := gs_ge_of hH fun v hv => by
      have := lower_of_pf hH hβ v; rw [hv] at this; simpa using this
    have g2 := mul_le_mul_of_nonneg_left g hβ.le
    have : β * -(β⁻¹ * Real.log (pf β H)) = - Real.log (pf β H) := by field_simp
    rw [this] at g2; linarith
  · have h : pf β H ≤ Fintype.card n * Real.exp (-β * gs H) := pf_le_of_lower hH hβ.le (form_ge_gs H)
    have := Real.log_le_log Z h
    rw [Real.log_mul c0.ne' (Real.exp_pos _).ne', Real.log_exp] at this; linarith

/-- Lemma H.3 and Lemma G.1: the infinite-volume pressure of `M` against the pure layer at side `L` -/
theorem near_L {D : Local} (hD : D.Good) {M : FHG.Model} (τ0 : 0 < D.τ) {Ca : ℝ} (hCa : 0 ≤ Ca) (tie : TieN D M Ca) (g1 : G1v M) :
    ∃ C e : ℝ, 0 ≤ C ∧ 0 < e ∧ ∀ ε, 0 < ε → ε ≤ e → ∀ μ, |μ| ≤ 1 → ∀ (L : ℕ) (_ : NeZero L), Even L → 4 ≤ L → |FHG.pinf M ε μ - gL L μ| ≤ C * ε + C * (L:ℝ)⁻¹ := by
  obtain ⟨C3, e3, c3, he3, -, h3⟩ := H_3_proof hD
  obtain ⟨e1, he1, C1, hC1, h1⟩ := g1
  refine ⟨C3 + Ca + C1, min e1 e3, by positivity, lt_min he1 he3, fun ε e0 el μ hμ L nz ev hL => ?_⟩
  obtain ⟨-, h3, -⟩ := h3 ε e0 (el.trans (min_le_right _ _)) L nz ev hL μ hμ
  obtain ⟨a, ha, tr⟩ := tie.tr ε μ L nz e0 ev hL hμ
  have hN := Nn_pos (L := L)
  have hH := Hmu_herm D L ε μ
  have key : ∀ᶠ J : ℕ in atTop, |FHG.pinf M ε μ - gL L μ| ≤ (C3 + Ca) * ε + C1 * (L:ℝ)⁻¹ + (C1 + 8) * (D.τ * J)⁻¹ := by
    have tt : Tendsto (fun J : ℕ => D.τ * (J:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop τ0
    filter_upwards [tt.eventually_ge_atTop 1, eventually_gt_atTop 0] with J hb hJ
    set β := D.τ * (J:ℝ) with hβ
    have b0 : 0 < β := by linarith
    have p := h1 ε e0 (el.trans (min_le_left _ _)) μ hμ L ev hL β hb
    obtain ⟨p1, p2⟩ := pf_bd hH b0
    have t := tr J hJ
    rw [tie.tau] at t
    have Z := pf_pos hH β
    have T0 : 0 < FHG.trE β ((M.lay ε (FHG.tor L)).K μ 0 0) := by
      rw [show pf β (Hmu D L ε μ) = _ from t] at Z; exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp Z
    have lg : Real.log (pf β (Hmu D L ε μ)) = a * J + Real.log (FHG.trE β ((M.lay ε (FHG.tor L)).K μ 0 0)) := by
      rw [show pf β (Hmu D L ε μ) = _ from t, Real.log_mul (Real.exp_pos _).ne' T0.ne', Real.log_exp]
    have sN : (FHG.tor L).N = Nn L := by unfold FHG.Shape.N FHG.tor Nn; ring
    unfold FHG.Layer.pr at p; rw [sN] at p
    generalize Real.log (FHG.trE β ((M.lay ε (FHG.tor L)).K μ 0 0)) = l at *
    have lf := log_fock L
    have aJ : |a * J| ≤ Ca * ε * (β * Nn L) := by
      rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ J from Nat.cast_nonneg J)]
      refine (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg J)).trans (le_of_eq ?_); rw [hβ]; ring
    have q : |l / (β * Nn L) - gL L μ| ≤ (C3 + Ca) * ε + 8 * β⁻¹ := by
      have e : l / (β * Nn L) - gL L μ = (l + β * eX L μ) / (β * Nn L) := by unfold gL; field_simp; ring
      rw [e, abs_div, abs_of_pos (by positivity : 0 < β * Nn L), div_le_iff₀ (by positivity)]
      have r : ((C3 + Ca) * ε + 8 * β⁻¹) * (β * Nn L) = β * (C3 * ε * Nn L) + Ca * ε * (β * Nn L) + 8 * Nn L := by field_simp
      rw [r]
      obtain ⟨x1, x2⟩ := abs_le.mp h3; obtain ⟨y1, y2⟩ := abs_le.mp aJ
      have z1 := mul_le_mul_of_nonneg_left x1 b0.le; have z2 := mul_le_mul_of_nonneg_left x2 b0.le
      rw [abs_le]; constructor <;> linarith
    have s := abs_sub_le (FHG.pinf M ε μ) (l / (β * Nn L)) (gL L μ)
    rw [abs_sub_comm] at p
    linarith
  have li : Tendsto (fun J : ℕ => (C3 + Ca) * ε + C1 * (L:ℝ)⁻¹ + (C1 + 8) * (D.τ * (J:ℝ))⁻¹) atTop (𝓝 ((C3 + Ca) * ε + C1 * (L:ℝ)⁻¹ + (C1 + 8) * 0)) :=
    ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop τ0)).const_mul _).const_add _
  have := ge_of_tendsto li key
  have L0 : (0:ℝ) ≤ (L:ℝ)⁻¹ := by positivity
  have x1 : 0 ≤ C1 * ε := by positivity
  have x2 : 0 ≤ (C3 + Ca) * (L:ℝ)⁻¹ := by positivity
  linarith

/-- **the field `near`** -/
theorem near_of {D : Local} (hD : D.Good) {M : FHG.Model} (τ0 : 0 < D.τ) {Ca : ℝ} (hCa : 0 ≤ Ca) (tie : TieN D M Ca) (g1 : G1v M) (up : UpX) :
    ∃ gX C K em, 0 < em ∧ FH.T.PureNear M gX C K em := by
  obtain ⟨C, e, hC, he, h⟩ := near_L hD τ0 hCa tie g1
  obtain ⟨K, C5, hK, LX, up⟩ := up
  let S : ℕ → ℕ := fun k => 2 * (k + 2)
  haveI nz : ∀ k, NeZero (S k) := fun k => ⟨by show 2 * (k + 2) ≠ 0; omega⟩
  have ev : ∀ k, Even (S k) := fun k => even_two_mul _
  have s4 : ∀ k, 4 ≤ S k := fun k => by show 4 ≤ 2 * (k + 2); omega
  have Sinf : Tendsto (fun k => (S k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k => by show k ≤ 2 * (k + 2); omega) tendsto_id)
  have Si : Tendsto (fun k => ((S k : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp Sinf
  let g : ℕ → ℝ → ℝ := fun k v => gL (S k) v
  have lim : ∀ v, |v| ≤ 1 → ∃ l, Tendsto (fun k => g k v) atTop (𝓝 l) := fun v hv => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun δ hδ => ?_)
    set ε := min e (δ / (8 * (C + 1))) with hε
    have e0 : 0 < ε := lt_min he (by positivity)
    have e1 : C * ε ≤ δ / 8 := by
      have := mul_le_mul_of_nonneg_left (min_le_right e (δ / (8 * (C + 1)))) (by linarith : 0 ≤ C + 1)
      have x : (C + 1) * (δ / (8 * (C + 1))) = δ / 8 := by field_simp
      rw [x, ← hε] at this; linarith
    have ev1 : ∀ᶠ k in atTop, C * ((S k : ℝ))⁻¹ < δ / 8 := by
      have := Si.const_mul C; rw [mul_zero] at this; exact this.eventually_lt_const (by positivity)
    obtain ⟨k0, hk0⟩ := eventually_atTop.mp ev1
    refine ⟨k0, fun k hk => ?_⟩
    have a := h ε e0 (min_le_left _ _) v hv (S k) (nz k) (ev k) (s4 k)
    have b := h ε e0 (min_le_left _ _) v hv (S k0) (nz k0) (ev k0) (s4 k0)
    have a' := hk0 k hk; have b' := hk0 k0 le_rfl
    rw [Real.dist_eq]; show |g k v - g k0 v| < δ
    have t := abs_sub_le (g k v) (FHG.pinf M ε v) (g k0 v)
    rw [abs_sub_comm (g k v) (FHG.pinf M ε v)] at t
    have a2 : |FHG.pinf M ε v - g k v| ≤ C * ε + C * ((S k : ℝ))⁻¹ := a
    have b2 : |FHG.pinf M ε v - g k0 v| ≤ C * ε + C * ((S k0 : ℝ))⁻¹ := b
    linarith
  choose! gX hg using lim
  have g0 := hg 0 (by norm_num)
  refine ⟨gX, C, K, e, he, ⟨fun ε μ a b hμ => ?_, fun v hv => ?_, fun v hv => ?_, ?_, hC, hK⟩⟩
  · have l1 : Tendsto (fun k => |FHG.pinf M ε μ - g k μ|) atTop (𝓝 |FHG.pinf M ε μ - gX μ|) := ((hg μ hμ).const_sub _).abs
    have l2 : Tendsto (fun k => C * ε + C * ((S k : ℝ))⁻¹) atTop (𝓝 (C * ε)) := by have := (Si.const_mul C).const_add (C * ε); rwa [mul_zero, add_zero] at this
    exact le_of_tendsto_of_tendsto' l1 l2 fun k => h ε a b μ hμ (S k) (nz k) (ev k) (s4 k)
  · have l2 : Tendsto (fun k => g k 0 + v / 2 + K * v ^ 2 + C5 * ((S k : ℝ))⁻¹) atTop (𝓝 (gX 0 + v / 2 + K * v ^ 2)) := by
      have := ((g0.add_const (v/2)).add_const (K * v^2)).add (Si.const_mul C5); rwa [mul_zero, add_zero] at this
    refine le_of_tendsto_of_tendsto (hg v hv) l2 ?_
    filter_upwards [eventually_ge_atTop LX] with k hk
    have u := up (S k) (nz k) (ev k) (hk.trans (by show k ≤ 2 * (k + 2); omega)) v hv
    have hN := @Nn_pos (S k) (nz k)
    have S0 : (0:ℝ) < S k := by have := s4 k; exact_mod_cast (by omega : 0 < S k)
    show -eX (S k) v / Nn (S k) ≤ -eX (S k) 0 / Nn (S k) + v / 2 + K * v ^ 2 + C5 * ((S k : ℝ))⁻¹
    rw [eX0, div_le_iff₀ hN]
    have x : (-EX (S k) / Nn (S k) + v / 2 + K * v ^ 2 + C5 * ((S k : ℝ))⁻¹) * Nn (S k) = -EX (S k) + v / 2 * Nn (S k) + K * v^2 * Nn (S k) + C5 * S k := by
      have : ((S k : ℝ))⁻¹ * Nn (S k) = S k := by unfold Nn; field_simp
      rw [add_mul, add_mul, add_mul, div_mul_cancel₀ _ hN.ne', mul_assoc C5, this]
    rw [x]; linarith
  · refine le_of_tendsto_of_tendsto' (g0.add_const (v/2)) (hg v hv) fun k => ?_
    have u := eX_half (ev k) (s4 k) v
    have hN := @Nn_pos (S k) (nz k)
    show -eX (S k) 0 / Nn (S k) + v / 2 ≤ -eX (S k) v / Nn (S k)
    rw [eX0, le_div_iff₀ hN, add_mul, div_mul_cancel₀ _ hN.ne']; linarith
  · refine lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (ge_of_tendsto' g0 fun k => ?_)
    have u := EX_le (L := S k) (s4 k)
    have hN := @Nn_pos (S k) (nz k)
    show 1/2 ≤ -eX (S k) 0 / Nn (S k)
    rw [eX0, le_div_iff₀ hN]; linarith
end FH.HX
#print axioms FH.HX.near_of
