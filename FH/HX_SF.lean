/-
FH.HX_SF: consequences of `TieS` with Lemma G.1 and Theorem G.4 for `p_∞`: `near` (the field of FH.U_All) and subgradients; then `partH` without a hypothesis on subgradients.
-/
import FH.HX_SE

open Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

/-- **`near`**: `UpX` from G.4, `G1v` from G.1, `TieN` from `TieS` -/
theorem near_of_TieS {D : Local} {M : FHG.Model} {Ca : ℝ} (hD : D.Good) (hCa : 0 ≤ Ca) (tie : TieS D M Ca) (g1 : FHG.G_1 M) (g4 : FHG.G_4) :
    ∃ gX C K em, 0 < em ∧ FH.T.PureNear M gX C K em :=
  near_of hD hD.τpos hCa (TieN_of hD.τpos.le tie) (G1v_of g1) (UpX_of g4)

lemma LinkAt.minE_eq {D : Local} {L : ℕ} [NeZero L] {ε c : ℝ} {l : FHG.Layer (FHG.tor L)} {W : Matrix (Fock L) l.ι ℝ} (k : LinkAt D L ε l c W) (μ : ℝ) :
    FHG.minE (l.K μ 0 0) = gs (Hmu D L ε μ) + c * Nn L := by
  have back : ∀ v : Vec (Fock L), ∃ w : Vec l.ι, (WithLp.toLp 2 fun i => ∑ j, cxr W i j * w j : Vec (Fock L)) = v := fun v =>
    ⟨WithLp.toLp 2 ((cxr W)ᴴ *ᵥ (v : Fock L → ℂ)), by
      ext i; show (cxr W *ᵥ ((cxr W)ᴴ *ᵥ (v : Fock L → ℂ))) i = v i; rw [mulVec_mulVec, k.u2, one_mulVec]⟩
  haveI : Nonempty l.ι := by
    by_contra hne; rw [not_nonempty_iff] at hne
    obtain ⟨w, hw⟩ := back (EuclideanSpace.single (fun _ _ => false) 1)
    have w0 : w = 0 := by ext i; exact (hne.false i).elim
    have := k.norm_W w; rw [hw, w0, norm_zero] at this; simp at this
  refine le_antisymm ?_ (k.minE_ge μ)
  rw [minE_gs (k.Ks μ), ← sub_le_iff_le_add]
  refine gs_ge_of (Hmu_herm D L ε μ) fun v hv => ?_
  obtain ⟨w, hw⟩ := back v
  have nw : ‖w‖ = 1 := by rw [← k.norm_W w, hw, hv]
  have := gs_le (cx (l.K μ 0 0)) w nw
  rw [← k.ev_W (k.K0 μ) w, hw, ev_add, ev_smul, ev_one, hv, Complex.add_re, Complex.re_ofReal_mul] at this
  simp only [one_pow, Complex.ofReal_one, Complex.one_re, mul_one] at this; linarith

lemma qtot_bd {L : ℕ} [NeZero L] (s : Fock L) : |qtot L s| ≤ 3 * Nn L := by
  have card : (Fintype.card (HI.Site L) : ℝ) = Nn L := by unfold Nn; rw [Fintype.card_prod, ZMod.card]; push_cast; ring
  have b : ∀ f : Loc → ℕ, (∀ x, f x ≤ 4) → (HI.cnt f s : ℝ) ≤ 4 * Nn L := fun f hf => by
    have : HI.cnt f s ≤ Fintype.card (HI.Site L) * 4 := by
      unfold HI.cnt; exact (Finset.sum_le_card_nsmul _ _ 4 fun x _ => hf _).trans (by rw [Finset.card_univ, smul_eq_mul])
    have h : (HI.cnt f s : ℝ) ≤ Fintype.card (HI.Site L) * 4 := by exact_mod_cast this
    rw [card] at h; linarith
  have u := b nup fun x => (Finset.card_filter_le _ _).trans (by simp)
  have d := b ndn fun x => (Finset.card_filter_le _ _).trans (by simp)
  have u0 : (0:ℝ) ≤ HI.cnt nup s := Nat.cast_nonneg _
  have d0 : (0:ℝ) ≤ HI.cnt ndn s := Nat.cast_nonneg _
  have hN := Nn_pos (L := L)
  unfold qtot; rw [abs_le]; constructor <;> linarith
/-- a supporting line of `-min H_μ` with bounded slope: the charge of a ground vector -/
lemma supp_line (D : Local) (L : ℕ) [NeZero L] (ε μ : ℝ) : ∃ m : ℝ, |m| ≤ 3 ∧ ∀ μ', -gs (Hmu D L ε μ) / Nn L + m * (μ' - μ) ≤ -gs (Hmu D L ε μ') / Nn L := by
  have hN := Nn_pos (L := L)
  obtain ⟨ψ, h1, h2⟩ := gs_att (Hmu_herm D L ε μ)
  have hq : (ev ψ (Qop L)).re = ∑ s, qtot L s * ‖ψ s‖^2 := by
    have : ev ψ (Qop L) = ((∑ s, qtot L s * ‖ψ s‖^2 : ℝ) : ℂ) := by
      unfold ev Qop; rw [PiLp.inner_apply]; push_cast; refine Finset.sum_congr rfl fun s _ => ?_
      rw [act_apply, Finset.sum_eq_single s (fun b _ hb => by rw [diagonal_apply_ne _ (Ne.symm hb), zero_mul]) (by simp), diagonal_apply_eq, RCLike.inner_apply]
      have h := Complex.mul_conj (ψ s); rw [Complex.normSq_eq_norm_sq] at h; push_cast at h ⊢; rw [← h]; ring
    rw [this, Complex.ofReal_re]
  have n1 : ∑ s, ‖ψ s‖^2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, h1, one_pow]
  refine ⟨(ev ψ (Qop L)).re / Nn L, ?_, fun μ' => ?_⟩
  · rw [abs_div, abs_of_pos hN, div_le_iff₀ hN, hq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ s, 3 * Nn L * ‖ψ s‖^2 := Finset.sum_le_sum fun s _ => by
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖ψ s‖)]; exact mul_le_mul_of_nonneg_right (qtot_bd s) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, n1, mul_one]
  · have a := gs_le (Hmu D L ε μ') ψ h1
    have e : Hmu D L ε μ' = Hmu D L ε μ + ((-(μ' - μ) : ℝ) : ℂ) • Qop L := by unfold Hmu; push_cast; rw [neg_sub, sub_smul]; abel
    rw [e, ev_add, ev_smul, Complex.add_re, Complex.re_ofReal_mul, h2, ← e] at a
    have : -gs (Hmu D L ε μ) / Nn L + (ev ψ (Qop L)).re / Nn L * (μ' - μ) = (-gs (Hmu D L ε μ) + (ev ψ (Qop L)).re * (μ' - μ)) / Nn L := by field_simp
    rw [this]; exact div_le_div_of_nonneg_right (by linarith) hN.le
/-- **subgradients of `p_∞`** from Lemma G.1 (existence of the limit) and `TieS` -/
theorem SubE_of_G1 {D : Local} {M : FHG.Model} {Ca : ℝ} (tie : TieS D M Ca) (g1 : FHG.G_1 M) : SubE M := by
  obtain ⟨e, he, C, hC, h⟩ := g1
  refine ⟨e, he, fun ε μ h0 hl hμ => ?_⟩
  have lim : ∀ μ, |μ| ≤ 1 → Tendsto (fun k : ℕ => (M.lay ε (FHG.tor (2 * k))).pr0 μ 0 0) atTop (𝓝 (FHG.pinf M ε μ)) := fun μ hμ =>
    ((h ε h0 hl).2 μ hμ 4 (by decide) le_rfl 1 le_rfl).1
  -- supporting lines at finite side
  have fin : ∀ k : ℕ, ∃ m : ℝ, |m| ≤ 3 ∧ (2 ≤ k → ∀ μ', (M.lay ε (FHG.tor (2 * k))).pr0 μ 0 0 + m * (μ' - μ) ≤ (M.lay ε (FHG.tor (2 * k))).pr0 μ' 0 0) := fun k => by
    by_cases hk : 2 ≤ k
    · haveI : NeZero (2 * k) := ⟨by omega⟩
      obtain ⟨c, W, -, l⟩ := tie.op ε (2 * k) ‹_› h0 (even_two_mul k) (by omega)
      obtain ⟨m, m1, m2⟩ := supp_line D (2 * k) ε μ
      refine ⟨m, m1, fun _ μ' => ?_⟩
      have hN := Nn_pos (L := 2 * k)
      have p : ∀ x, (M.lay ε (FHG.tor (2 * k))).pr0 x 0 0 = -gs (Hmu D (2 * k) ε x) / Nn (2 * k) - c := fun x => by
        unfold FHG.Layer.pr0; rw [l.minE_eq x, LinkAt.torN]; field_simp; ring
      rw [p, p]; linarith [m2 μ']
    · exact ⟨0, by simp, fun h => absurd h hk⟩
  choose m m1 m2 using fin
  obtain ⟨a, -, φ, hφ, ha⟩ := (isCompact_Icc (a := (-3:ℝ)) (b := 3)).tendsto_subseq fun k => abs_le.mp (m1 k)
  refine ⟨_, FHG.Sub.of M ⟨a, fun μ' hμ' => ?_⟩⟩
  refine le_of_tendsto_of_tendsto (((lim μ hμ.le).comp hφ.tendsto_atTop).add (ha.mul_const (μ' - μ))) ((lim μ' hμ').comp hφ.tendsto_atTop) ?_
  filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop 2] with k hk
  exact m2 (φ k) hk μ'

/-- **`partH`** from `TieS`, Lemma G.1 (limit only), Theorems H.1, H.14, H.16 and Proposition H.15 -/
theorem partH_of' [FHGR.U.Item3] {rk : FHG.RankRule} {D : Local} {M : FHG.Model} {Ca : ℝ} (hD : D.Good) (hM : M.Ok) (tie : TieS D M Ca) (g1 : FHG.G_1 M)
    (h1 : FH.T.U.H1hypU rk D M) (h14 : H14w rk D M) (h15 : H15w rk D M) (h16 : H16w rk D M) : ∃ h : FHG.HC, FH.T.U.PartHat rk M h :=
  partH_of hD hM tie (SubE_of_G1 tie g1) h1 h14 h15 h16
end FH.HX
#print axioms FH.HX.near_of_TieS
#print axioms FH.HX.SubE_of_G1
#print axioms FH.HX.partH_of'
