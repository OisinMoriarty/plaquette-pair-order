/-
FH.HR_H1 (second encoding of Parts H, I): Theorem H.1 (line 2167) WITH its hypotheses "Theorem G.10 at circumference `L`" and "prefix of
Theorem C.11 with `J = J(L)`", in the vocabulary of FH.G_Defs, FH.G_Stmt2; and the passage to `H_1` of FH.H_Stmt on a window of slopes.
-/
import FH.HR_I5
import FH.G_Stmt2
noncomputable section
namespace FH.HR
open FH.HI

/-- The data `M` of Part G belong to the plaquette `D`: rates, gap, and the exact traces up to a scalar in the generator.
NOT ENCODED: that `M.pref` is the prefix built by Part C from the letters of `D` (the same gap as in FH.G_Defs). -/
structure Tie (D : Local) (M : FHG.Model) : Prop where
  tau : M.τ = D.τ
  gap : M.g0 = D.g
  tr : ∀ ε μ (L : ℕ) (_ : NeZero L), 0 < ε → Even L → 4 ≤ L → ∃ a : ℝ, ∀ J : ℕ, 0 < J →
    pf (D.τ * J) (Hmu D L ε μ) = Real.exp (a * J) * FHG.trE (M.τ * J) ((M.lay ε (FHG.tor L)).K μ 0 0)

/-- Theorem H.1.  `CT1` depends on `D, M` only (microscopic); then `F` (exponents), the thresholds `t`, the constants `q` up to `R₀`
and the ratios of `β` to `N³`; then `L1`, which does not see `ε, μ, β`. -/
def H1hyp (rk : FHG.RankRule) (D : Local) (M : FHG.Model) : Prop :=
  ∃ CT1 : ℝ, 0 < CT1 ∧ ∀ F : FHG.Fix3, F.Ok → F.X.P₀.τ = M.τ → ∃ t : FHG.Thr, ∀ (q : FHG.Par) (c Cβ : ℝ), 0 < c → ∃ L1 : ℕ,
    ∀ ε, FHG.Par.Ok F t { q with ε := ε } → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L →
    ∀ μ m, |μ| ≤ 1 → FHG.InI M F q L μ → FHG.Sub M ε μ m → FHG.Top10 rk M F { q with ε := ε } μ m L →
      FHG.PotOkM q.ε₀ (FHG.Pref M F { q with ε := ε } μ L) →
    ∀ β, Allowed D.τ L β → (BLow L β ∨ BHigh c Cβ L β) → ∀ j : Bool, ∀ h, (h = hN L ∨ h = -hN L) → H1at D CT1 ε μ β h L j

/-- what G.10 and C.11 supply for the slopes of the inner window `|μ| ≤ c_μ ε₀` -/
def Supply (rk : FHG.RankRule) (M : FHG.Model) (F : FHG.Fix3) (t : FHG.Thr) (q : FHG.Par) (L2 : ℕ) : Prop :=
  ∀ ε, FHG.Par.Ok F t { q with ε := ε } → ∀ L : ℕ, Even L → L2 ≤ L → ∀ μ, |μ| ≤ M.cμ * q.ε₀ →
    ∃ m, FHG.Sub M ε μ m ∧ FHG.Top10 rk M F { q with ε := ε } μ m L ∧ FHG.PotOkM q.ε₀ (FHG.Pref M F { q with ε := ε } μ L)

/-- `H_1` of FH.H_Stmt on the window: `μ'_* = min(1, c_μ ε₀) > 0`, `ε1 > 0`; `CT1` does not see `q`. -/
theorem H_1_of_hyp {rk : FHG.RankRule} {D : Local} {M : FHG.Model} (hM : M.Ok) (h : H1hyp rk D M) :
    ∃ CT1 : ℝ, 0 < CT1 ∧ ∀ F : FHG.Fix3, F.Ok → F.X.P₀.τ = M.τ → ∃ t : FHG.Thr, ∀ (q : FHG.Par) (e0 : ℝ),
      FHG.Par.Ok F t { q with ε := e0 } → ∀ (c Cβ : ℝ) (L2 : ℕ), 0 < c → Supply rk M F t q L2 →
        ∃ (μs ε1 : ℝ) (L1 : ℕ), 0 < μs ∧ 0 < ε1 ∧ H_1 D CT1 μs ε1 c Cβ L1 := by
  obtain ⟨CT1, h0, h⟩ := h
  refine ⟨CT1, h0, fun F hF hτ => ?_⟩
  obtain ⟨t, h⟩ := h F hF hτ
  refine ⟨t, fun q e0 hq c Cβ L2 hc hs => ?_⟩
  obtain ⟨L1, h⟩ := h q c Cβ hc
  have cm := hM.pos.2.2.2.2
  have q0 : 0 < q.ε₀ := hq.e0.1
  refine ⟨min 1 (M.cμ * q.ε₀), e0, max L1 L2, lt_min one_pos (mul_pos cm q0), hq.e.1, ?_⟩
  intro ε e1 e2 L nz hev hL β hβ hr μ hμ j x hx
  have ok : FHG.Par.Ok F t { q with ε := ε } := by
    refine ⟨hq.Df, hq.Λ, hq.r, hq.e0, hq.R, e1, ?_, ?_, ?_⟩
    · exact e2.le.trans hq.e.2.1
    · exact e2.le.trans hq.e.2.2.1
    · exact e2.le.trans hq.e.2.2.2
  obtain ⟨m, s1, s2, s3⟩ := hs ε ok L hev ((le_max_right _ _).trans hL) μ (hμ.trans (min_le_right _ _))
  refine h ε ok L nz hev ((le_max_left _ _).trans hL) μ m (hμ.trans (min_le_left _ _)) ?_ s1 s2 s3 β hβ hr j x hx
  refine (hμ.trans (min_le_right _ _)).trans ?_
  have : 0 ≤ M.cμ * q.ε₀ * (L:ℝ) ^ (-F.δμ) := mul_nonneg (mul_pos cm q0).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  linarith
#print axioms H_1_of_hyp
end FH.HR
