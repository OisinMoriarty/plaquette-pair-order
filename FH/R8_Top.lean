/-
FH.R8_Top. Keep the earlier local estimates at the step where J.1
obtains G.10 from the assertions up to half the circumference. C25
alone is not used to infer the earlier estimates.
-/
import FH.W_G8
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T.U
open FH FHG FHGR.U.W
variable [FHGR.U.Item3]

/-- Local information retained for Part H. The constant is chosen once
    from LC0S, before the fixing of F, the slope, or the circumference. -/
def LocalTop (rk : FHG.RankRule) (M : Model) (F : Fix3) (q : Par) (μ m : ℝ) (L : ℕ) : Prop :=
  ∀ (h : LC0S rk M) (k : ℕ), k < Jd F q L →
    FHGR.U.LC rk M F q μ m k 0 (q.Λ + 1) 1 h.choose

/-- G.10 and the earlier estimates, at the same slope and subgradient. -/
def TopWithLC (rk : FHG.RankRule) (M : Model) (F : Fix3) (q : Par) (μ m : ℝ) (L : ℕ) : Prop :=
  FHGR.U.Top10 rk M F q μ m L ∧ LocalTop rk M F q μ m L

/-- The single threshold works at all sufficiently large circumferences
    and at every slope, including when a subgradient is nonunique. -/
theorem localTop_of_half (rk : FHG.RankRule) (M : Model) (F : Fix3)
    (hF : FHGR.U.Adm3 F) (hτ : F.X.P₀.τ = M.τ) (s₀ : ℝ) :
    ∃ t : Thr, ∃ L0 : ℕ, ∀ q : Par, q.Ok F t → ∀ μ m (L : ℕ), L0 ≤ L →
      InI M F q L μ → Sub M q.ε μ m → FHGR.U.Inp rk M F q s₀ μ m (L / 2) →
        LocalTop rk M F q μ m L := by
  by_cases h : LC0S rk M
  · obtain ⟨t, ht⟩ := h.choose_spec.2 F hF hτ s₀
    obtain ⟨d, hd⟩ := FHGR.log_small F.M
    obtain ⟨N, hN⟩ := exists_nat_ge (max d 1)
    refine ⟨t, N, fun q hq μ m L hL hi hs hin _ k hk => ?_⟩
    have h₀ : max d 1 ≤ (L : ℝ) := hN.trans (Nat.cast_le.mpr hL)
    exact ht q hq μ m L k ((le_max_right _ _).trans h₀) hi hs hk
      (hin.mono (by linarith [FHGR.Rj_lt hk, hd L ((le_max_left _ _).trans h₀)]))
  · exact ⟨⟨1, fun _ _ _ _ => 1, 1, one_pos⟩, 0, fun _ _ _ _ _ _ _ _ _ hh => (h hh).elim⟩

#print axioms localTop_of_half
end FH.T.U
