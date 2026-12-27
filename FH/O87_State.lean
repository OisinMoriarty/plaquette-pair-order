/-
FH.O87_State. Equivalence of the full G.10 rules and the remaining state construction.
-/
import FH.O87_Cost
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FH.O87
open Classical FHG FHGR FHGR.U
local notation "er" => ENNReal.ofReal
open FHG.Fin FHGR.U.Y
variable [Item3]

/-- Only the ordered state recursion, with the same physical slab for every
graph and flag family. The uniform constant is at least the slab price. -/
def StateRules (rk : FHG.RankRule) (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ b1 : ℕ, 2 * b₀ ∣ b1 → 0 < b1 → ∀ q : Par, ∀ c > 0, ∃ C : ℝ, 44 ≤ C ∧ ∃ c0 : ℝ, 0 < c0 ∧ ∃ L0 : ℕ,
  ∀ ε, Par.Ok F t { q with ε := ε } → ∀ μ m (L J : ℕ), L0 ≤ L → Even L → 2 * L ∣ J → 0 < J → InI M F q L μ → Sub M ε μ m →
  FHGR.U.Inp rk M F { q with ε := ε } s₀ μ m (L / 2) → FHGR.U.F19At rk M F { q with ε := ε } μ m c (FHGR.ellOf b1 L) →
  FHGR.U.PotOkM q.ε₀ (Pref M F { q with ε := ε } μ L) →
  let P := prm M F { q with ε := ε } μ m
  let Φ := Pref M F { q with ε := ε } μ L
  let Fu := P84A.Fu P Φ L
  ∀ (G : FHG.Graph) (Fl : List FHG.Flag), FHGR.U.GraphOkT L J G → FlagsOkT q.r₀ (topR F q L) L J Fl →
    Nonempty (States Fu (FHG.Zper P 0 Fld.zero Φ L J).toReal P.p (L : ℝ) ((L : ℝ) ^ (3 - 2 * F.γ)) ((L : ℝ) ^ (2 + F.σ)) C c0 L J
      (er (Real.exp (-(q.Λ * G.E - 1 * (Fl.map fun F => F.r ^ (3 / 2 : ℝ)).sum))) *
        FHG.ZT P 0 Fld.zero Φ L J G (fun h => (Fl.map fun F => F.probR P ⊤ (h.rec' rk)).prod)))

variable {rk : FHG.RankRule} {D : HI.Local} {base : PA.SBas D} {cst : PA.CstF}
local notation "M₀" => FH.P.modelP D (FH.R6.prefB D base cst)

/-- Recover the full G.10 obligation for the application. -/
theorem recover (h : StateRules rk M₀) : FHGR.U.X.Rules10 rk M₀ := by
  intro F hF hτ s
  obtain ⟨t,h⟩ := h F hF hτ s
  refine ⟨t, fun b hb bp q c hc => ?_⟩
  obtain ⟨C,hC,c₀,h₀,L₀,k⟩ := h b hb bp q c hc
  refine ⟨C,by linarith,c₀,h₀,max 2 L₀,?_⟩
  intro ε hε μ m L J hL hE hd hJ hI hS hi hf hΦ
  obtain ⟨h2,hL⟩ := max_le_iff.mp hL
  exact ⟨_,P84A.slab_model h2 hΦ hC m,k ε hε μ m L J hL hE hd hJ hI hS hi hf hΦ⟩

/-- The same obligation in the reverse direction, including arbitrary
witness slabs and an explicit enlargement of the fee per failure. -/
theorem restrict (h : FHGR.U.X.Rules10 rk M₀) : StateRules rk M₀ := by
  intro F hF hτ s
  obtain ⟨t,h⟩ := h F hF hτ s
  refine ⟨t, fun b hb bp q c hc => ?_⟩
  obtain ⟨C,hC,c₀,h₀,L₀,k⟩ := h b hb bp q c hc
  refine ⟨C + 4*(3*C+44),by linarith,c₀,h₀,max 2 L₀,?_⟩
  intro ε hε μ m L J hL hE hd hJ hI hS hi hf hΦ
  obtain ⟨h2,hL⟩ := max_le_iff.mp hL
  obtain ⟨a,ha,hs⟩ := k ε hε μ m L J hL hE hd hJ hI hS hi hf hΦ
  have hB := P84A.bounds_model h2 hΦ (B:=22) le_rfl (prm M₀ F {q with ε := ε} μ m)
  have hh : 1 ≤ L := by omega
  have hσ : 0 < F.σ := hF.ok.x.g11.1
  have h_fee : (L:ℝ)^2 ≤ (L:ℝ)^((2:ℝ)+F.σ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh) (by linarith)
  intro P Φ Fu G Fl hG hFl
  obtain ⟨A⟩ := hs G Fl hG hFl
  exact lift_states h_fee (K:=3*C+44) (by positivity)
    (compare_free hC hh ha hB.transfer) A

theorem rules_iff : FHGR.U.X.Rules10 rk M₀ ↔ StateRules rk M₀ := ⟨restrict, recover⟩

#print axioms rules_iff
end FH.O87
