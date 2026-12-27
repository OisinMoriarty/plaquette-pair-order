/-
V84K_Lift. From a statement in the region `EarlierT`, with one threshold
R₁(c,A), to its form `NeedAt` at the call sites of h13. PATTERN for the owners
of the items: constants k, threshold, L1.

  Regional S k   the regional form, with the lower bound k(c) for the costs
  needAt_of      `Regional S k` gives `NeedAt S`
  s10            `NeedAt S10`, PROVED, from `K8.item10`
-/
import FH.V84K_WireItems
import FH.K8_Item10

open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.V84KW
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86Q
open FH.C86Q.Wire (Call le2)
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr Jd)

/-- S in the region `EarlierT`; the offset is arbitrary, and g is bounded by a
constant K given before the threshold and before k -/
def Regional {D : Local} (S : Stat D) (k : ℝ → Cst → ℝ) : Prop :=
  ∀ K : ℝ, 0 ≤ K → ∀ c : Cst, c.Ok → ∀ A : ℝ, 0 ≤ A → ∃ R₁ : ℝ, ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
    (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → 0 ≤ P.τ → Even d → 4 ≤ d →
    ∀ N, 0 < N → RQ.EarlierT b ε P hor d J c R₀ A N → ∀ (h₂ : 2 ≤ d)
      (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a), V84K.LDom b ε P hor d J c R₀ N 8 F →
    ∀ (g : HI.Link d → HI.Site d → ℝ) (o : HI.Link d → ℝ), (∀ i x, |g i x| ≤ K) → ∀ cs : J86D.Join.Costs, Big (k K c) cs →
      S b ε P hor d J c R₀ N h₂ (book F hF) g o cs

variable [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {hor : Bool}

theorem needAt_of (hD : D.Good) {S : Stat D} {k : ℝ → Cst → ℝ} (H : Regional S k) : NeedAt rk b cst hor S := by
  intro c₀ Cβ h0 h01 A hA M M2 F hF hτ Cs e hC he
  obtain ⟨Kg,Kg0,hKg⟩ := FH.J86S.pointwise FH.Q84.H_11_prof
  let R : Cst → ℝ := fun c => if hc : c.Ok then (H Kg Kg0 c hc A hA).choose else 1
  refine ⟨fun a l r e => k Kg (cst F a l r e), ⟨0, fun a l r e => R (cst F a l r e), 1, zero_lt_one⟩, fun q => ⟨0, ?_⟩⟩
  intro ε ok L _ _ μ m n _ h rest f hf hl a u hu g hg d hd cs hk
  have hc : (cq cst F q).Ok := h.cstOk
  have hR : R (cq cst F q) ≤ q.R₀ := ok.R.2
  simp only [R] at hR
  rw [dif_pos hc] at hR
  have hPτ : (Pm' D F { q with ε := ε } μ m).τ = D.τ := by first | rfl | exact hτ
  exact (H Kg Kg0 _ hc A hA).choose_spec q.R₀ hR ε b _ hor L (2*L*n) ok.e.1 (sigma_fix hF.ok { q with ε := ε } μ m)
    (by rw [hPτ]; exact hD.τpos.le) h.even h.four _ h.stage h.early (le2 h.four) f hf hl g d
    (hKg L h.even a u hu g hg) cs hk

/-- **term 11 of H.13 at the call sites: PROVED** -/
theorem s10 (hD : D.Good) : NeedAt rk b cst hor (S10 (D := D)) := by
  refine needAt_of (k := fun _ _ => 1) hD fun K hK c hc A hA => ?_
  obtain ⟨R₁,-,H⟩ := FH.K8.item10 hD c hc A hA
  exact ⟨R₁, fun R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he h₂ F hF hl g o hg cs hk =>
    H R₀ hR ε b P hor d J e0 hσ hτ hd h4 N hN he h₂ F hF hl g o cs hk.2.2.2.2⟩
end FH.V84KW
#print axioms FH.V84KW.needAt_of
#print axioms FH.V84KW.s10
