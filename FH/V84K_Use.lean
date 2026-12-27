/-
V84K_Use. `field_region` for the concrete a/z/l family of W17_ and the
couplings `coupA`. INPUT HYPOTHESES: `Core`, `Clause3`, `Clause4`, each for the
concrete data. THE FIELD h13 IS NOT CLOSED HERE.
-/
import FH.V84K_Region
import FH.W17_Use

open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.HX.Pm
set_option linter.unusedVariables false
noncomputable section
namespace FH.V84KF
open Classical FH.PA FH.PB FH.R6 FH.AR FH.C FH.W13 FH.W13.Slot FH.C86Z FH.W13.Interface FH.V84Z FH.Q84.Need FH.V84S FH.V84J
open FH.C86Q (Lab' lab_countable)
open FH.V84K (Clause3 Clause4 LDom)
open FH.W14 FH.W17

theorem field_use {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε μ : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → 0 ≤ P.τ → Even d → 4 ≤ d →
      ∀ N, 0 < N → RQ.EarlierT b ε P hor d J c R₀ A N →
      ∀ (h₂ : 2 ≤ d) (F : (scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a), LDom b ε P hor d J c R₀ N 8 F →
      ∀ η : ℝ, Core b ε μ P hor d J (T := Bool) c R₀ (ro3 b ε hor d h₂) (ve3 b ε hor d h₂) (fun _ => op3 b ε P hor d h₂) N η →
      ∀ (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (K : ℝ), 1 ≤ K → (∀ e x, |f e x| ≤ K) → (∀ e, |o e| ≤ K) →
      ∀ (cs : J86D.Join.Costs), 1 ≤ cs.density → 2 * dErr d K η ≤ cs.sample →
      2 * Nn d * (K^2 * η) < Nn d * (D.τ*J) → (2 * Nn d)^2 * (K^2 * η) < Nn d * (D.τ*J) →
      Clause3 (coupA b ε hor d h₂) h₂ (FH.C86Q.book F hF) (J86.E.nearby J) f o cs (fun e => (2,e)) (ro3 b ε hor d h₂) (ve3 b ε hor d h₂) →
      Clause4 (coupA b ε hor d h₂) h₂ (FH.C86Q.book F hF) (J86.E.nearby J) f o cs (fun e => (0,e)) (ro3 b ε hor d h₂) (ve3 b ε hor d h₂) →
      ∀ r₀ : ℝ,
      haveI : Countable (Lab' b ε P hor d J c R₀ N) := lab_countable
      haveI : NeZero (FH.C86Q.path b ε P hor d J c R₀ N (coupA b ε hor d h₂) h₂).J := ‹NeZero J›
      FH.Q84.Field D ⟨r₀, ε, d, D.τ*J, μ⟩ (FH.C86Q.path b ε P hor d J c R₀ N (coupA b ε hor d h₂) h₂) (FH.C86Q.book F hF)
        (J86.E.nearby J : J86.E.Shifts J) (V84K.events P J c R₀ N (coupA b ε hor d h₂) h₂) f o cs
        (pf (D.τ*J) (two (Hmu D d ε μ)) / Zeff b ε P hor d J c R₀ N) := by
  obtain ⟨R₁,h1,H⟩ := field_region hD c hc A hA
  refine ⟨R₁,h1,?_⟩
  intro R₀ hR ε μ b P hor d J _ _ e0 hσ hτ0 hd h4 N hN he h₂ F hF hL η hk f o K hK hf ho cs hcs e1 e3 e4 c3 c4 r₀
  exact H R₀ hR ε μ b P hor d J e0 hσ hτ0 hd h4 N hN he (coupA b ε hor d h₂) h₂ F hF hL _ _ (FH.C86Q.noRead J) _ _ _ η
    (probes3_none hD h₂) hk (sg3 d) (conj_ro h₂) (conj_ve h₂) (fun e => (2,e)) (fun e => (0,e))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) f o K hK hf ho cs hcs e1 e3 e4 c3 c4 r₀
end FH.V84KF
#print axioms FH.V84KF.field_use
