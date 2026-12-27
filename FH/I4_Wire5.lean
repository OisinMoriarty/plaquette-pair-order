/-
I4_Wire5. The inputs of `item5_of` / `item4_of` for the actual family `ro3`, `ve3`, slots (0,e), from
`EarlierT` alone (`Inp`, `inp`), and term 6 of H.13 at the call sites: `NeedAt S5`.
-/
import FH.I4_Item5
import FH.K8_Supply

open MeasureTheory Filter FH.C
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.I4
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.V84S FH.V84K
open FH.Q84.Need (cutO cutV)
open FH.W17 (ro3 ve3 Ev3)

/-- the inputs at one point -/
structure Inp {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ) (h₂ : 2 ≤ d) : Prop where
  probes : Interface.Probes b ε hor d J (noRead J) (ro3 b ε hor d h₂) (ve3 b ε hor d h₂) 8
  den : DenLoc b ε P hor d J c R₀ N
  ev : FH.K9.EvLoc b ε P hor d J c R₀ N
  near : NearAll J (ro3 b ε hor d h₂) (ve3 b ε hor d h₂) (fun e => ((0,e) : Ev3 d))
  zero : ∀ {T : Type} [Fintype T], (Fintype.card T : ℝ) ≤ 8 → ∀ (m : ℕ) (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J),
    ZeroT b ε P hor d J c R₀ N (Readout.sample u hu) (cutO d (ro3 b ε hor d h₂) (bin J (m^2))) (cutV b ε hor d (ve3 b ε hor d h₂) (bin J (m^2)))
  meas : ∀ {T : Type} [Fintype T], (Fintype.card T : ℝ) ≤ 8 → ∀ (m : ℕ) (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (α v),
    AEStronglyMeasurable (fun γ => cj b ε P hor c R₀ N (ro3 b ε hor d h₂) (ve3 b ε hor d h₂) m u hu γ α v) (Interface.law b ε P hor d J c R₀ N)
  int : ∀ (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) m s s' e e' k l n,
    Integrable (I4 b ε P hor (J := J) c R₀ (ro3 b ε hor d h₂) (ve3 b ε hor d h₂) N f o (fun e => ((0,e) : Ev3 d)) m s s' e e' k l n) (Interface.law b ε P hor d J c R₀ N)

theorem inp {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → 0 ≤ P.τ → Even d → 4 ≤ d →
      ∀ N, 0 < N → RQ.EarlierT b ε P hor d J c R₀ A N → ∀ h₂ : 2 ≤ d, Inp b ε P hor d J c R₀ N h₂ := by
  obtain ⟨R₁,h1,H1⟩ := RQ.keepT hD c hc A 8 hA
  obtain ⟨R₂,h2,H2⟩ := V84K.denLoc hD c hc A hA
  obtain ⟨R₃,h3,H3⟩ := FH.K9.evLoc hD c hc A hA
  obtain ⟨R₄,h4,H4⟩ := V84K.zeroT hD c hc A 8 hA
  refine ⟨max (max R₁ R₄) (max R₂ R₃),h1.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he h₂
  simp only [max_le_iff] at hR
  obtain ⟨h,HK⟩ := H1 R₀ hR.1.1
  have p0 := FH.W17.probes3_none (J := J) (b := b) (ε := ε) (hor := hor) hD h₂
  have sl := FH.W17.slopes3 (b := b) (ε := ε) (hor := hor) (d := d) h₂
  refine ⟨p0, H2 R₀ hR.2.1 ε b P hor d J e0 hσ hd h4 N hN he, H3 R₀ hR.2.2 ε b P hor d J e0 hσ hd h4 N hN he,
    nearAll sl.ao sl.av (FH.W14.coupA_local b ε hor d h₂),
    fun hT m u hu => H4 R₀ hR.1.2 ε b P hor d J e0 hσ hd h4 _ _ _ _ _ (cut8 p0 hT m u hu) N hN he,
    fun hT m u hu α v => ?_, fun f o m s s' e e' k l n => ?_⟩
  · refine ((RQ.measuredO (HK ε b P hor d J e0 hσ hd h4 _ _ _ _ _ (cut8 p0 hT m u hu) N hN he) α v).aestronglyMeasurable).congr ?_
    filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
    exact congrFun (RQ.cutJ_in hγ) v
  · have hp := cut8 p0 (by simp; norm_num) m _ (u4_mem J m s s' k l)
    have o' := HK ε b P hor d J e0 hσ hd h4 _ _ _ _ _ hp N hN he
    exact FH.V84KF.item_intT hD h₂ (FH.V84KF.tameT_of o') hτ (FH.W13.Phys.effI_exp (RQ.eff_intT ⟨_,hp⟩ hτ o')) (RQ.law_okT hτ o').1
      hp.ordm hp.ord (by norm_num) _ _ _ n

/-- **term 6 of H.13 at the call sites: PROVED** -/
theorem s5 [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {hor : Bool} (hD : D.Good) :
    FH.V84KW.NeedAt rk b cst hor (FH.V84KW.S5 (D := D)) := by
  refine FH.V84KW.needAt_of (k := fun _ _ => 1) hD fun K hK c hc A hA => ?_
  obtain ⟨R₁,-,H⟩ := inp hD c hc A hA
  refine ⟨R₁, fun R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he h₂ F hF hl g o hg cs hk => ?_⟩
  have i := H R₀ hR ε b P hor d J e0 hσ hτ hd h4 N hN he h₂
  haveI : Countable (Lab' b ε P hor d J c R₀ N) := lab_countable
  exact item5_of _ h₂ F hF hl i.probes i.den i.ev i.near (fun m t ht => i.zero (by simp) m _ _) (fun m t ht => i.meas (by simp) m _ _)
    g o (fun m s s' e e' k l => i.int g o m s s' e e' k l 5) cs hk.2.2.1
end FH.I4
#print axioms FH.I4.inp
#print axioms FH.I4.s5
