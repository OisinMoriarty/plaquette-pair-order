/-
V84K_C3. The lift of `Clause3` to the call sites, `NeedAt C3`.
* `In3`     everything known at one point of the region for coupA and the family ro3, ve3 (times cut into bins);
* `in3`     PROVED: one threshold R₁(D, c, A) gives `In3` from `EarlierT`;
* `Reg3`    HYPOTHESIS, owned by a5586eaaa9f8de483 (FH/K9_Clause.lean): regional `Clause3` from `In3` and (H12), costs ≥ 1;
* `c3_lift`, `c3U_of` CONDITIONAL on `Reg3`: `NeedAt C3`, and the form for all constants.
-/
import FH.V84K_Item0
import FH.K8_C3

open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.V84KC
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86Q FH.C86Q.TT FH.V84S FH.V84KW
open FH.V84K (LDom DenLoc ZeroT Slopes2)
open FH.C86Q.Wire (H9T)
open FH.Q84.Need (cutO cutV)
open FH.W17 (ro3 ve3 Ev3)

/-- the inputs of `Clause3` at one point, apart from (H12) and `LDom` -/
structure In3 {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
    (c : Cst) (R₀ : ℝ) (N : ℕ) (h₂ : 2 ≤ d) : Prop where
  mom : AllMom b ε P hor d J c R₀ N
  loc : LocT b ε hor d (FH.W14.coupA b ε hor d h₂) h₂ P J c R₀ N
  prob : IsProbabilityMeasure (Interface.law b ε P hor d J c R₀ N)
  zeff : 0 < Interface.Zeff b ε P hor d J c R₀ N
  probes : Interface.Probes b ε hor d J (FH.C86Q.noRead J) (ro3 b ε hor d h₂) (ve3 b ε hor d h₂) 8
  cut : ∀ (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), Interface.Probes b ε hor d J (Readout.sample u hu)
    (cutO d (ro3 b ε hor d h₂) (bin J (m^2))) (cutV b ε hor d (ve3 b ε hor d h₂) (bin J (m^2))) 8
  slopes : Slopes2 (FH.W14.coupA b ε hor d h₂) (ro3 b ε hor d h₂) (ve3 b ε hor d h₂) (fun e => ((2,e) : Ev3 d)) (fun e => (0,e))
  den : DenLoc b ε P hor d J c R₀ N
  ev : FH.K9.EvLoc b ε P hor d J c R₀ N
  zero : ∀ (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), ZeroT b ε P hor d J c R₀ N (Readout.sample u hu)
    (cutO d (ro3 b ε hor d h₂) (bin J (m^2))) (cutV b ε hor d (ve3 b ε hor d h₂) (bin J (m^2)))
  tame : ∀ (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), FH.V84KF.TameT b ε P hor d J c R₀ N (Readout.sample u hu)
    (cutO d (ro3 b ε hor d h₂) (bin J (m^2))) (cutV b ε hor d (ve3 b ε hor d h₂) (bin J (m^2)))
  eff : ∀ (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), FH.V84Z.EffInt b ε P hor d J c R₀ (Readout.sample u hu)
    (cutO d (ro3 b ε hor d h₂) (bin J (m^2))) (cutV b ε hor d (ve3 b ε hor d h₂) (bin J (m^2))) N
  meas : ∀ (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) α v, AEStronglyMeasurable (fun γ => (Interface.potN b ε P hor d J c R₀
    (Readout.sample u hu) (cutO d (ro3 b ε hor d h₂) (bin J (m^2))) (cutV b ε hor d (ve3 b ε hor d h₂) (bin J (m^2))) N).val α γ ∅ v)
      (Interface.law b ε P hor d J c R₀ N)
  num : Integrable (fun γ : HB d J => (1 + FH.W13.Phys.nE γ.1 : ℝ)) (Interface.law b ε P hor d J c R₀ N)

set_option maxHeartbeats 1000000 in
/-- **one threshold for all inputs** -/
theorem in3 {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → 0 ≤ P.τ → Even d → 4 ≤ d →
      ∀ N, 0 < N → RQ.EarlierT b ε P hor d J c R₀ A N → ∀ (h₂ : 2 ≤ d), In3 b ε P hor d J c R₀ N h₂ := by
  obtain ⟨R₁,h1,H1⟩ := RQ.keepT hD c hc A 8 hA
  obtain ⟨R₂,h2,H2⟩ := FH.K8.supply hD c hc A hA
  obtain ⟨R₃,h3,H3⟩ := FH.K9.evLoc hD c hc A hA
  obtain ⟨R₄,h4',H4⟩ := FH.V84K.denLoc hD c hc A hA
  obtain ⟨R₅,h5,H5⟩ := FH.K8.zero_cut hD c hc A hA
  refine ⟨max R₁ (max R₂ (max R₃ (max R₄ R₅))),h1.trans (le_max_left _ _),?_⟩
  intro R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he h₂
  simp only [max_le_iff] at hR
  obtain ⟨r1,r2,r3,r4,r5⟩ := hR
  obtain ⟨h,HK⟩ := H1 R₀ r1
  have sp := H2 R₀ r2 ε b P hor d J e0 hσ hτ hd h4 N hN he
  have p0 := FH.W17.probes3_none (J := J) (b := b) (ε := ε) (hor := hor) hD h₂
  have card : (Fintype.card Bool : ℝ) ≤ 8 := by simp; norm_num
  have hp (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) := FH.K9.cut_pr p0 card m u hu
  have k (m u hu) := HK ε b P hor d J e0 hσ hd h4 _ _ _ _ _ (hp m u hu) N hN he
  have ef (m u hu) := FH.W13.Phys.effI_exp (RQ.eff_intT ⟨_,hp m u hu⟩ hτ (k m u hu))
  have z0 : ∀ t : Bool, 0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ J := fun _ => ⟨le_rfl, Nat.cast_nonneg _⟩
  exact {
    mom := sp.mom
    loc := sp.loc _ h₂ (FH.W14.coupA_local b ε hor d h₂)
    prob := sp.prob
    zeff := sp.zeff
    probes := p0
    cut := hp
    slopes := FH.W17.slopes3 h₂
    den := H4 R₀ r4 ε b P hor d J e0 hσ hd h4 N hN he
    ev := H3 R₀ r3 ε b P hor d J e0 hσ hd h4 N hN he
    zero := H5 R₀ r5 ε b P hor d J e0 hσ hd h4 N hN he _ _ _ _ _ p0
    tame := fun m u hu => FH.V84KF.tameT_of (k m u hu)
    eff := ef
    meas := fun m u hu α v => by
      refine ((RQ.measuredO (k m u hu) α v).aestronglyMeasurable).congr ?_
      filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
      exact congrFun (RQ.cutJ_in hγ) v
    num := (FH.V84KF.intT hD h₂ (FH.V84KF.tameT_of (k 1 _ z0)) hτ (ef 1 _ z0) sp.zeff (by norm_num) (FH.V84KB.nE_gr (d := d) (J := J))).re }

/-- **INPUT here** (a5586eaaa9f8de483, FH/K9_Clause.lean): `Clause3` at one point from `In3`, `EarlierT`, (H12), `LDom`;
the row g and the offset are arbitrary, the costs at least 1 -/
def Reg3 (D : Local) : Prop :=
  ∀ (c : Cst), c.Ok → ∀ (A R₀ ε : ℝ) (b : SBas D) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J], 0 ≤ P.τ →
    ∀ N, RQ.EarlierT b ε P hor d J c R₀ A N → ∀ (h₂ : 2 ≤ d), In3 b ε P hor d J c R₀ N h₂ → ∀ (Cs δ₀ : ℝ), 0 ≤ Cs → 0 ≤ δ₀ →
      H9T b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂ Cs δ₀ →
    ∀ (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a), LDom b ε P hor d J c R₀ N 8 F →
    ∀ (g : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (cs : J86D.Join.Costs), Big 1 cs → C3 b ε P hor d J c R₀ N h₂ (book F hF) g o cs

variable [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {hor : Bool}

/-- **`NeedAt C3`**, CONDITIONAL on `Reg3 D` -/
theorem c3_lift (hD : D.Good) (H : Reg3 D) : NeedAt rk b cst hor (C3 (D := D)) := by
  refine needAt_ofH (k := fun _ _ => 1) hD fun K hK c hc A hA => ?_
  obtain ⟨R₁,-,I⟩ := in3 hD c hc A hA
  exact ⟨R₁, fun R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he h₂ Cs δ₀ hC hδ h9 F hF hl g o hg cs hk =>
    H c hc A R₀ ε b P hor d J hτ N he h₂ (I R₀ hR ε b P hor d J e0 hσ hτ hd h4 N hN he h₂) Cs δ₀ hC hδ h9 F hF hl g o cs hk⟩

omit [FHGR.U.Item3] in
/-- the form for all constants (`R20.At hor C3`), CONDITIONAL on `Reg3` -/
theorem c3U_of (hor : Bool) (H : ∀ D : Local, D.Good → Reg3 D) :
    FH.C86Q.Final.ForAll fun I D hD cst => @NeedAt I D FH.RZ.RK (FH.RZ.bs hD) cst hor C3 :=
  ⟨fun _ => 0, fun T D hD cst S K ru => @c3_lift (FH.R5.item3 T) D (FH.RZ.bs hD) cst FH.RZ.RK hor hD (H D hD)⟩
end FH.V84KC
#print axioms FH.V84KC.in3
#print axioms FH.V84KC.c3_lift
#print axioms FH.V84KC.c3U_of
