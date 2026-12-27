/-
FH.W19_Prep. All regularity, measurability and locality facts which Item 8 of (H22) needs at one parameter point, for the actual
model (couplings `coupA`, family `ro3`, `ve3`, slots a e = (0,e)), from `EarlierT` alone.
`cut` is stated for every finite family of at most 8 sample times (so for `Bool` and for `Empty`).
-/
import FH.K8_Item10
import FH.K8_Edge
import FH.I1_Lin
import FH.V84K_Item0
import FH.C86Q_TPath
open MeasureTheory Filter Topology FH.C
noncomputable section
namespace FH.W19
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.V84S FH.V84K
open FH.Q84.Need (cutO cutV)
local notation "Ts" => RQ.Tq

structure Prep {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
    (c : Cst) (R₀ : ℝ) (N : ℕ) (h₂ : 2 ≤ d) : Prop where
  mom : FH.C86Q.TT.AllMom b ε P hor d J c R₀ N
  loc : FH.C86Q.TT.LocT b ε hor d (FH.W14.coupA b ε hor d h₂) h₂ P J c R₀ N
  rel : FH.I1.Relates 8 b ε P hor d J c R₀ N
  zero : ∀ {T E : Type} [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
    Interface.Probes b ε hor d J r ρ τ 8 → ZeroT b ε P hor d J c R₀ N r ρ τ
  den : DenLoc b ε P hor d J c R₀ N
  ev : FH.K9.EvLoc b ε P hor d J c R₀ N
  zeff : 0 < Interface.Zeff b ε P hor d J c R₀ N
  prob : IsProbabilityMeasure (Interface.law b ε P hor d J c R₀ N)
  cut : ∀ {T : Type} [Fintype T], Fintype.card T ≤ 8 → ∀ (m : ℕ) (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J),
    Interface.Probes b ε hor d J (Readout.sample u hu) (cutO d (FH.W17.ro3 b ε hor d h₂) (bin J (m^2)))
      (cutV b ε hor d (FH.W17.ve3 b ε hor d h₂) (bin J (m^2))) 8
  coef : ∀ {T : Type} [Fintype T], Fintype.card T ≤ 8 → ∀ (m : ℕ) (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (α v),
    AEStronglyMeasurable (fun γ => (Interface.potN b ε P hor d J c R₀ (Readout.sample u hu)
      (cutO d (FH.W17.ro3 b ε hor d h₂) (bin J (m^2))) (cutV b ε hor d (FH.W17.ve3 b ε hor d h₂) (bin J (m^2))) N).val α γ ∅ v)
      (Interface.law b ε P hor d J c R₀ N)
  int : ∀ (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (m s s' e e' k l n),
    Integrable (I4 b ε P hor (J := J) c R₀ (FH.W17.ro3 b ε hor d h₂) (FH.W17.ve3 b ε hor d h₂) N f o (fun e => (0,e)) m s s' e e' k l n)
      (Interface.law b ε P hor d J c R₀ N)
  curr : ∀ (e : Link d) (κ : ℕ) (t : ℝ), 0 ≤ t →
    AEStronglyMeasurable ((path b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂).A e κ t) (Interface.law b ε P hor d J c R₀ N)
  four : ∀ K a : ℝ, Integrable (fun γ : HB d J => K * (a * (1 + FH.W13.Phys.nE γ.1))^4) (Interface.law b ε P hor d J c R₀ N)
  nev : Integrable (fun γ : HB d J => (FH.W13.Phys.nE γ.1 : ℝ)) (Interface.law b ε P hor d J c R₀ N)

set_option maxHeartbeats 1000000 in
theorem prep {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → 0 ≤ P.τ → Even d → 4 ≤ d →
      ∀ N, 0 < N → RQ.EarlierT b ε P hor d J c R₀ A N → ∀ (h₂ : 2 ≤ d), Prep b ε P hor d J c R₀ N h₂ := by
  obtain ⟨R₁,h1,H1⟩ := RQ.keepT hD c hc A 8 hA
  obtain ⟨R₂,-,H2⟩ := FH.K8.supply hD c hc A hA
  obtain ⟨R₃,-,H3⟩ := FH.K9.evLoc hD c hc A hA
  obtain ⟨R₄,-,H4⟩ := FH.V84K.denLoc hD c hc A hA
  obtain ⟨R₅,-,H5⟩ := FH.I1.relates hD c hc A 8 hA
  obtain ⟨R₆,-,H6⟩ := FH.V84K.zeroT hD c hc A 8 hA
  refine ⟨max R₁ (max R₂ (max R₃ (max R₄ (max R₅ R₆)))),h1.trans (le_max_left _ _),?_⟩
  intro R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he h₂
  simp only [max_le_iff] at hR
  obtain ⟨g1,g2,g3,g4,g5,g6⟩ := hR
  obtain ⟨h,HK⟩ := H1 R₀ g1
  have sp := H2 R₀ g2 ε b P hor d J e0 hσ hτ hd h4 N hN he
  haveI := sp.prob
  have p0 := FH.W17.probes3_none (J := J) (b := b) (ε := ε) (hor := hor) hD h₂
  have hp {T : Type} [Fintype T] (hT : Fintype.card T ≤ 8) (m : ℕ) (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) :
      Interface.Probes b ε hor d J (Readout.sample u hu)
      (cutO d (FH.W17.ro3 b ε hor d h₂) (bin J (m^2))) (cutV b ε hor d (FH.W17.ve3 b ε hor d h₂) (bin J (m^2))) 8 :=
    RQ.probes_up (max_le le_rfl (by exact_mod_cast hT)) (FH.W13.Phys.cut_probes p0 (bins (J := J) (m^2)).meas (bins (J := J) (m^2)).disj u hu)
  have k {T : Type} [Fintype T] (hT : Fintype.card T ≤ 8) (m : ℕ) (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) :=
    HK ε b P hor d J e0 hσ hd h4 _ _ _ _ _ (hp hT m u hu) N hN he
  have cB : Fintype.card Bool ≤ 8 := by simp
  have lq := FH.W14.coupA_local b ε hor d h₂
  have z0 : ∀ t : Bool, 0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ J := fun _ => ⟨le_rfl, Nat.cast_nonneg _⟩
  have hE : Integrable (fun γ : HB d J => (1 + FH.W13.Phys.nE γ.1 : ℝ)) (Interface.law b ε P hor d J c R₀ N) := by
    have := FH.V84KF.intT hD h₂ (FH.V84KF.tameT_of (k cB 1 _ z0)) hτ
      (FH.W13.Phys.effI_exp (RQ.eff_intT ⟨_,hp cB 1 _ z0⟩ hτ (k cB 1 _ z0))) sp.zeff (by norm_num) (FH.V84KB.nE_gr (d := d) (J := J))
    exact this.re
  refine ⟨sp.mom,sp.loc _ h₂ lq,H5 R₀ g5 ε b P hor d J e0 hσ hd h4 N hN he,
    fun r ρ τ hq => H6 R₀ g6 ε b P hor d J e0 hσ hd h4 _ _ r ρ τ hq N hN he,
    H4 R₀ g4 ε b P hor d J e0 hσ hd h4 N hN he,H3 R₀ g3 ε b P hor d J e0 hσ hd h4 N hN he,sp.zeff,sp.prob,
    fun hT => hp hT,fun hT m u hu α v => ?_,fun f o m s s' e e' k' l n => ?_,fun e κ t ht => ?_,
    fun K a => FH.K8.law_four (FH.V84KF.tameT_of (k cB 1 _ z0)) hD h₂ hτ sp.zeff K a,?_⟩
  · refine ((RQ.measuredO (k hT m u hu) α v).aestronglyMeasurable).congr ?_
    filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
    exact congrFun (RQ.cutJ_in hγ) v
  · have q := hp cB m _ (u4_mem J m s s' k' l)
    have o' := k cB m _ (u4_mem J m s s' k' l)
    exact FH.V84KF.item_intT hD h₂ (FH.V84KF.tameT_of o') hτ
      (FH.W13.Phys.effI_exp (RQ.eff_intT ⟨_,q⟩ hτ o')) sp.zeff q.ordm q.ord (by norm_num) _ _ _ n
  · have w : Measurable fun γ : Ts d J => (path b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂).A e κ t γ.1 :=
      ((evs_meas _ κ 0 t).comp (measurable_subtype_coe.comp measurable_subtype_coe)).add
        (FH.C86Q.TT.corr_measT (FH.W14.coupA b ε hor d h₂) h₂ hD sp.meas κ ht 0 e)
    refine ((FH.C86Q.TT.ind_meas P w).aestronglyMeasurable).congr ?_
    filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
    exact Set.indicator_of_mem hγ _
  · refine (hE.sub (integrable_const (1:ℝ))).congr (Eventually.of_forall fun γ => ?_)
    simp
end FH.W19
#print axioms FH.W19.prep
