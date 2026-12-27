/-
K8_C3. The three inputs of the assembly of `Clause3` (FH/K9_Clause.lean) in the form asked there, along `K9.FJ J`:
  hR  the mean of the replacement errors tends to 0      (from `er_mean`; HYPOTHESIS hms: measurability of the error)
  hX  the packets of `Xb`, mass `J86.E.count`            (from `Xb_packet`)
  hZ  the packets of `Zb`                                (from `Zb_corr`)
HYPOTHESIS hz of hX, hZ: H.8(a) for the cut families; `zero_cut` gives it from `EarlierT`.
-/
import FH.K8_Three
import FH.K8_ErMean
open MeasureTheory Filter FH.C Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.K8
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86Q FH.C86Q.TT FH.V84S FH.K9
open FH.V84K (LDom Tz DenLoc ZeroT)
open FH.Q84.Need (cutO cutV)
open RQ (EarlierT)
open FH.C86Q.Wire (H9T)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ} {E T' : Type} [Fintype E] [Fintype T']
  {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
  {f : Link d → HI.Site d → ℝ} {o : Link d → ℝ} {l : Link d → E}
  {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ}

theorem count_evs (q : Couplings b ε hor d) (h₂ : 2 ≤ d) (e : Link d) (k : Fin J) (γ : HB d J) :
    J86.E.count (path b ε P hor d J c R₀ N q h₂) e k γ = evs (onLink e) k 0 1 γ.1 := by
  change evs (onLink e) k 0 1 γ.1 - evs (onLink e) k 0 0 γ.1 = _
  exact evs_inc _ _ le_rfl zero_le_one _

theorem hX (q : Couplings b ε hor d) (h₂ : 2 ≤ d) (hF : ∀ a, 0 ≤ F a) (h8 : LDom b ε P hor d J c R₀ N 8 F)
    {r : Readout J T'} (hp : Interface.Probes b ε hor d J r ρ τ 8) (hden : DenLoc b ε P hor d J c R₀ N)
    (hz : ∀ (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J),
      ZeroT b ε P hor d J c R₀ N (Readout.sample u hu) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))))
    (lo : ∀ s x e, ρ s (.inl x) (l e) = (onLink e (.inl x) : ℂ)) {A : ℝ} (hA : 1 ≤ A) :
    ∀ᶠ m in FJ J, ∀ (k : Fin J) (i : Link d), ∀ᵐ γ ∂Interface.law b ε P hor d J c R₀ N,
      J86.E.Packet (J86.E.Sample (book F hF) f A (J86.E.nearby J) k k i i) (J86.E.count (path b ε P hor d J c R₀ N q h₂) i k γ)
        (Xb b ε P hor J c R₀ N ρ τ f l m k i γ) := by
  filter_upwards [FJ_dvd (J := J)] with m hm k i
  filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
  rw [count_evs]
  exact Xb_packet hF h8 hp hden (hz m) hγ hm.1 hm.2 hA lo k i

theorem hZ (hF : ∀ a, 0 ≤ F a) (h8 : LDom b ε P hor d J c R₀ N 8 F)
    {r : Readout J T'} (hp : Interface.Probes b ε hor d J r ρ τ 8) (hden : DenLoc b ε P hor d J c R₀ N)
    (hz : ∀ (m : ℕ) (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J),
      ZeroT b ε P hor d J c R₀ N (Readout.sample u hu) (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))))
    (lo : ∀ s x e, ρ s (.inl x) (l e) = (onLink e (.inl x) : ℂ)) (lv : ∀ s v e, τ s v (l e) = 0)
    (hev : EvLoc b ε P hor d J c R₀ N) {A G : ℝ} (hA : 1 ≤ A) (hG : 1 ≤ G) :
    ∀ᶠ m in FJ J, ∀ (a : Lab' b ε P hor d J c R₀ N) (k : Fin J) (i : Link d), ∀ᵐ γ ∂Interface.law b ε P hor d J c R₀ N,
      J86.E.LCorr (book F hF) G a (book F hF) f A (J86.E.nearby J) k i (Zb b ε P hor J c R₀ N ρ τ f l m a k i γ) := by
  filter_upwards [FJ_dvd (J := J)] with m hm a k i
  filter_upwards [RQ.law_ae b ε P hor d J c R₀ N] with γ hγ
  exact Zb_corr hF h8 hp hden (hz m) hγ hm.1 hm.2 hA lo lv hev hG a k i

theorem hR [Fintype (Lab' b ε P hor d J c R₀ N)] (q : Couplings b ε hor d) (h₂ : 2 ≤ d) {Cs δ₀ : ℝ} (hD : D.Good)
    (h : EarlierT b ε P hor d J c R₀ A N) (hm : AllMom b ε P hor d J c R₀ N) (hloc : LocT b ε hor d q h₂ P J c R₀ N)
    (h9 : H9T b ε P hor d J c R₀ N q h₂ Cs δ₀) (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)
    (hP : IsProbabilityMeasure (Interface.law b ε P hor d J c R₀ N))
    (hF : ∀ a, 0 ≤ F a) (h8 : LDom b ε P hor d J c R₀ N 8 F) {r : Readout J T'} (hp : Interface.Probes b ε hor d J r ρ τ 8)
    (hms : ∀ m : ℕ, 0 < m → J ∣ m → AEStronglyMeasurable (fun γ => ∑ a, Er1 b ε P hor J c R₀ N ρ τ f o l m a γ +
      ∑ a, Er2 b ε P hor J c R₀ N ρ τ f o l m a γ) (Interface.law b ε P hor d J c R₀ N)) :
    Tendsto (fun m : ℕ => ∫ γ, (∑ a, Er1 b ε P hor J c R₀ N ρ τ f o l m a γ + ∑ a, Er2 b ε P hor J c R₀ N ρ τ f o l m a γ)
      ∂Interface.law b ε P hor d J c R₀ N) (FJ J) (𝓝 0) :=
  squeeze_zero_norm (fun m => norm_integral_le_integral_norm _) (er_mean q h₂ hD h hm hloc h9 hν hδ hC hP hF h8 hp hms).2
end FH.K8
#print axioms FH.K8.hX
#print axioms FH.K8.hZ
#print axioms FH.K8.hR
