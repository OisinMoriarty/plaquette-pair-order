/-
V84K_Region. `Q84.Field` on group B of H.13 (modules C86*)'s path from `RQ.EarlierT`, with every
input of groups A and B of H.13 that is proved discharged: the path law, integrability,
tameness, the local H8 bound, locality and zero site sums.

INPUT HYPOTHESES of `field_region`: the operator comparisons `Core`
(sharp, Local3, Local4 for T = Bool), and the clauses `Clause3`, `Clause4`.
THE FIELD h13 IS NOT CLOSED HERE.
-/
import FH.V84K_Field
import FH.K8_Local
import FH.C86Q_Windows

open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.HX.Pm
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.V84KF
open Classical FH.PA FH.PB FH.R6 FH.AR FH.C FH.W13 FH.W13.Slot FH.C86Z FH.W13.Interface FH.V84Z FH.Q84.Need FH.V84S FH.V84J
open FH.C86Q (Lab' lab_countable)
open FH.V84K (Clause3 Clause4 LDom)

/-- INPUT. The operator side of `RequestT`: no integrability or measurability clause. -/
structure Core {D : Local} (b : SBas D) (ε μ : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
    {T E : Type} [Fintype T] [Fintype E] (c : Cst) (R₀ : ℝ) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)
    (O : ℝ → E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ) (N : ℕ) (η : ℝ) : Prop where
  small : η ≤ (Nn d ^ 40)⁻¹
  sharp : ∀ (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J),
    H7 b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N η (zex (model D ε μ d J u O))
  three : Local3 b ε μ P hor d J (T := T) c R₀ ρ τ O N η
  four : Local4 b ε μ P hor d J (T := T) c R₀ ρ τ O N η

/-- **`Q84.Field` in the region `EarlierT`.** CONDITIONAL on `Core`, `Clause3`, `Clause4`. -/
theorem field_region {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε μ : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → 0 ≤ P.τ → Even d → 4 ≤ d →
      ∀ N, 0 < N → RQ.EarlierT b ε P hor d J c R₀ A N →
      ∀ (q : FH.C86Q.Couplings b ε hor d) (h₂ : 2 ≤ d) (F : (scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a),
      LDom b ε P hor d J c R₀ N 8 F →
      ∀ (E : Type) [Fintype E] (T' : Type) [Fintype T'] (r : Readout J T') (ρ : ℝ → Ac d → E → ℂ)
        (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (Op : E → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ) (η : ℝ),
      Interface.Probes b ε hor d J r ρ τ 8 →
      Core b ε μ P hor d J (T := Bool) c R₀ ρ τ (fun _ => Op) N η →
      ∀ (z : E → ℂ), (∀ s x e, starRingEnd ℂ (ρ s x e) = z e * ρ s x e) → (∀ s v e, starRingEnd ℂ (τ s v e) = z e * τ s v e) →
      ∀ (l a : Link d → E), (∀ e, Op (l e) = FH.HR.D84G.rate D e) → (∀ e, Op (a e) = Je D.bF e) → (∀ e, z (a e) = -1) →
      ∀ (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (K : ℝ), 1 ≤ K → (∀ e x, |f e x| ≤ K) → (∀ e, |o e| ≤ K) →
      ∀ (cs : J86D.Join.Costs), 1 ≤ cs.density → 2 * dErr d K η ≤ cs.sample →
      2 * Nn d * (K^2 * η) < Nn d * (D.τ*J) → (2 * Nn d)^2 * (K^2 * η) < Nn d * (D.τ*J) →
      Clause3 q h₂ (FH.C86Q.book F hF) (J86.E.nearby J) f o cs l ρ τ →
      Clause4 q h₂ (FH.C86Q.book F hF) (J86.E.nearby J) f o cs a ρ τ →
      ∀ r₀ : ℝ,
      haveI : Countable (Lab' b ε P hor d J c R₀ N) := lab_countable
      haveI : NeZero (FH.C86Q.path b ε P hor d J c R₀ N q h₂).J := ‹NeZero J›
      FH.Q84.Field D ⟨r₀, ε, d, D.τ*J, μ⟩ (FH.C86Q.path b ε P hor d J c R₀ N q h₂) (FH.C86Q.book F hF) (J86.E.nearby J : J86.E.Shifts J)
        (V84K.events P J c R₀ N q h₂) f o cs (pf (D.τ*J) (two (Hmu D d ε μ)) / Zeff b ε P hor d J c R₀ N) := by
  obtain ⟨R₁,h1,H1⟩ := RQ.keepT hD c hc A 8 hA
  obtain ⟨R₂,h2,H2⟩ := V84K.denLoc hD c hc A hA
  obtain ⟨R₃,h3,H3⟩ := V84K.zeroT hD c hc A 8 hA
  refine ⟨max R₁ (max R₂ R₃), h1.trans (le_max_left _ _), ?_⟩
  intro R₀ hR ε μ b P hor d J _ _ e0 hσ hτ0 hd h4 N hN he q h₂ F hF hL E _ T' _ r ρ τ Op η hp hc4 z hρ hτ l a hl ha hz
    f o K hK hf ho cs hcs e1 e3 e4 c3 c4 r₀
  haveI : Countable (Lab' b ε P hor d J c R₀ N) := lab_countable
  have g1 := (le_max_left _ _).trans hR
  have g2 := ((le_max_left R₂ R₃).trans (le_max_right R₁ _)).trans hR
  have g3 := ((le_max_right R₂ R₃).trans (le_max_right R₁ _)).trans hR
  obtain ⟨h,HK⟩ := H1 R₀ g1
  have card : max (8:ℝ) (Fintype.card Bool) ≤ 8 := by simp; norm_num
  have ps (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) : Interface.Probes b ε hor d J (Readout.sample u hu) ρ τ 8 :=
    RQ.probes_up card (FH.W13.Phys.sample_probes hp u hu)
  have pc (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (m : ℕ) (I : Fin m → Set ℝ) (hI : Bins J m I) :
      Interface.Probes b ε hor d J (Readout.sample u hu) (cutO d ρ I) (cutV b ε hor d τ I) 8 :=
    RQ.probes_up card (FH.W13.Phys.cut_probes hp hI.meas hI.disj u hu)
  have rq : RequestT b ε μ P hor d J (T := Bool) c R₀ ρ τ (fun _ => Op) N η :=
    ⟨hc4.small, hc4.sharp,
      fun m I hI u hu => FH.W13.Phys.effI_exp (RQ.eff_intT ⟨_,pc u hu m I hI⟩ hτ0 (HK ε b P hor d J e0 hσ hd h4 _ _ _ _ _ (pc u hu m I hI) N hN he)),
      fun u hu => FH.W13.Phys.effI_exp (RQ.eff_intT ⟨_,ps u hu⟩ hτ0 (HK ε b P hor d J e0 hσ hd h4 _ _ _ _ _ (ps u hu) N hN he)),
      hc4.three, hc4.four⟩
  have kr := V84K.kernels q h₂ (J86.E.nearby J) f o cs F hF hL ps (H2 R₀ g2 ε b P hor d J e0 hσ hd h4 N hN he)
    (fun u hu => H3 R₀ g3 ε b P hor d J e0 hσ hd h4 _ _ _ ρ τ (ps u hu) N hN he) V84K.nearby_self hcs c3 c4
    (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)
  exact field_close q h₂ hD hτ0 rq hp
    (fun u hu => ⟨tameT_of (HK ε b P hor d J e0 hσ hd h4 _ _ _ _ _ (ps u hu) N hN he),
      fun m => tameT_of (HK ε b P hor d J e0 hσ hd h4 _ _ _ _ _ (pc u hu _ _ (bins (J := J) (m^2))) N hN he)⟩)
    hρ hτ hl ha hz hK hf ho kr r₀ e1 e3 e4

/-- `Parts.bare`: the a slope of an ordinary event is at most 2 -/
theorem events_bounded {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
    {c : Cst} {R₀ : ℝ} {N : ℕ} (q : FH.C86Q.Couplings b ε hor d) (h₂ : 2 ≤ d) :
    (V84K.events P J c R₀ N q h₂).Bounded := fun z => ae_of_all _ fun γ n _ => by
  change |if h : n < γ.1.1.1 then q.u (γ.1.1.2.2 ⟨n,h⟩) z.1 else 0| ≤ 2
  split
  · next h =>
    have h0 (i) : 0 ≤ FH.C86Q.onLink i (γ.1.1.2.2 ⟨n,h⟩) := by
      have := (abs_nonneg _).trans (q.u_le (γ.1.1.2.2 ⟨n,h⟩) i); linarith
    have h1 := (Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ z.1)).trans (FH.C86Q.onLink_sum (γ.1.1.2.2 ⟨n,h⟩))
    exact (q.u_le _ _).trans (by linarith)
  · simp
end FH.V84KF
#print axioms FH.V84KF.events_bounded
#print axioms FH.V84KF.field_region
