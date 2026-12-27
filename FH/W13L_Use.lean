/-
FH.W13L_Use. `C86Q.Exact` and `V84KF.Core` at a call site of H.13 (`Wire.Call`), N = J(L), J = 2 L n, η = N^{-40}.
CONDITIONAL. Open premises that remain:
* `exact_call`: `JWin` (JetExact for the windows, and the two coefficient clauses of the responses X);
* `core_call`:  `JTie` (JetExact for the tied data of the user and their cuts), and `Probes … 8` of the user's family.
Everything else is discharged: `Point` (W13L_Point), the normalization and the law (`RQ.keepT`, `RQ.law_okT`), the probe
constant 8 in all channels (`C86Q.part_probes`), (LC_j) from `LCin` (field `lcin` of `RZ.Known`). `StateRules` is not used.
-/
import FH.W13L_Point
import FH.V84K_Region
import FH.C86Q_Final
open MeasureTheory
set_option linter.unusedVariables false
noncomputable section
namespace FH.W13.L.Phys
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.C86Z FH.C86Z.Physical FH.V84Z FH.Q84.Need FH.C86Q
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI Jd)
open FH.C86Q.Wire (Call le2)

/-- normalization and law, from `EarlierT` alone -/
theorem lawful {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J],
      0 < ε → 3 * P.σ ≤ 1 → 0 ≤ P.τ → Even d → 4 ≤ d → ∀ N, 0 < N → RQ.EarlierT b ε P hor d J c R₀ A N →
      0 < Interface.Zeff b ε P hor d J c R₀ N ∧ IsProbabilityMeasure (Interface.law b ε P hor d J c R₀ N) := by
  obtain ⟨R₁,h1,H⟩ := RQ.keepT hD c hc A 8 hA
  refine ⟨R₁,h1,fun R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he => ?_⟩
  obtain ⟨h,H⟩ := H R₀ hR
  have p : Interface.Probes b ε hor d J (noRead J) (fun _ _ (_ : Empty) => 0) (fun _ _ (_ : Empty) => 0) 8 :=
    probes_of (fun _ _ => by simp) (fun _ e => e.elim) (fun _ _ => by simp; positivity) fun _ e => e.elim
  exact RQ.law_okT hτ (H ε b P hor d J e0 hσ hd h4 _ _ _ _ _ p N hN he)

section call
variable [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t4 : Fix3 → Thr}

set_option maxHeartbeats 2000000 in
/-- `Point` at a call site -/
theorem point_call (hD : D.Good) (h1 : CstB6 CN.C40 D cst t1) (hLC : FH.CN.CstLC D cst t1)
    (h4 : FH.RiskH.NP.SimplePath.TestBridge D b cst rk t4) (h5 : ∀ A > 0, ∃ t, FH.CY.GT.TopBrL D b cst rk A t)
    (Clow : ℝ) (hCl : 0 < Clow) (hlc : FH.HY.LCin rk (FH.P.modelP D (FH.R6.prefB D b cst)) Clow) (R₁ V₀ : Cst → ℝ)
    (hor : Bool) (c₀ Cβ A : ℝ) (F : Fix3) (hF : Adm3 F) (hτ : F.X.P₀.τ = D.τ) :
    ∃ t : Thr, ∀ q : Par, ∃ L1 : ℕ, ∀ ε, FHG.Par.Ok F t { q with ε := ε } →
      ∀ (L : ℕ) [NeZero L], L1 ≤ L → ∀ (μ m : ℝ) (n : ℕ) [NeZero (2*L*n)],
        Call rk b cst hor F c₀ Cβ A { q with ε := ε } L μ m n →
        Point b cst F { q with ε := ε } (Clow+1) R₁ V₀ μ m L (2*L*n) hor := by
  obtain ⟨t,H⟩ := point hD h1 hLC h4 h5 Clow hCl R₁ V₀ F hF hτ
  obtain ⟨t',hlc⟩ := hlc F hF hτ
  refine ⟨t.sup t',fun q => ?_⟩
  obtain ⟨L1,H⟩ := H q c₀ Cβ
  obtain ⟨L2,hlc⟩ := hlc q
  refine ⟨max L1 L2,fun ε ok L _ hL μ m n _ h => ?_⟩
  exact H ε ok.left L h.even ((le_max_left _ _).trans hL) μ m h.mu h.ini h.sub
    (hlc ε ok.right L inferInstance h.even ((le_max_right _ _).trans hL) μ m h.mu h.ini h.sub h.top h.pot) h.top.1 (2*L*n) ⟨n,rfl⟩
    (by have := h.range; push_cast; exact this) hor

set_option maxHeartbeats 2000000 in
/-- **`C86Q.Exact` at a call site**, CONDITIONAL on `JWin` only -/
theorem exact_call (hD : D.Good) (h1 : CstB6 CN.C40 D cst t1) (hLC : FH.CN.CstLC D cst t1)
    (h4 : FH.RiskH.NP.SimplePath.TestBridge D b cst rk t4) (h5 : ∀ A > 0, ∃ t, FH.CY.GT.TopBrL D b cst rk A t)
    (Clow : ℝ) (hCl : 0 < Clow) (hlc : FH.HY.LCin rk (FH.P.modelP D (FH.R6.prefB D b cst)) Clow)
    (hor : Bool) (c₀ Cβ A : ℝ) (F : Fix3) (hF : Adm3 F) (hτ : F.X.P₀.τ = D.τ) :
    ∃ t : Thr, ∀ q : Par, ∃ L1 : ℕ, ∀ ε, FHG.Par.Ok F t { q with ε := ε } →
      ∀ (L : ℕ) [NeZero L], L1 ≤ L → ∀ (μ m : ℝ) (n : ℕ) [NeZero (2*L*n)],
        Call rk b cst hor F c₀ Cβ A { q with ε := ε } L μ m n →
        ∀ (w : Couplings b ε hor L) (h₂ : 2 ≤ L) (k : ℕ) (X : HR.D84P.Responses L),
          JWin b ε μ hor (Pm' D F { q with ε := ε } μ m) L (2*L*n) (cq cst F q) q.R₀ (Jd F q L) w h₂ k X →
          Exact b ε hor L w h₂ (Pm' D F { q with ε := ε } μ m) (2*L*n) (cq cst F q) q.R₀ (Jd F q L) k (Nn L ^ 40)⁻¹ X := by
  have a0 : 0 ≤ Clow + 1 := by positivity
  let R : Cst → ℝ := fun c => if hc : c.Ok then max (exact_b hD c hc _ a0).choose (lawful hD c hc _ a0).choose else 0
  let V : Cst → ℝ := fun c => if hc : c.Ok then (exact_b hD c hc _ a0).choose_spec.choose else 0
  obtain ⟨t,H⟩ := point_call hD h1 hLC h4 h5 Clow hCl hlc R V hor c₀ Cβ A F hF hτ
  refine ⟨t,fun q => ?_⟩
  obtain ⟨L1,H⟩ := H q
  refine ⟨L1,fun ε ok L _ hL μ m n _ h w h₂ k X hj => ?_⟩
  have p := H ε ok L hL μ m n h
  have hc := p.cok
  have r := p.rad
  have v := p.deep
  simp only [R,V,dif_pos hc] at r v
  have z := (lawful hD _ hc _ a0).choose_spec.2 _ ((le_max_right _ _).trans r) ε b _ hor L (2*L*n) p.eps p.sig
    (by rw [p.tau]; exact hD.τpos.le) h.even p.four _ p.stage p.inp.early
  exact (exact_b hD _ hc _ a0).choose_spec.choose_spec.2 _ ((le_max_left _ _).trans r) ε μ b _ hor L (2*L*n) p.eps p.sig
    p.tau p.mu h.even p.four _ p.stage p.inp v z.1 z.2 w h₂ k X
    (fun n x δ hx ch => part_probes w h₂ hD k n x hx.mono ch) hj

set_option maxHeartbeats 2000000 in
/-- **`sharp`, `Local3`, `Local4` at a call site** (all of `V84KF.Core`, T = Bool), CONDITIONAL on `JTie` -/
theorem core_call (hD : D.Good) (h1 : CstB6 CN.C40 D cst t1) (hLC : FH.CN.CstLC D cst t1)
    (h4 : FH.RiskH.NP.SimplePath.TestBridge D b cst rk t4) (h5 : ∀ A > 0, ∃ t, FH.CY.GT.TopBrL D b cst rk A t)
    (Clow : ℝ) (hCl : 0 < Clow) (hlc : FH.HY.LCin rk (FH.P.modelP D (FH.R6.prefB D b cst)) Clow)
    (hor : Bool) (c₀ Cβ A : ℝ) (F : Fix3) (hF : Adm3 F) (hτ : F.X.P₀.τ = D.τ) :
    ∃ t : Thr, ∀ q : Par, ∃ L1 : ℕ, ∀ ε, FHG.Par.Ok F t { q with ε := ε } →
      ∀ (L : ℕ) [NeZero L], L1 ≤ L → ∀ (μ m : ℝ) (n : ℕ) [NeZero (2*L*n)],
        Call rk b cst hor F c₀ Cβ A { q with ε := ε } L μ m n →
        ∀ (T' E : Type) [Fintype T'] [Fintype E] (r : Readout (2*L*n) T') (ρ : ℝ → Ac L → E → ℂ) (τ : ℝ → (Ysy b ε hor L).V → E → ℂ)
          (O : ℝ → E → Matrix (Fock L × Fock L) (Fock L × Fock L) ℂ),
          Interface.Probes b ε hor L (2*L*n) r ρ τ 8 →
          JTie b ε μ hor (Pm' D F { q with ε := ε } μ m) L (2*L*n) (cq cst F q) q.R₀ ρ τ (Jd F q L) O →
          FH.V84KF.Core b ε μ (Pm' D F { q with ε := ε } μ m) hor L (2*L*n) (T := Bool) (cq cst F q) q.R₀ ρ τ O (Jd F q L) (Nn L ^ 40)⁻¹ := by
  have a0 : 0 ≤ Clow + 1 := by positivity
  let R : Cst → ℝ := fun c => if hc : c.Ok then max (locals hD c hc _ 8 2 a0).choose (lawful hD c hc _ a0).choose else 0
  let V : Cst → ℝ := fun c => if hc : c.Ok then (locals hD c hc _ 8 2 a0).choose_spec.choose else 0
  obtain ⟨t,H⟩ := point_call hD h1 hLC h4 h5 Clow hCl hlc R V hor c₀ Cβ A F hF hτ
  refine ⟨t,fun q => ?_⟩
  obtain ⟨L1,H⟩ := H q
  refine ⟨L1,fun ε ok L _ hL μ m n _ h T' E _ _ r₀ ρ τ O hp hj => ?_⟩
  have p := H ε ok L hL μ m n h
  have hc := p.cok
  have r := p.rad
  have v := p.deep
  simp only [R,V,dif_pos hc] at r v
  have z := (lawful hD _ hc _ a0).choose_spec.2 _ ((le_max_right _ _).trans r) ε b _ hor L (2*L*n) p.eps p.sig
    (by rw [p.tau]; exact hD.τpos.le) h.even p.four _ p.stage p.inp.early
  obtain ⟨s1,s3,s4⟩ := (locals hD _ hc _ 8 2 a0).choose_spec.choose_spec.2 _ ((le_max_left _ _).trans r) ε μ b _ hor L (2*L*n) p.eps p.sig
    p.tau p.mu h.even p.four _ p.stage p.inp v Bool T' E r₀ ρ τ O hp (by simp) hj
  exact ⟨le_rfl,fun u hu => ⟨z.1,z.2,s1 u hu⟩,s3,s4⟩
end call
#print axioms lawful
#print axioms point_call
#print axioms exact_call
#print axioms core_call
end FH.W13.L.Phys
