/-
C86Q_WireCall. From `SupH` and the two β windows to `Wire.Call`.

  lc0_of       LC0S for the actual rank rule and prefix, from `lcb` and the
               constants (the chain of FH/R8_All: C.10, then B.10)
  early_call   the ONE lemma that produces `Early` (from TestBridge)
  call_of      N = Jd F q L > 0, sizes, InI, Sub, |μ| ≤ 1, `Early` from `SupH`
CONDITIONAL on `lcb` only: C12Bridge in `lc0_of`, TestBridge in the others.
-/
import FH.C86Q_Wire
import FH.R13_All

open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
noncomputable section
namespace FH.C86Q.Wire
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P FH.C86P.Physical
open FH.CN (LCbrS CstLC C12Bridge)
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI Jd)

/-- the rank rule of the fields -/
abbrev rkA : FHG.RankRule := FH.T.pull (FH.W.rkF (FH.K.rkK FH.b₀))

theorem lc0_of : ∃ C₀ : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {t : Fix3 → Thr},
    CstB6 C₀ D cst t → CstLC D cst t → (∃ t, C12Bridge D b cst rkA t) →
    FHGR.U.W.LC0S rkA (CY.source b cst) := by
  obtain ⟨C,hC⟩ := FH.CN.c10_CN
  refine ⟨fun x => max (C x) (R6.CN.C40 x), fun {_ D} hD {b cst t} h1 h2 l => ?_⟩
  have a : CstB6 C D cst t := FH.HY.CstB6.mono h1 fun x => le_max_left _ _
  have c : CstB6 R6.CN.C40 D cst t := FH.HY.CstB6.mono h1 fun x => le_max_right _ _
  obtain ⟨t3,h3⟩ := FH.CT.cht hD b cst
  obtain ⟨t4,h4⟩ := (FH.CN.lcb_iff_c12 hD c h3).mpr l
  have cz := hC hD a h2 h3 h4
  have sy := prefS_of (b := b) (FH.SY.symT_of hD a (FH.P84S.sym hD h1))
  have q1 := (FH.P.modelP_cond hD (R6.prefB D b cst) (FH.HX.Pm.G_1_modelP hD (R6.prefB D b cst)) FH.HX.Pm.G_4_proof).1
  obtain ⟨hb10,_⟩ := FH.RiskC.both hD a q1 cz sy
  have bc : FHGR.U.W.PartBC (FH.K.rkK FH.b₀) (FH.P.modelP D (R6.prefB D b cst)) :=
    ⟨FH.K.rkK_ok _, FH.K.rkK_loc _, cz, sy, hb10⟩
  exact FHGR.U.W.field_lc0 bc q1

variable [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {F : Fix3} {t1 : Fix3 → Thr} {Cl : ℝ}

/-- The only producer of `Early`: `RQ.region_of_test`. -/
theorem early_call (hD : D.Good) (h1 : CstB6 R6.CN.C40 D cst t1) (hLC : CstLC D cst t1)
    (l : ∃ t, FH.RiskH.NP.SimplePath.TestBridge D b cst rkA t) (hCl : 0 < Cl) (hF : Adm3 F) (hτ : F.X.P₀.τ = D.τ) :
    ∃ t : Thr, ∀ q : Par, q.Ok F t →
      ∀ (μ m S : ℝ) (N d J : ℕ) [NeZero d] [NeZero J] (hor : Bool),
      1 ≤ S → InI (CY.source b cst) F q S μ → FHG.Sub (CY.source b cst) q.ε μ m → Even d → Even J →
      (∀ i < N, 200 * FHG.Rj F q i ≤ d ∧ 200 * FHG.Rj F q i ≤ J) →
      (∀ i < N, CY.Assured rkA (CY.source b cst) F q Cl μ m 0 i) →
      Early b q.ε (Pm' D F q μ m) hor d J (cq cst F q) q.R₀ (Cl+1) N := by
  obtain ⟨t4,h4⟩ := l
  exact RQ.region_of_test hD h1 hLC h4 hCl hF hτ

set_option maxHeartbeats 1000000 in
/-- `SupH`, `Allowed` and the windows give `Call`, with A = Cl + 1, Cl the
constant of LC0S (fixed before F). -/
theorem call_of (hD : D.Good) (h1 : CstB6 R6.CN.C40 D cst t1) (hLC : CstLC D cst t1)
    (l : ∃ t, FH.RiskH.NP.SimplePath.TestBridge D b cst rkA t) (h0 : FHGR.U.W.LC0S rkA (CY.source b cst))
    (hF : Adm3 F) (hτ : F.X.P₀.τ = D.τ) (hor : Bool) (c₀ Cβ : ℝ) :
    ∃ t : Thr, ∀ q : Par, ∃ L1 : ℕ, ∀ ε, Par.Ok F t { q with ε := ε } →
      ∀ (L : ℕ) [NeZero L], Even L → L1 ≤ L → ∀ μ, FH.HX.SupH rkA (CY.source b cst) F q ε μ L →
        ∀ β, Allowed D.τ L β → (BLow L β ∨ BHigh c₀ Cβ L β) →
          ∃ (m : ℝ) (n : ℕ) (_ : NeZero (2*L*n)), β = D.τ * (2*L*n) ∧
            Call rkA b cst hor F c₀ Cβ (h0.choose + 1) { q with ε := ε } L μ m n := by
  obtain ⟨t0,H0⟩ := early_call hD h1 hLC l h0.choose_spec.1 hF hτ
  obtain ⟨Cv,_,h1⟩ := h1
  obtain ⟨C4,_,h1⟩ := h1 F hF hτ
  refine ⟨(t1 F).sup t0, fun q => ?_⟩
  by_cases hg : 1 ≤ q.R₀ ∧ 0 < (cq cst F q).cs
  swap
  · refine ⟨0, fun ε ok => absurd ?_ hg⟩
    obtain ⟨⟨⟨c1,-,-⟩,-⟩,-⟩ := h1 _ ok.left
    exact ⟨((Real.one_le_exp (by positivity)).trans ok.r).trans ok.R.1, c1.s.1⟩
  obtain ⟨L1,HL⟩ := FH.HY.thrL (FHGR.U.Adm3.ok hF) hg.1 hg.2 (A := 1) 8
  refine ⟨max L1 4, fun ε ok L nz ev hL μ hS β hA hr => ?_⟩
  obtain ⟨J1,h200,-⟩ := HL L ((le_max_left _ _).trans hL)
  have L4 : 4 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨hμ,m,hi,hs,htop,hpot⟩ := hS
  obtain ⟨n,n0,hβ⟩ := hA
  have nJ : NeZero (2*L*n) := ⟨by positivity⟩
  obtain ⟨⟨⟨hc,_,_⟩,_,hν,_⟩,_⟩ := h1 _ ok.left
  have R0 : 0 ≤ q.R₀ := by linarith [hg.1]
  have ρ1 : 1 ≤ F.rh := by linarith [(FHGR.U.Adm3.ok hF).s.2.1]
  have hsz : ∀ i < Jd F q L, 200 * FHG.Rj F q i ≤ L := fun i hi' => by
    refine le_trans ?_ h200
    have : F.rh^i ≤ F.rh^(Jd F q L - 1) := pow_le_pow_right₀ ρ1 (by omega)
    unfold FHG.Rj
    have := mul_le_mul_of_nonneg_left this R0
    linarith
  have LJ : (L:ℝ) ≤ (2*L*n : ℕ) := by
    have : L ≤ 2*L*n := by nlinarith
    exact_mod_cast this
  have L1' : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  refine ⟨m, n, nJ, hβ, ?_⟩
  exact { even := ev, four := L4, pos := n0, mu := hμ, ini := hi, sub := hs, top := htop, pot := hpot
          range := hβ ▸ hr, stage := J1, size := hsz, cstOk := hc, rate := hν
          early := H0 _ ok.right μ m L (Jd F q L) L (2*L*n) hor L1' hi hs ev ⟨L*n, by ring⟩
            (fun i hi' => ⟨hsz i hi', (hsz i hi').trans LJ⟩) (fun i hi' => htop.2 h0 i hi') }

#print axioms lc0_of
#print axioms early_call
#print axioms call_of
end FH.C86Q.Wire
