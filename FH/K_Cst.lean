/-
FH.K_Cst: **the constants of Part D are chosen once** (0.8 item 3, (D1)): `dcK` is explicit; with it `cp0, cg, cμ, mp, d1` of `DIn` and `cP` of `Asm14R` hold for every member of the class `item3 T`.
Join: `partD` of `FH.R5.OnD` follows from `PartK`, in which these fields, `d15`, `Asm19` (all three), `meas` and (R7) `split8`, `d12` are absent, and `cell`, `d16` are replaced by `Rec_13`, `J16`.
No axioms, no `sorry`.
-/
import FH.R5_All
import FH.K_D15
import FH.Q_OpA
import FH.KG_D12
import FH.K_Pl
import FH.K_Net
import FH.K_D16
import FH.HX_WP
import FH.HX_WL
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.K
open FH FH.DR FH.T.U FH.T.U.X FH.R5
open FHG (Model Fix3 Par Thr InI Sub Pref prm HC)
open FH.T (pull XF caseOf)
open FH.PB (prefB)
open FH.R4 (preH)

/-- the choice, in the order of 0.8: `h_*, C_ra, C, c_P` (tolerances) before `h₀`, `𝖡`; then `k₀ = 4𝖡+4c_P`, `c_gap`; then `c_μ = C_s`, `M_p = p_*+C_s+C_p`. Free: `C_sep ≥ 10` and the strip `str` -/
def dcK (T : Tl) (F : Fix3) (Cs ps Cp Csep str : ℝ) : DConst :=
  ⟨T.hs (preH F.X), T.Cra, T.Cgen, T.cP, 4 * F.X.P₀.B + 4 * T.cP, F.X.cgap, Cs, ps + Cs + Cp, Csep, str⟩
theorem dcK_ok {T : Tl} (hT : T.Ok) {F : Fix3} (hF : Itm T F) (Cs ps Cp : ℝ) {Csep : ℝ} (h10 : 10 ≤ Csep) (str : ℝ) : Fit T F (dcK T F Cs ps Cp Csep str) ∧
    D1 { (XF F Cs ps).P₀ with ν := 1 } (dcK T F Cs ps Cp Csep str) ∧ (dcK T F Cs ps Cp Csep str).cgap = (XF F Cs ps).cgap ∧ (XF F Cs ps).Cst ≤ (dcK T F Cs ps Cp Csep str).cμ ∧
    (XF F Cs ps).pst + (XF F Cs ps).Cst + Cp ≤ (dcK T F Cs ps Cp Csep str).Mp ∧ ∃ qP, CPis (dcK T F Cs ps Cp Csep str) qP := by
  have g : F.X.cgap ≤ 1 / 4 := hF.ok.x.gap.2.trans (min_le_right _ _)
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, rfl, le_rfl, le_rfl, ?_⟩
  · exact ⟨hF.ok.x.pos.1, hF.ok.x.pos.2.1, hT.hs _, hT.Cra, by have := hT.Cgen; show (6 : ℝ) ≤ T.Cgen; linarith, hF.h0le, by show |(1 : ℝ) - 1| ≤ _; norm_num, hF.hh, hF.hB, hF.cB, hF.BcP, hT.cP, hF.Bdy, le_rfl,
      ⟨hF.ok.x.gap.1, g⟩, h10⟩
  · obtain ⟨k, k0, e⟩ := hT.cPm
    exact ⟨k, k0, by show T.cP = _; rw [e, mul_comm]⟩

/-- `Asm14R` without `cP`, `d15`; `Rec_13` for `cell` -/
structure K14 (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) (Pal : Palette) : Prop where
  d7 : D7c P₀ c Pal
  loc : Core_loc P₀ c Pal
  opA : OpA_19 P₀ c Pal
  d8' : FH.X.D_8'_c P₀ c Pal
  opB : FH.X.OpB A G14 P₀ c Pal
  rec13 : Rec_13 A G14 P₀ c
  fill : FH.X.Core_fill14 P₀ c Pal
/-- `Asm17` with `J16` for `d16` -/
structure K17 (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) (Pal : Palette) : Prop where
  field : Field17
  j16 : ∀ k Df0, KOk P₀ c k → DR.D_14g A P₀ (c.kk k) Pal (OkAt G14 c k Df0) → ∃ cper > 0, ∃ Cq, J16 A P₀ (c.kk k) (OkAt G14 c k Df0) cper Cq
  d17' : ∀ k Df0, KOk P₀ c k → DR.D_14g A P₀ (c.kk k) Pal (OkAt G14 c k Df0) → FH.X.D_17'c A P₀ (c.kk k) (OkAt G14 c k Df0)
  shell17 : ∀ k Df0, KOk P₀ c k → FH.X.Core_shell17 A P₀ (c.kk k) Pal (OkAt G14 c k Df0)
/-- R7: Lemma D.12 (`FH.KG.d12E`), since `StateOk` now has `Supp` -/
theorem d12_of (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) : D_12 A G14 P₀ c := fun CH κ hκ ε hε => by
  obtain ⟨d₀, ε₁, h1, h⟩ := FH.KG.d12E A G14 P₀ c CH κ hκ ε hε
  exact ⟨d₀, ε₁, h1, fun S D m a hs => h S D m a hs hs.ok.supp.1⟩
/-- R7: `Core_split8R` is `FH.QG.core_split8Q`, since `StateOk` now has `Supp` -/
theorem split8_of {P₀ : Params} {c : DConst} {Pal : Palette} (h1 : Pal.Fits P₀.B) (h2 : 2 * (P₀.B ^ 2 + 16) ≤ Pal.N) : FH.X.Core_split8R P₀ c Pal := by
  obtain ⟨C₅, h0, H⟩ := FH.QG.core_split8Q P₀ c Pal h1 h2
  refine ⟨C₅, h0, fun k hk Cm hC => ?_⟩
  obtain ⟨a, b, d, e, f, H⟩ := H k hk Cm hC
  exact ⟨a, b, d, e, f, fun S hS => H S hS hS.supp⟩
theorem asm14_of {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Pal : Palette} (h1 : Pal.Fits P₀.B) (h2 : 2 * (P₀.B ^ 2 + 16) ≤ Pal.N) (hσ : 0 < P₀.σ) (hc : ∃ qP, CPis c qP) (h : K14 A G14 P₀ c Pal) : FH.X.Asm14R A G14 P₀ c Pal :=
  ⟨hc, h.d7, h.loc, h.opA, h.d8', h1, h2, h.opB, d1013_of h.rec13, d15 (by positivity), h.fill⟩
theorem asm17_of {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Pal : Palette} (h : K17 A G14 P₀ c Pal) : FH.X.Asm17 A G14 P₀ c Pal :=
  ⟨h.field, fun k Df0 hk h14 => by
    obtain ⟨cper, hc, Cq, hj⟩ := h.j16 k Df0 hk h14
    exact ⟨cper, hc, Cq, Cq, d16_of (fun S D hO => hO.meas) hc hj⟩, h.d17', h.shell17⟩
/-- all of `Asm19` -/
theorem asm19 (P₀ : Params) (c : DConst) : Asm19 P₀ c := ⟨FH.HX.D_E_15_7_proof, fun k _ => FH.HX.Sh.D_18v_proof P₀ (c.kk k), fun k _ => placement P₀ (c.kk k)⟩

/-- **what is left of `partD`**: the constants are `dcK`; to choose are the strip, `C_sep ≥ 10`, `C_p ≥ 0` and the palette -/
def PartK [FHGR.U.Item3] (T : Tl) (M : Model) (rk : FH.RankRule) (τ : ℝ) : Prop :=
  ∀ h : HC, ∃ e2D > 0, ∀ e2s, 0 < e2s → e2s ≤ e2D → ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = τ → ∀ Cs > 0, ∀ ps > 0, StdAt M Cs ps →
    ∃ (Pal : FH.Palette) (Cp Csep str : ℝ), Pal.Fits F.X.P₀.B ∧ 2 * (F.X.P₀.B ^ 2 + 16) ≤ Pal.N ∧ 0 ≤ Cp ∧ 10 ≤ Csep ∧ SameQ rk M F (XF F Cs ps) Cp str ∧
      (∀ s₀ : ℝ, ∃ t : Thr, ∀ (q : Par) (D μ m : ℝ), 1 ≤ D → FHGR.U.SPrAll (pull rk) M F q t s₀ D → InI M F q D μ → Sub M q.ε μ m → FHGR.U.PotOkM q.ε₀ (Pref M F q μ D) →
        ∃ p, |p - (prm M F q μ m).p| ≤ Cp / D ∧ PriceOk str (FH.DR.st (setP (caseOf M F q μ m D ⊤ ⊤) p)) ∧ p = (prm M F q μ m).p) ∧
      ∀ s₀ : ℝ, ∃ t : Thr, ∀ d0 : ℝ, K14 (AFu rk (XF F Cs ps) Cp) (G14Exact rk M F h e2s t s₀ d0) (XF F Cs ps).P₀ (dcK T F Cs ps Cp Csep str) Pal ∧
        K17 (AFu rk (XF F Cs ps) Cp) (G14Exact rk M F h e2s t s₀ d0) (XF F Cs ps).P₀ (dcK T F Cs ps Cp Csep str) Pal
theorem partD_of {T : Tl} (hT : T.Ok) {M : Model} {rk : FH.RankRule} {τ : ℝ} (H : @PartK (item3 T) T M rk τ) : letI := item3 T
    ∀ h : HC, ∃ e2D > 0, ∀ e2s, 0 < e2s → e2s ≤ e2D → ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = τ → ∀ Cs > 0, ∀ ps > 0, StdAt M Cs ps →
      ∃ (dc : FH.DConst) (Pal : FH.Palette) (Cp : ℝ), Fit T F dc ∧ FH.T.U.X.DIn rk M h e2s F Cs ps dc Pal Cp := by
  letI := item3 T
  intro h
  obtain ⟨e2D, h0, H⟩ := H h
  refine ⟨e2D, h0, fun e2s h1 h2 F hF hτ Cs hCs ps hps hst => ?_⟩
  obtain ⟨Pal, Cp, Csep, str, p1, p2, c0, c10, hsame, hpres, hasm⟩ := H e2s h1 h2 F hF hτ Cs hCs ps hps hst
  have hI : Itm T F := by unfold FHGR.U.Adm3 at hF; exact hF
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := dcK_ok hT hI Cs ps Cp c10 str
  refine ⟨dcK T F Cs ps Cp Csep str, Pal, Cp, a1, ⟨c0, a3, a4, a5, a2, hsame, hpres, fun s₀ => ?_⟩⟩
  obtain ⟨t, ht⟩ := hasm s₀
  refine ⟨t, fun d0 => ?_⟩
  obtain ⟨b1, b2⟩ := ht d0
  exact JointD.of_asm (asm14_of p1 p2 (show 0 < F.X.P₀.σ from hI.ok.x.g11.1) a6 b1) (asm17_of b2) (asm19 _ _)
/-- type check: `PartK` gives exactly the field `partD` of `OnD` -/
example {T : Tl} (hT : T.Ok) {Cf : ℝ → ℝ} {D : FH.HI.Local} {rk₀ : FH.B.RankRule} {b : FH.PA.SBas D} {cst : FH.PA.CstF} (H : @PartK (item3 T) T (FH.P.modelP D (prefB D b cst)) (FH.W.rkF rk₀) D.τ)
    (o : @OnD (item3 T) T Cf D rk₀ b cst) : True := by
  letI := item3 T
  have h := partD_of hT H
  have : type_of% o.partD := h
  trivial
#print axioms partD_of
#print axioms dcK_ok
end FH.K
