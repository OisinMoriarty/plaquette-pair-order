/-
RQ_Win. `RQ.NeedWinU` from `JetExact` for the windows as the only hypothesis. The responses are `W17.XR` (heat responses with the
factor pf/Zeff, one X for all cells); M = max 2 (W17.MX D) depends on D.τ only.
* `needWinU_of`   from `NeedJetU`: `W17.JetCh` at every call site and every cell;
* `needJetU_of`   `NeedJetU` from `JetOpen`: `StageP` and `IndepP` of FH.W14_Final for R₀ above a threshold;
* `cn_call`       their hypothesis `cC2 P ≤ c.Cn` at the call sites, from `CstB6` (Cn ≥ cnD D) and a threshold for ε.
-/
import FH.RQ_Exact
import FH.W17_JWin
import FH.W14_Final
import FH.CY_PrepareBridge
set_option linter.unusedVariables false
noncomputable section
namespace FH.RQ
open Classical FH.PA FH.R6 FH.HI FH.AR FH.C FH.W13
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI Jd)
open FH.C86Q.Wire (Call Zc le2)
open FH.C86Q.Final (ForAll NeedExactU)
open FH.W14 (coupA)

/-- **INPUT** (group W14). `JetExact` for the windows of one channel, at every call site and every cell -/
def NeedJet [FHGR.U.Item3] {D : Local} (rk : FHG.RankRule) (b : SBas D) (cst : CstF) (hor : Bool) : Prop :=
  ∀ c₀ Cβ : ℝ, 0 < c₀ → c₀ < Cβ → ∀ A : ℝ, 0 ≤ A →
    ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∃ t : Thr,
      ∀ q : Par, ∃ L1 : ℕ, ∀ ε, Par.Ok F t { q with ε := ε } →
        ∀ (L : ℕ) [NeZero L], L1 ≤ L → ∀ (μ m : ℝ) (n : ℕ) [NeZero (2*L*n)]
          (h : Call rk b cst hor F c₀ Cβ A { q with ε := ε } L μ m n),
          ∀ k < 2*L*n, FH.W17.JetCh b ε μ (Pm' D F { q with ε := ε } μ m) hor L (2*L*n) (cq cst F q) q.R₀ (Jd F q L) (le2 h.four) k

def NeedJetU (hor : Bool) : Prop := ForAll fun I D hD cst => @NeedJet I D FH.RZ.RK (FH.RZ.bs hD) cst hor

theorem needWin_of [FHGR.U.Item3] {D : Local} (hD : D.Good) {rk : FHG.RankRule} {b : SBas D} {cst : CstF} {hor : Bool}
    (H : NeedJet rk b cst hor) : NeedWin rk b cst hor := by
  intro c₀ Cβ hc hcC A hA
  refine ⟨max 2 (FH.W17.MX D), le_max_left _ _, fun F hF hτ => ?_⟩
  obtain ⟨t, H⟩ := H c₀ Cβ hc hcC A hA F hF hτ
  refine ⟨t, fun q => ?_⟩
  obtain ⟨L1, H⟩ := H q
  refine ⟨L1, fun ε ok L _ hL μ m n _ h z r k hk => ?_⟩
  have e1 : (Nn L ^ 40)⁻¹ ≤ 1 := by
    have l1 : (1:ℝ) ≤ L := by exact_mod_cast NeZero.one_le
    have : (1:ℝ) ≤ Nn L := by unfold Nn; nlinarith
    exact inv_le_one_of_one_le₀ (one_le_pow₀ this)
  have ej : D.τ * ((2*L*n : ℕ) : ℝ) = D.τ * (2*L*n) := by push_cast; ring
  exact ⟨_, FH.W17.jwin hD (le2 h.four) hk z (H ε ok L hL μ m n h k hk),
    FH.W17.XR_bounds hD (le2 h.four) z (by rw [ej]; exact r.trans e1) (le_max_right _ _)⟩

/-- **`NeedWinU` from `JetExact` for the windows** -/
theorem needWinU_of (hor : Bool) (H : NeedJetU hor) : NeedWinU hor := by
  obtain ⟨Cf, H⟩ := H
  refine ⟨Cf, fun T D hD cst S K ru => ?_⟩
  letI := FH.R5.item3 T
  exact needWin_of hD (H T D hD cst S K ru)

/-- **INPUT.** The two statements of FH.W14_Final for R₀ above a threshold which depends on D, c, A only -/
def JetOpen (D : Local) : Prop := ∀ c : Cst, c.Ok → ∀ A : ℝ, 0 ≤ A → ∃ R₁ : ℝ,
  (∀ R₀, R₁ ≤ R₀ → FH.W14.Final.StageP D c R₀) ∧ FH.W14.Final.IndepP D c A R₁

/-- the constant of (C2) at the call sites -/
theorem cn_call [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {Cf : ℝ → ℝ} {t1 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1)
    {F : Fix3} (hF : Adm3 F) (hτ : F.X.P₀.τ = D.τ) : ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ (μ m : ℝ) (L : ℕ), 1 ≤ L →
      InI (CY.source b cst) F q L μ → FHG.Sub (CY.source b cst) q.ε μ m → R6.cC2 (Pm' D F q μ m) ≤ (cq cst F q).Cn := by
  obtain ⟨e1, e0, H⟩ := CY.cheap (b := b) (cst := cst) hD hF hτ
  obtain ⟨Cv, -, h1⟩ := h1
  obtain ⟨C4, -, h1⟩ := h1 F hF hτ
  refine ⟨(t1 F).sup ⟨0, fun _ _ _ _ => 0, e1, e0⟩, fun q ok μ m L hL hi hs => ?_⟩
  exact (H ok ok.right.e.2.2.2 μ m L (by exact_mod_cast hL) hi hs).trans (h1 q ok.left).2

set_option maxHeartbeats 2000000 in
theorem needJet_of [FHGR.U.Item3] {D : Local} (hD : D.Good) (H : JetOpen D) {rk : FHG.RankRule} {b : SBas D} {cst : CstF} {hor : Bool}
    {Cf : ℝ → ℝ} {t1 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1) : NeedJet rk b cst hor := by
  intro c₀ Cβ hc hcC A hA F hF hτ
  let R : Cst → ℝ := fun c => if hc : c.Ok then (H c hc A hA).choose else 0
  obtain ⟨tn, hn⟩ := cn_call hD (b := b) h1 hF hτ
  refine ⟨tn.sup ⟨0, fun a l r e => R (cst F a l r e), 1, one_pos⟩, fun q => ⟨0, fun ε ok L _ _ μ m n _ h k hk => ?_⟩⟩
  have hC := hn _ ok.left μ m L NeZero.one_le h.ini h.sub
  have hc : (cq cst F q).Ok := h.cstOk
  have r : R (cq cst F q) ≤ q.R₀ := ok.right.R.2
  simp only [R, dif_pos hc] at r
  obtain ⟨j0, j1⟩ := (H _ hc A hA).choose_spec
  intro nn x δ hx ch S _ w hw
  have h2 := le2 h.four
  have ph : FH.W14.Final.Phase b ε hor L (fun s a i => FH.W17.ro3 b ε hor L h2 s a (ch,i)) (fun s v i => FH.W17.ve3 b ε hor L h2 s v (ch,i)) := by
    obtain ⟨ζ, p1, p2⟩ := FH.W14.Final.phase3 (b := b) (ε := ε) (hor := hor) h2
    exact ⟨fun i => ζ (ch,i), fun s a i => p1 s a (ch,i), fun s v i => p2 s v (ch,i)⟩
  have np : FH.W16.NoPin b ε hor L (fun s v i => FH.W17.ve3 b ε hor L h2 s v (ch,i)) := fun s v i hv =>
    FH.Q9.noPin h.four h2 s v (ch,i) hv
  have mu : |(Pm' D F { q with ε := ε } μ m).μ| ≤ 1 := h.mu
  exact FH.W14.Final.jexact (P := Pm' D F { q with ε := ε } μ m) (μ := μ) (hor := hor) (j0 _ r) j1 r
    (FH.W17.data_win (P := Pm' D F { q with ε := ε } μ m) hD ok.left.e.1 h.even h.four hτ rfl h2 ch hx hk) mu hC
    (FH.W14.Final.noPin_cut np _) (ph.cut _) h.early S w hw

theorem needJetU_of (hor : Bool) (H : ∀ D : Local, D.Good → JetOpen D) : NeedJetU hor :=
  ⟨fun _ => 0, fun T D hD cst S K ru => by
    letI := FH.R5.item3 T
    obtain ⟨t, h1, -⟩ := S.cb
    exact needJet_of hD (H D hD) h1⟩

/-- the chain -/
theorem needExactU_of_jet (hor : Bool) (H : ∀ D : Local, D.Good → JetOpen D) : NeedExactU hor :=
  needExactU_of hor (needWinU_of hor (needJetU_of hor H))

/-- the sign needs Hermitian directions: for F = [[0,1],[-1,0]] and Y = 0 the kernel Tr F² is negative -/
theorem sign_test : ((!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0,1;-1,0]).trace = -2 := by
  simp [Matrix.trace, Fin.sum_univ_two]; norm_num
#print axioms needWinU_of
#print axioms cn_call
#print axioms needJetU_of
#print axioms needExactU_of_jet
end FH.RQ
