/-
C86Q_TAll. `FH.RZ.NeedH13` from the three open inputs of FH/C86Q_Final.lean.

  inputs_of    `Q84.InputsA` from NeedH9, NeedExact, NeedField
  needH13_of   **exactly `FH.RZ.NeedH13`** from NeedH9U, NeedExactU, NeedFieldU

CONDITIONAL on these three propositions, which are open here. `lcb` is used
as TestBridge only (`RZ.Known.lcb`).
-/
import FH.C86Q_Final
import FH.C86Q_WireCall
import FH.C86Q_TLaw

open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
noncomputable section
namespace FH.C86Q.Final
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P FH.C86P.Physical
open FH.CN (CstLC)
open FH.C86Q.Wire (Call Zc le2 H9T RestT Sums rkA call_of)
open FH.W14 (coupA)
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI Jd)

/-- the threshold of `TT.law_T` as a function of the constants -/
def domR (D : Local) (hD : D.Good) (A : ℝ) (hA : 0 ≤ A) (c : Cst) : ℝ :=
  if hc : c.Ok then (TT.law_T hD c hc A hA).choose else 1

/-- δ, made total: 0 where the constants are not admissible -/
def dl (c : Cst) (e R₀ : ℝ) : ℝ := if c.Ok then max 0 (small c e R₀) else 0

theorem dl_nn (c : Cst) (e R₀ : ℝ) : 0 ≤ dl c e R₀ := by
  unfold dl; split
  · exact le_max_left _ _
  · exact le_rfl

theorem dl_lim (c : Cst) {e : ℝ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun R₀ => dl c (e R₀) R₀) atTop (𝓝 0) := by
  by_cases hc : c.Ok
  · simp only [dl, if_pos hc]
    simpa using (tendsto_const_nhds (x := (0:ℝ))).max (small_lim hc he)
  · simp only [dl, if_neg hc]
    exact tendsto_const_nhds

theorem dl_eq {c : Cst} (hc : c.Ok) {e R₀ : ℝ} (h : 1 ≤ R₀) : dl c e R₀ = small c e R₀ := by
  rw [dl, if_pos hc, max_eq_right (small_nn hc h)]

theorem eta_half {L : ℕ} (h : 4 ≤ L) : (Nn L ^ 40)⁻¹ ≤ 1/2 := by
  have h' : (4:ℝ) ≤ L := by exact_mod_cast h
  have h2 : (2:ℝ) ≤ Nn L := by unfold Nn; nlinarith
  have h3 : (2:ℝ) ≤ Nn L ^ 40 := h2.trans (le_self_pow₀ (by linarith) (by norm_num))
  rw [one_div]
  exact inv_anti₀ (by norm_num) h3

variable [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {t1 : Fix3 → Thr} {hor : Bool}

set_option maxHeartbeats 2000000 in
theorem inputs_of (hD : D.Good) (h1 : CstB6 R6.CN.C40 D cst t1) (hLC : CstLC D cst t1)
    (l : ∃ t, FH.RiskH.NP.SimplePath.TestBridge D b cst rkA t) (h0 : FHGR.U.W.LC0S rkA (CY.source b cst))
    (n9 : NeedH9 rkA b cst hor) (nx : NeedExact rkA b cst hor) (nf : NeedField hD rkA b cst hor) :
    FH.Q84.InputsA rkA D hD (FH.P.modelP D (R6.prefB D b cst)) := by
  intro c₀ Cβ hc hcC
  have hA : 0 ≤ h0.choose + 1 := by linarith [h0.choose_spec.1]
  obtain ⟨M,M2,nx⟩ := nx c₀ Cβ hc hcC _ hA
  have M0 : 0 ≤ M := by linarith
  refine ⟨M, M0, fun F hF hτ => ?_⟩
  obtain ⟨Cs,e,t9,Cs0,he,n9⟩ := n9 c₀ Cβ hc hcC _ hA F hF hτ
  obtain ⟨tx,nx⟩ := nx F hF hτ
  obtain ⟨r,tf,hr,nf⟩ := nf c₀ Cβ hc hcC _ hA M M0 M2 F hF hτ Cs e Cs0 he
  obtain ⟨tc,hcall⟩ := call_of (b := b) hD h1 hLC l h0 hF hτ hor c₀ Cβ
  let tl : Thr := ⟨0, fun a l r e => domR D hD (h0.choose+1) hA (cst F a l r e), 1, zero_lt_one⟩
  refine ⟨r, fun a l r e' R₀ => dl (cst F a l r e') (e a l r e' R₀) R₀, ((t9.sup tx).sup (tf.sup tc)).sup tl,
    fun a l r e' => dl_lim _ (he a l r e'), fun a l r e' R₀ => dl_nn _ _ _, fun q => ?_⟩
  obtain ⟨L9,n9⟩ := n9 q
  obtain ⟨Lx,nx⟩ := nx q
  obtain ⟨Lf,nf⟩ := nf q
  obtain ⟨Lc,hcall⟩ := hcall q
  refine ⟨max (max L9 Lx) (max Lf Lc), fun ε ok L nz ev hL μ hS β hβ hw => ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨m,n,nJ,hβ',C⟩ := hcall ε ok.left.right.right L ev hL.2.2 μ hS β hβ hw
  subst hβ'
  have X := nx ε ok.left.left.right L hL.1.2 μ m n C
  have H := n9 ε ok.left.left.left L hL.1.1 μ m n C
  have R : RestT b ε (Pm' D F { q with ε := ε } μ m) hor L (2*L*n) (cq cst F q) q.R₀ (Jd F q L)
      (coupA b ε hor L (le2 C.four)) (le2 C.four) (Cs q.Df q.Λ q.r₀ q.ε₀) (e q.Df q.Λ q.r₀ q.ε₀ q.R₀) M
      (Nn L ^ 40)⁻¹ := ⟨FH.W14.coupA_local b ε hor L _, H, X.exact_, le_rfl⟩
  have hc' : (cq cst F q).Ok := C.cstOk
  have hR : (TT.law_T hD (cq cst F q) hc' _ hA).choose ≤ q.R₀ := by
    have a : domR D hD (h0.choose+1) hA (cq cst F q) ≤ q.R₀ := ok.right.R.2
    unfold domR at a
    rwa [dif_pos hc'] at a
  have hsp := (TT.law_T hD (cq cst F q) hc' _ hA).choose_spec
  have hR1 : 1 ≤ q.R₀ := hsp.1.trans hR
  have ht : 0 ≤ (Pm' D F { q with ε := ε } μ m).τ := by
    have : (Pm' D F { q with ε := ε } μ m).τ = D.τ := by first | rfl | exact hτ
    rw [this]; exact hD.τpos.le
  obtain ⟨r1,r2,r3⟩ := hr q.Df q.Λ q.r₀ q.ε₀
  have law := hsp.2 q.R₀ hR ε b _ hor L (2*L*n) ok.right.e.1 (sigma_fix hF.ok { q with ε := ε } μ m) ht
    C.even C.four (Jd F q L) C.stage C.early _ (le2 C.four) _ _ M _ M2 R (D.τ * (2*L*n)) μ (by push_cast; ring)
    (r q.Df q.Λ q.r₀ q.ε₀) r1 r2 r3
  have hν : (cq cst F q).ν = F.νt := C.rate
  rw [hν] at law
  obtain ⟨f,hf,ι,evs,sums,hfd⟩ := nf ε ok.left.right.left L hL.2.1 μ m n C R law
  have law := law f hf sums
  have rt := abs_le.mp X.ratio
  have eh := eta_half C.four
  let B : FH.J86.Book L (2*L*n) (Lab' b ε (Pm' D F { q with ε := ε } μ m) hor L (2*L*n) (cq cst F q) q.R₀ (Jd F q L)) := book f hf
  let U : FH.J86.E.Shifts (2*L*n) := FH.J86.E.nearby (2*L*n)
  refine ⟨pathA b cst hor F { q with ε := ε } L μ m n (le2 C.four), _, ι, lab_countable, B, U, evs, (Nn L ^ 40)⁻¹,
    pf (D.τ * (2*L*n)) (two (Hmu D L ε μ)) / Zc b cst hor F { q with ε := ε } L μ m n, by linarith [rt.1], by linarith [rt.2], ?_, hfd⟩
  beta_reduce
  rw [show dl (cst F q.Df q.Λ q.r₀ q.ε₀) (e q.Df q.Λ q.r₀ q.ε₀ q.R₀) q.R₀ = small (cq cst F q) (e q.Df q.Λ q.r₀ q.ε₀ q.R₀) q.R₀
    from dl_eq hc' hR1]
  exact law

#print axioms inputs_of

omit [FHGR.U.Item3] in
/-- **`FH.RZ.NeedH13` from the three open inputs.** -/
theorem needH13_of (hor : Bool) (n9 : NeedH9U hor) (nx : NeedExactU hor) (nf : NeedFieldU hor) : FH.RZ.NeedH13 := by
  obtain ⟨C1,n9⟩ := n9
  obtain ⟨C2,nx⟩ := nx
  obtain ⟨C3,nf⟩ := nf
  refine ⟨fun x => max (max (C1 x) (C2 x)) (max (C3 x) (R6.CN.C40 x)), fun T D hD cst S K ru => ?_⟩
  have S1 := n9 T D hD cst (S.mono fun _ => (le_max_left _ _).trans (le_max_left _ _)) K ru
  have S2 := nx T D hD cst (S.mono fun _ => (le_max_right _ _).trans (le_max_left _ _)) K ru
  have S3 := nf T D hD cst (S.mono fun _ => (le_max_left _ _).trans (le_max_right _ _)) K ru
  obtain ⟨t,h1,h2⟩ := (S.mono (Cf := R6.CN.C40) fun _ => (le_max_right _ _).trans (le_max_right _ _)).cb
  letI := FH.R5.item3 T
  have q1 := (FH.P.modelP_cond hD (R6.prefB D (FH.RZ.bs hD) cst) (FH.HX.Pm.G_1_modelP hD _) FH.HX.Pm.G_4_proof).1
  have h0 : FHGR.U.W.LC0S rkA (CY.source (FH.RZ.bs hD) cst) := FHGR.U.W.field_lc0 K.bc q1
  exact FH.Q84.h13_of_inputsA hD (inputs_of hD h1 h2 K.lcb h0 S1 S2 S3)

#print axioms needH13_of
end FH.C86Q.Final
