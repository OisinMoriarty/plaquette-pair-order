/-
FH.P_Sym: symmetries of the one-layer generator `KP` with tilts, pins and vertical field: transposition reverses the tilt, translations leave it, the inversion of the torus reverses the tilt.
Consequences for `modelP D pref`, for every prefix:
* `modelP_trans : Trans13` (every plaquette `D`, every `q, d, J`);
* `ZexP_sq`: at `s = 0` the trace is `e^{-vνV}` times the square of the real one-layer trace; `modelP_ExactLink : ExactLink`;
* `mean_eq`: `Tr T b_x` does not depend on `x`, and `Tr T b_x† = Tr T b_x`. No axioms, no `sorry`.
-/
import FH.P_Tie
import FH.GR_13

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.P
open FH.HI FH.HR FH.HX

/-- the field with the horizontal tilt reversed -/
def fneg (y : FHG.Fld) : FHG.Fld := ⟨-y.b1, -y.b2, y.v, y.s, y.hor⟩
section one
variable (D : Local) (ε μ : ℝ) (s : FHG.Shape) (y : FHG.Fld) (g : ℝ)
lemma tiltB_neg : tiltB s (fneg y) = -tiltB s y := by funext e; show (if e.1.2 = true then -y.b1 else -y.b2) = -(if e.1.2 = true then y.b1 else y.b2); split_ifs <;> rfl
lemma KP_star : (KP D ε μ s y g)ᴴ = KP D ε μ s (fneg y) g := by
  unfold KP HP; rw [tiltB_neg, conjTranspose_add, conjTranspose_add, conjTranspose_neg, gH_star, conjTranspose_smul, conjTranspose_smul, QS_star, conjTranspose_sum]
  simp only [conjTranspose_add, conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal]
  congr 2; exact Finset.sum_congr rfl fun x _ => add_comm _ _
lemma KP_RM : RM (KP D ε μ s y g) := ((RM_neg (gH_RM ε)).add (RM.rs _ QS_RM)).add (RM.rs _ (RM.sm _ fun x _ => (bF_RM D x).add (bF_RM D x).st))
/-- `e^{t K}` of one layer -/
def TP (t : ℝ) : Matrix (s.V → Loc) (s.V → Loc) ℂ := E ((t:ℂ) • KP D ε μ s y g)
lemma TP_star (t : ℝ) : (TP D ε μ s y g t)ᴴ = TP D ε μ s (fneg y) g t := by
  unfold TP; rw [E_star, conjTranspose_smul, KP_star]; simp only [Complex.star_def, Complex.conj_ofReal]
lemma TP_RM (t : ℝ) : RM (TP D ε μ s y g t) := RM.expE (RM.rs _ (KP_RM D ε μ s y g))
lemma RM_tr {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (h : RM A) : A.trace = ((A.trace.re : ℝ) : ℂ) := by
  refine (Complex.conj_eq_iff_re.mp ?_).symm
  unfold Matrix.trace; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => h i i
/-- the real one-layer trace -/
def z1 (t : ℝ) : ℝ := (TP D ε μ s y g t).trace.re
lemma two_smul' {n : Type} [Fintype n] [DecidableEq n] (c : ℂ) (A : Matrix n n ℂ) : c • two A = two (c • A) := by
  unfold two l1 l2; rw [smul_add, smul_kronecker, kronecker_smul]
end one
/-- **at `s = 0` the doubled trace is a square** ("the trace is the product of two one-layer traces", l. 2828) -/
theorem ZexP_sq (D : Local) (ε μ ν : ℝ) (d J : ℕ) (y : FHG.Fld) (g : ℝ) (h : y.s = 0) :
    ZexP D ε μ ν d J y g = Real.exp (-(y.v * ν * FHG.tvol d J)) * z1 D ε μ (FHG.tor d) y g (D.τ * J) ^ 2 := by
  unfold ZexP; congr 1
  rw [h, Complex.ofReal_zero, zero_smul, add_zero, two_smul', E_two, trace_kronecker]
  have := RM_tr (TP_RM D ε μ (FHG.tor d) y g (D.τ * J))
  change ((TP D ε μ (FHG.tor d) y g (D.τ * J)).trace * (TP D ε μ (FHG.tor d) y g (D.τ * J)).trace).re = z1 D ε μ (FHG.tor d) y g (D.τ * J) ^ 2
  rw [this, ← Complex.ofReal_mul, Complex.ofReal_re, pow_two]; unfold z1; rfl
/-- **field `core.trans`** -/
theorem modelP_trans (D : Local) (pref) : FHGR.Trans13 (modelP D pref) := fun q μ m d J b1 b2 hor g => by
  have e : z1 D q.ε μ (FHG.tor d) ⟨-b1, -b2, 0, 0, hor⟩ g (D.τ * J) = z1 D q.ε μ (FHG.tor d) ⟨b1, b2, 0, 0, hor⟩ g (D.τ * J) := by
    have h := TP_star D q.ε μ (FHG.tor d) ⟨b1, b2, 0, 0, hor⟩ g (D.τ * J)
    have h' := congrArg (fun A => A.trace.re) h
    simp only [trace_conjTranspose] at h'
    exact h'.symm.trans (Complex.conj_re _)
  have k : ZexP D q.ε μ (2 * m) d J ⟨-b1, -b2, 0, 0, hor⟩ g = ZexP D q.ε μ (2 * m) d J ⟨b1, b2, 0, 0, hor⟩ g :=
    (ZexP_sq D q.ε μ (2 * m) d J ⟨-b1, -b2, 0, 0, hor⟩ g rfl).trans ((congrArg (fun x => Real.exp (-(0 * (2 * m) * FHG.tvol d J)) * x ^ 2) e).trans (ZexP_sq D q.ε μ (2 * m) d J ⟨b1, b2, 0, 0, hor⟩ g rfl).symm)
  exact congrArg (fun x => Real.log x / FHG.tvol d J) k
/-- the matrix `K` of the layer is `-KP` -/
lemma layP_K (D : Local) (ε μ v g : ℝ) (s : FHG.Shape) : cx ((layP D ε s).K (μ + v / D.τ) 0 g) = -KP D ε μ s { v := v } g := by
  have e : (layP D ε s).K (μ + v / D.τ) 0 g = rpt (HP D ε s FHG.Fld.zero) - (μ + v / D.τ) • rpt (QS s.V) - (0:ℝ) • rpt (spS s.V) - g • ∑ x : s.V, (rpt (D.bF x) + (rpt (D.bF x))ᵀ) := rfl
  rw [e, cx_sub, cx_sub, cx_sub, cx_smul, cx_smul, cx_smul, cx_sum]
  simp only [cx_add, cx_T, cx_rpt (bF_RM D _)]
  rw [cx_rpt QS_RM, show cx (rpt (HP D ε s FHG.Fld.zero)) = HP D ε s FHG.Fld.zero from cx_rpt (gH_RM ε), Complex.ofReal_zero, zero_smul, sub_zero]
  have t : HP D ε s { v := v } = HP D ε s FHG.Fld.zero := by unfold HP; congr 1
  unfold KP; rw [t, neg_add, neg_add, neg_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]
lemma layP_trE (D : Local) (ε μ v g β : ℝ) (s : FHG.Shape) : FHG.trE β ((layP D ε s).K (μ + v / D.τ) 0 g) = z1 D ε μ s { v := v } g β := by
  have h : ((FHG.trE β ((layP D ε s).K (μ + v / D.τ) 0 g) : ℝ) : ℂ) = (TP D ε μ s { v := v } g β).trace := by
    unfold FHG.trE; rw [← cx_tr, E_cx, cx_smul, layP_K]; unfold TP; congr 2; push_cast; rw [neg_smul_neg]
  unfold z1; rw [← h, Complex.ofReal_re]
/-- **`ExactLink`** (assumed nowhere in X_All; the text's "the trace is the square", with slope `μ + v/τ` and `β = τJ`) -/
theorem modelP_ExactLink (D : Local) (pref) : FHG.ExactLink (modelP D pref) := fun ε μ ν d J v g _ _ _ _ => by
  show ZexP D ε μ ν d J { v := v } g = Real.exp (-(v * ν * FHG.tvol d J)) * FHG.trE (D.τ * J) ((layP D ε (FHG.tor d)).K (μ + v / D.τ) 0 g) ^ 2
  rw [ZexP_sq _ _ _ _ _ _ _ _ rfl, layP_trE]

/-! ## translations and the inversion -/
section aut
variable (L : ℕ) [NeZero L] (h2 : 2 ≤ L)
def trS (a : HI.Site L) : (FHG.tor L).V ≃ (FHG.tor L).V := ((vE L).symm.trans (Equiv.addRight a)).trans (vE L)
def ivS : (FHG.tor L).V ≃ (FHG.tor L).V := ((vE L).symm.trans (Equiv.neg _)).trans (vE L)
def trL (a : HI.Site L) : Link L ≃ Link L := Equiv.prodCongr (Equiv.addRight a) (Equiv.refl _)
/-- `(x,j) ↦ (-x-e_j, j)` -/
def ivL : Link L ≃ Link L where
  toFun e := (-(e.1 + e1 L e.2), e.2)
  invFun e := (-(e.1 + e1 L e.2), e.2)
  left_inv e := by apply Prod.ext <;> simp
  right_inv e := by apply Prod.ext <;> simp
lemma tilt_lk (y : FHG.Fld) (e : Link L) : tiltB (FHG.tor L) y (lkB L h2 e) = if e.2 then y.b2 else y.b1 := by
  show (if (!e.2) = true then y.b1 else y.b2) = _; cases e.2 <;> rfl
lemma aut_tr (y : FHG.Fld) (a : HI.Site L) : AutT bfs bsn (tiltB (FHG.tor L) y) (tiltB (FHG.tor L) y) (trS L a) (((lkB L h2).symm.trans (trL L a)).trans (lkB L h2)) := ⟨fun e => by
  obtain ⟨e, rfl⟩ := (lkB L h2).surjective e
  left
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, lkB_fs, lkB_sn, tilt_lk]
  refine ⟨?_, ?_, rfl⟩
  · simp only [trS, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
  · simp only [trS, Equiv.trans_apply, Equiv.symm_apply_apply]; congr 1
    show e.1 + a + e1 L e.2 = e.1 + e1 L e.2 + a; abel⟩
lemma aut_iv (y : FHG.Fld) : AutT bfs bsn (tiltB (FHG.tor L) y) (tiltB (FHG.tor L) (fneg y)) (ivS L) (((lkB L h2).symm.trans (ivL L)).trans (lkB L h2)) := ⟨fun e => by
  obtain ⟨e, rfl⟩ := (lkB L h2).surjective e
  right
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, lkB_fs, lkB_sn, tilt_lk]
  refine ⟨?_, ?_, ?_⟩
  · simp only [ivS, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
  · simp only [ivS, Equiv.trans_apply, Equiv.symm_apply_apply]; congr 1
    show -(e.1 + e1 L e.2) + e1 L e.2 = -e.1; abel
  · show (if e.2 then -y.b2 else -y.b1) = _; split_ifs <;> rfl⟩
end aut
section mean
variable {D : Local} (hD : D.Good) (ε μ : ℝ) (y : FHG.Fld) (g t : ℝ)
include hD
lemma cov_KP {s : FHG.Shape} {y' : FHG.Fld} (hv : y'.v = y.v) {p : s.V ≃ s.V} {gl : Bd s ≃ Bd s} (hg : AutT bfs bsn (tiltB s y) (tiltB s y') p gl) {U : Matrix (s.V → Loc) (s.V → Loc) ℂ} (hU : Im (ord s) p U) :
    cj U (KP D ε μ s y g) = KP D ε μ s y' g := by
  unfold KP HP
  rw [cj_add, cj_add, cj_neg, cj_smul, cj_smul, cov_gH hD hg hU, cov_QS hU, cj_sum, hv]
  simp only [cj_add, cj_star, cov_b hD hU]
  rw [Equiv.sum_comp p fun x => ((D.bF x : Matrix (s.V → Loc) (s.V → Loc) ℂ) + (D.bF x)ᴴ)]
lemma cov_TP {s : FHG.Shape} {y' : FHG.Fld} (hv : y'.v = y.v) {p : s.V ≃ s.V} {gl : Bd s ≃ Bd s} (hg : AutT bfs bsn (tiltB s y) (tiltB s y') p gl) {U : Matrix (s.V → Loc) (s.V → Loc) ℂ} (hU : Im (ord s) p U) :
    cj U (TP D ε μ s y g t) = TP D ε μ s y' g t := by unfold TP; rw [E_cj hU.u1 hU.u2, cj_smul, cov_KP hD ε μ y g hv hg hU]
lemma tr_cj {n : Type} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ} (h : Uᴴ * U = 1) (A : Matrix n n ℂ) : (cj U A).trace = A.trace := by
  unfold cj; rw [trace_mul_comm, ← mul_assoc, h, one_mul]
lemma mean_cov {s : FHG.Shape} {y' : FHG.Fld} (hv : y'.v = y.v) {p : s.V ≃ s.V} {gl : Bd s ≃ Bd s} (hg : AutT bfs bsn (tiltB s y) (tiltB s y') p gl) (x : s.V) :
    (TP D ε μ s y' g t * D.bF (p x)).trace = (TP D ε μ s y g t * D.bF x).trace := by
  obtain ⟨U, hU, -⟩ := exists_im (ord s) (ord_inj s) p
  rw [← cov_TP hD ε μ y g t hv hg hU, ← cov_b hD hU, ← cj_mul hU.u2, tr_cj hD hU.u2]
/-- `⟨b_x⟩ = ⟨b_{x'}⟩ = ⟨b_x†⟩`, real (l. 2830) -/
theorem mean_eq (L : ℕ) (h2 : 2 ≤ L) : ∃ m : ℝ, ∀ x : (FHG.tor L).V, (TP D ε μ (FHG.tor L) y g t * D.bF x).trace = m ∧ (TP D ε μ (FHG.tor L) y g t * (D.bF x)ᴴ).trace = m := by
  haveI : NeZero L := ⟨by omega⟩
  have r : ∀ x : (FHG.tor L).V, (TP D ε μ (FHG.tor L) y g t * D.bF x).trace = (((TP D ε μ (FHG.tor L) y g t * D.bF x).trace.re : ℝ) : ℂ) := fun x => RM_tr ((TP_RM _ _ _ _ _ _ _).mul (bF_RM D x))
  have a : ∀ x : (FHG.tor L).V, (TP D ε μ (FHG.tor L) y g t * D.bF x).trace = (TP D ε μ (FHG.tor L) y g t * D.bF (vE L 0)).trace := fun x => by
    have := mean_cov hD ε μ y g t rfl (aut_tr L h2 y ((vE L).symm x)) (vE L 0)
    rw [← this]; congr 3; simp [trS]
  refine ⟨(TP D ε μ (FHG.tor L) y g t * D.bF (vE L 0)).trace.re, fun x => ⟨(a x).trans (r _), ?_⟩⟩
  have b : (TP D ε μ (FHG.tor L) y g t * (D.bF x)ᴴ).trace = conj ((TP D ε μ (FHG.tor L) y g t * D.bF ((ivS L).symm x)).trace) := by
    rw [← mean_cov hD ε μ y g t (y' := fneg y) rfl (aut_iv L h2 y), Equiv.apply_symm_apply, ← TP_star, trace_mul_comm (_)ᴴ, ← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [b, a, r]; exact Complex.conj_ofReal _
end mean
end FH.P
#print axioms FH.P.modelP_trans
#print axioms FH.P.modelP_ExactLink
#print axioms FH.P.mean_eq
