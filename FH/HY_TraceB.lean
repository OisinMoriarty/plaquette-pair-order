/-
FH.HY_TraceB: **the exact trace at the imaginary skew field**: `Zrep(0, F0B)(ih) = Tr exp(-β(Y - h J_j))`, `β = τJ`, `|h| < 1/8` (`trace_ih`). The representation is proved in FH.PE at real fields; both sides are holomorphic in the skew field
(FH.HY_Trace, `E_hol`), so the identity theorem applies. No axioms, no `sorry`.
-/
import FH.HY_Trace
import FH.HX_XK
import FH.HX_TL
import FH.HX_XF
import FH.PE_PmC
import FH.P_Tie
open Matrix FH.HI FH.HR FH.HX FH.HX.Pe FH.P
open FH.HX.Pm (E gexp_exp)
open FH.C (Fld PM Pot Fam Zrep)
open FH.PA (SBas)
open FH.PB (F0B)
open FH.R6 (pmC famC)
open scoped ComplexConjugate Kronecker
set_option linter.all false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.HY
/-! ## the trace side -/
section ex
variable {n : Type} [Fintype n] [DecidableEq n]
attribute [-instance] instTopologicalSpaceMatrix
attribute [local instance] FH.AR.nrg FH.AR.nal FH.AR.nalR FH.AR.cpl
theorem E_hol (A B : Matrix n n ℂ) : Differentiable ℂ fun s : ℂ => (E (A + s • B)).trace := by
  have h1 : Differentiable ℂ fun s : ℂ => A + s • B := (differentiable_id.smul_const B).const_add A
  have h2 : Differentiable ℂ fun X : Matrix n n ℂ => NormedSpace.exp ℂ X := fun X => (NormedSpace.exp_analytic (𝕂 := ℂ) X).differentiableAt
  have h3 := h2.comp h1
  let tr : Matrix n n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap n ℂ ℂ)
  have e : (fun s : ℂ => (E (A + s • B)).trace) = fun s => tr (NormedSpace.exp ℂ (A + s • B)) := funext fun s => by
    unfold FH.HX.Pm.E; rw [NormedSpace.exp_eq_exp ℝ ℂ]; rfl
  rw [e]
  exact tr.differentiable.comp h3
end ex
/-- the field with only the skew component -/
def ys (s : ℝ) (hor : Bool) : FHG.Fld := { b1 := 0, b2 := 0, v := 0, s := s, hor := hor }
lemma ys_cx (s : ℝ) (hor : Bool) : FH.W.cx (ys s hor) = e3 s := by funext i; fin_cases i <;> simp [FH.W.cx, ys, e3]
theorem KP_tor (D : Local) (ε μ s : ℝ) (hor : Bool) (n : ℕ) (h2 : 2 ≤ n + 1) : FH.P.KP D ε μ (FHG.tor (n + 1)) (ys s hor) 0 = -(Hmu D (n + 1) ε μ) := by
  have h : FH.P.HP D ε (FHG.tor (n + 1)) (ys s hor) = Hhat D (n + 1) ε := by
    rw [← HP_tor D ε n h2]; unfold FH.P.HP
    have : tiltB (FHG.tor (n + 1)) (ys s hor) = tiltB (FHG.tor (n + 1)) FHG.Fld.zero := rfl
    rw [this]
  have q : QS (FHG.tor (n + 1)).V = Qop (n + 1) := QS_tor (n + 1)
  have v : (ys s hor).v = 0 := rfl
  unfold FH.P.KP
  rw [h, q, v, zero_div, add_zero, Complex.ofReal_zero, zero_smul, add_zero]
  unfold Hmu; exact (by intro a b; rw [neg_sub]; exact neg_add_eq_sub a b : ∀ a b : FOp (n + 1), -a + b = -(a - b)) _ _
theorem SkP_tor (D : Local) (s : ℝ) (j : Bool) (n : ℕ) (h2 : 2 ≤ n + 1) : SkP D (FHG.tor (n + 1)) (ys s (!j)) = Complex.I • Jj (L := n + 1) D.bF j := by
  have bx : bax (ys s (!j)) = 0 := by unfold bax ys; split_ifs <;> rfl
  have hr : (ys s (!j)).hor = !j := rfl
  unfold SkP; rw [bx, hr, neg_zero, Real.exp_zero, Complex.ofReal_one]
  simp only [one_smul]
  rw [← Equiv.sum_comp (lkB (n + 1) h2)]
  have t : ∀ e : Link (n + 1), (if (lkB (n + 1) h2 e).1.2 = !j then Cxy D (bsn (lkB (n + 1) h2 e)) (bfs (lkB (n + 1) h2 e)) - (Cxy D (bsn (lkB (n + 1) h2 e)) (bfs (lkB (n + 1) h2 e)))ᴴ else 0) = if e.2 = j then Complex.I • Je D.bF e else 0 := fun e => by
    have e2 : (lkB (n + 1) h2 e).1.2 = !e.2 := rfl
    rw [e2, lkB_sn, lkB_fs]
    by_cases h : e.2 = j
    · rw [if_pos (by rw [h]), if_pos h]
      show Cxy D (S := HI.Site (n + 1)) e.snd e.fst - (Cxy D (S := HI.Site (n + 1)) e.snd e.fst)ᴴ = _
      unfold Cxy Je
      have c : ∀ X Y : FOp (n + 1), l1 X * l2 Y = l2 Y * l1 X := fun X Y => by unfold l1 l2; rw [← mul_kronecker_mul, ← mul_kronecker_mul]; simp
      have s1 : ∀ X : FOp (n + 1), (l1 X)ᴴ = l1 Xᴴ := fun X => by unfold l1; rw [conjTranspose_kronecker, conjTranspose_one]
      have s2 : ∀ X : FOp (n + 1), (l2 X)ᴴ = l2 Xᴴ := fun X => by unfold l2; rw [conjTranspose_kronecker, conjTranspose_one]
      rw [smul_smul, Complex.I_mul_I]
      simp only [conjTranspose_add, conjTranspose_mul, s1, s2, conjTranspose_conjTranspose, c]
      module
    · rw [if_neg (by simpa using h), if_neg h]
  rw [Finset.sum_congr rfl fun e _ => t e, Fintype.sum_prod_type]
  unfold Jj; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ j fun k => Complex.I • Je D.bF (x, k), if_pos (Finset.mem_univ _)]
set_option maxHeartbeats 1600000 in
/-- **the representation (C5) of `Z(ih)`** -/
theorem trace_ih {D : Local} (hD : D.Good) (b : SBas D) {ε : ℝ} (hε : 0 < ε) (P : Params) (hP : P.τ = D.τ) (hμ : |P.μ| ≤ 1) (j : Bool) (L J : ℕ) [NeZero L] [NeZero J] (ev : Even L) (h4 : 4 ≤ L) {κ : ℝ} (hκ : 0 ≤ κ) {h : ℝ} (hh : |h| < 1 / 8) :
    Zrep (Pot.zero (pmC L J P (!j))) (famC (F0B b ε P (!j) L J κ 0)) (e3 (Complex.I * h)) = (pf (D.τ * J) (two (Hmu D L ε P.μ) - (h:ℂ) • Jj D.bF j) : ℂ) := by
  cases L with
  | zero => omega
  | succ n =>
  have h2 : 2 ≤ n + 1 := by omega
  have τ0 := hD.τpos
  set β : ℝ := D.τ * J with hβ
  set H : FOp (n + 1) := Hmu D (n + 1) ε P.μ with hH
  set K : Matrix (Fock (n + 1) × Fock (n + 1)) (Fock (n + 1) × Fock (n + 1)) ℂ := Jj D.bF j with hK
  let T : ℂ → ℂ := fun s => (E ((β:ℂ) • two (-H) + s • ((β:ℂ) • (Complex.I • K)))).trace
  have dT : Differentiable ℂ T := E_hol _ _
  let G : ℂ → ℂ := fun s => (T s + conj (T (conj s))) / 2
  have dc : Differentiable ℂ fun s => conj (T (conj s)) := fun w => by
    have d := (dT (conj w)).hasDerivAt
    have t := hasDerivAt_iff_tendsto_slope.1 d
    have inj : Filter.Tendsto (starRingEnd ℂ) (nhdsWithin w {w}ᶜ) (nhdsWithin (starRingEnd ℂ w) {starRingEnd ℂ w}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((Complex.continuous_conj.tendsto w).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact fun e => hz (star_injective e)
    have t2 := (Complex.continuous_conj.tendsto _).comp (t.comp inj)
    exact (hasDerivAt_iff_tendsto_slope.2 (t2.congr fun z => by simp [slope_def_field]) : HasDerivAt (fun s => conj (T (conj s))) _ w).differentiableAt
  have dG : Differentiable ℂ G := (dT.add dc).div_const 2
  have re : ∀ x : ℝ, |x| < 1 / 8 → Zrep (Pot.zero (pmC (n + 1) J P (!j))) (famC (F0B b ε P (!j) (n + 1) J κ 0)) (e3 x) = G x := fun x hx => by
    have k := FH.PE.exact_allC (κ := κ) b ε P (!j) (n + 1) J hD hε ev h4 hP le_rfl (y := ys x (!j)) rfl (by show |x| ≤ 1 / 2; linarith)
    rw [ys_cx] at k; rw [k]
    have z : FH.P.ZexP D ε P.μ P.ν (n + 1) J (ys x (!j)) 0 = (T x).re := by
      unfold ZexP
      rw [KP_tor D ε P.μ x (!j) n h2, SkP_tor D x j n h2]
      have v : (ys x (!j)).v = 0 := rfl
      have s : (ys x (!j)).s = x := rfl
      rw [v, s, zero_mul, zero_mul, neg_zero, Real.exp_zero, one_mul]
      congr 2
      show E ((β:ℂ) • (two (-H) + (x:ℂ) • Complex.I • K)) = E _
      rw [smul_add, smul_comm (β:ℂ) (x:ℂ)]
    rw [z]
    show (((T x).re : ℝ) : ℂ) = (T x + conj (T (conj (x:ℂ)))) / 2
    rw [Complex.conj_ofReal, Complex.add_conj]; push_cast; ring
  have key := idR (by norm_num : (0:ℝ) < 1 / 8) (Zrep_hol (d := n + 1) (J := J) b ε P (!j) τ0 (g_pos hD).le (hP ▸ τ0.le) hμ hκ le_rfl zero_le_one) dG.differentiableOn re
    (show Complex.I * h ∈ Metric.ball (0:ℂ) (1 / 8) by rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]; exact hh)
  refine key.trans ?_
  have hJ : Herm K := Jj_herm _ j
  have hHh : Herm H := Hmu_herm D (n + 1) ε P.μ
  have hY : ∀ x : ℝ, Herm (two H - (x:ℂ) • K) := fun x => by
    have t2 : Herm (two H) := by
      unfold Herm two l1 l2; rw [conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, hHh]
    unfold Herm at *; rw [conjTranspose_sub, conjTranspose_smul, t2, hJ, Complex.star_def, Complex.conj_ofReal]
  have tI : ∀ x : ℝ, T (Complex.I * x) = (pf β (two H - ((-x : ℝ):ℂ) • K) : ℂ) := fun x => by
    rw [← trace_gexp (hY (-x)), gexp_exp (hY (-x))]
    show (E _).trace = _
    congr 2
    have tn : two (-H) = -two H := by unfold two l1 l2; ext a b; simp [Matrix.kroneckerMap_apply]; ring
    have bs : ∀ X : Matrix (Fock (n + 1) × Fock (n + 1)) (Fock (n + 1) × Fock (n + 1)) ℂ, (-β) • X = ((-β : ℝ) : ℂ) • X := fun X => by ext a b; simp
    rw [bs, tn, smul_smul, smul_smul]
    try rw [← mul_assoc]
    have : Complex.I * x * β * Complex.I = -(x * β) := by linear_combination (x * β : ℂ) * Complex.I_mul_I
    rw [this]; push_cast; module
  have pe := pf_even (N := Qop (n + 1)) (q := fun s => qtot (n + 1) s) rfl hHh ((Hmu_cons hD (n + 1) ε P.μ).commQ (n + 1)).symm (b := D.bF) (sysF hD (L := n + 1) ε P.μ).Nb j hJ h β
  have cI : conj (Complex.I * h) = Complex.I * ((-h : ℝ) : ℂ) := by rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
  show (T (Complex.I * h) + conj (T (conj (Complex.I * h)))) / 2 = _
  rw [cI, tI, tI, neg_neg, Complex.conj_ofReal, pe]; ring
end FH.HY
#print axioms FH.HY.trace_ih
