/-
FH.P_Id19: **(G19) for the definite model**: `modelP_id19 : Id19 (modelP D pref)` for every good plaquette and every prefix; the constant of the Hermitian case is `4τ`.
No axioms, no `sorry`.
-/
import FH.P_Sym
import FH.GR_9

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.P
open FH.HI FH.HR FH.HX

/-- pins -/
def pinS (D : Local) (s : FHG.Shape) : Matrix (s.V → Loc) (s.V → Loc) ℂ := ∑ x : s.V, (D.bF x + (D.bF x)ᴴ)
lemma KP_g (D : Local) (ε μ : ℝ) (s : FHG.Shape) (y : FHG.Fld) (g x : ℝ) : KP D ε μ s y (g + x) = KP D ε μ s y g + x • pinS D s := by
  unfold KP; rw [show (x • pinS D s : Matrix (s.V → Loc) (s.V → Loc) ℂ) = (x:ℂ) • pinS D s from rfl]; unfold pinS; rw [Complex.ofReal_add g x, add_smul, ← add_assoc]
lemma HP_dm (D : Local) (ε : ℝ) (s : FHG.Shape) (b1 b2 v s' : ℝ) (hor : Bool) (h1 h2 : ℝ) : Dm fun x => HP D ε s ⟨b1 + x * h1, b2 + x * h2, v, s', hor⟩ := by
  unfold HP
  exact gH_dm (Θ := fun x => tiltB s ⟨b1 + x * h1, b2 + x * h2, v, s', hor⟩) (fun e => by
    show Differentiable ℝ fun x => if e.1.2 = true then b1 + x * h1 else b2 + x * h2
    split_ifs <;> fun_prop) ε
lemma z1_diff (D : Local) (ε μ : ℝ) (s : FHG.Shape) (g t : ℝ) (b1 b2 v s' : ℝ) (hor : Bool) (h1 h2 : ℝ) : Differentiable ℝ fun x => z1 D ε μ s ⟨b1 + x * h1, b2 + x * h2, v, s', hor⟩ g t := by
  unfold z1 TP KP
  refine Complex.reCLM.differentiable.comp (Dm.tr (Dm.exp (Dm.csmul _ (Dm.add (Dm.add (Dm.neg (HP_dm D ε s b1 b2 v s' hor h1 h2)) (Dm.const (((μ + v / D.τ : ℝ) : ℂ) • QS s.V))) (Dm.const _)))))
section id
variable {D : Local} (hD : D.Good) (ε μ : ℝ) (y : FHG.Fld) (g t : ℝ) {L : ℕ} (h2 : 2 ≤ L)
lemma re_der {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) : HasDerivAt (fun x => (f x).re) f'.re x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
lemma tr_sm {n : Type} [Fintype n] [DecidableEq n] {ι : Type} (s : Finset ι) (T : Matrix n n ℂ) (A : ι → Matrix n n ℂ) : (T * ∑ i ∈ s, A i).trace = ∑ i ∈ s, (T * A i).trace := by
  rw [Finset.mul_sum, trace_sum]
/-- derivative in the pin rate -/
lemma z1_g {m : ℝ} (hm : ∀ x : (FHG.tor L).V, (TP D ε μ (FHG.tor L) y g t * D.bF x).trace = m ∧ (TP D ε μ (FHG.tor L) y g t * (D.bF x)ᴴ).trace = m) :
    HasDerivAt (fun g => z1 D ε μ (FHG.tor L) y g t) (t * (2 * (L:ℝ)^2 * m)) g := by
  have h := re_der (tr_der ((t:ℂ) • KP D ε μ (FHG.tor L) y g) ((t:ℂ) • pinS D (FHG.tor L)))
  have v : (E ((t:ℂ) • KP D ε μ (FHG.tor L) y g) * ((t:ℂ) • pinS D (FHG.tor L))).trace = ((t * (2 * (L:ℝ)^2 * m) : ℝ) : ℂ) := by
    rw [mul_smul_comm, trace_smul]; unfold pinS; rw [tr_sm]
    simp only [mul_add, trace_add]
    rw [Finset.sum_congr rfl fun x _ => by rw [show (E ((t:ℂ) • KP D ε μ (FHG.tor L) y g)) = TP D ε μ (FHG.tor L) y g t from rfl, (hm x).1, (hm x).2]]
    rw [Finset.sum_const, Finset.card_univ, show Fintype.card (FHG.tor L).V = L * L by simp [FHG.tor]]
    rw [nsmul_eq_mul, smul_eq_mul]; push_cast; ring
  rw [v, Complex.ofReal_re] at h
  rw [← sub_self g] at h
  have h' := HasDerivAt.comp_sub_const g g h
  refine h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun g' => ?_)
  show z1 D ε μ (FHG.tor L) y g' t = (E ((t:ℂ) • KP D ε μ (FHG.tor L) y g + (g' - g) • ((t:ℂ) • pinS D (FHG.tor L)))).trace.re
  unfold z1 TP; congr 3
  rw [show g' = g + (g' - g) by ring, KP_g, smul_add, smul_comm (t:ℂ)]; congr 2; ring
lemma tr_C {m : ℝ} (T : Matrix ((FHG.tor L).V → Loc) ((FHG.tor L).V → Loc) ℂ) (hm : ∀ x : (FHG.tor L).V, (T * D.bF x).trace = m ∧ (T * (D.bF x)ᴴ).trace = m) (x z : (FHG.tor L).V) :
    ((T ⊗ₖ T) * Cxy D x z).trace = ((2 * m^2 : ℝ) : ℂ) ∧ ((T ⊗ₖ T) * (Cxy D x z)ᴴ).trace = ((2 * m^2 : ℝ) : ℂ) := by
  have s1 : ∀ A : Matrix ((FHG.tor L).V → Loc) ((FHG.tor L).V → Loc) ℂ, (l1 A)ᴴ = l1 Aᴴ := fun A => by unfold l1; rw [conjTranspose_kronecker, conjTranspose_one]
  have s2 : ∀ A : Matrix ((FHG.tor L).V → Loc) ((FHG.tor L).V → Loc) ℂ, (l2 A)ᴴ = l2 Aᴴ := fun A => by unfold l2; rw [conjTranspose_kronecker, conjTranspose_one]
  have k : ∀ A B : Matrix ((FHG.tor L).V → Loc) ((FHG.tor L).V → Loc) ℂ, ((T ⊗ₖ T) * (A ⊗ₖ B)).trace = (T * A).trace * (T * B).trace := fun A B => by rw [← mul_kronecker_mul, trace_kronecker]
  unfold Cxy
  refine ⟨?_, ?_⟩
  · rw [s1, s2, l1_l2, l2_l1, mul_add, trace_add, k, k, (hm x).2, (hm z).1]; push_cast; ring
  · rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose, s1, s2, l2_l1, l1_l2, mul_add, trace_add, k, k, (hm x).1, (hm z).2]; push_cast; ring
include h2
lemma card_ax (hor : Bool) : (Finset.univ.filter fun e : Bd (FHG.tor L) => e.1.2 = hor).card = L * L := by
  haveI : NeZero L := ⟨by omega⟩
  have : (Finset.univ.filter fun e : Bd (FHG.tor L) => e.1.2 = hor).card = (Finset.univ : Finset (HI.Site L)).card := by
    refine (Finset.card_bij (fun x _ => lkB L h2 (x, !hor)) (fun x _ => ?_) (fun x _ x' _ h => ?_) fun e he => ?_).symm
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; show (!(!hor)) = hor; simp
    · exact (Prod.mk.inj ((lkB L h2).injective h)).1
    · obtain ⟨⟨x, j⟩, rfl⟩ := (lkB L h2).surjective e
      refine ⟨x, Finset.mem_univ _, ?_⟩
      have : (!j) = hor := (Finset.mem_filter.mp he).2
      rw [← this]; simp
  rw [this, Finset.card_univ, Fintype.card_prod, ZMod.card]
/-- derivative in the skew field at `s = 0` -/
lemma tr_Sk {m : ℝ} (T : Matrix ((FHG.tor L).V → Loc) ((FHG.tor L).V → Loc) ℂ) (hm : ∀ x : (FHG.tor L).V, (T * D.bF x).trace = m ∧ (T * (D.bF x)ᴴ).trace = m) :
    ((T ⊗ₖ T) * SkP D (FHG.tor L) y).trace = ((4 * (L:ℝ)^2 * m^2 * Real.sinh (bax y) : ℝ) : ℂ) := by
  unfold SkP; rw [tr_sm]
  have : ∀ e : Bd (FHG.tor L), ((T ⊗ₖ T) * (if e.1.2 = y.hor then (Real.exp (bax y) : ℂ) • Cxy D (bsn e) (bfs e) - (Real.exp (-bax y) : ℂ) • (Cxy D (bsn e) (bfs e))ᴴ else 0)).trace =
      if e.1.2 = y.hor then ((4 * m^2 * Real.sinh (bax y) : ℝ) : ℂ) else 0 := fun e => by
    split_ifs
    · rw [mul_sub, trace_sub, mul_smul_comm, mul_smul_comm, trace_smul, trace_smul, (tr_C T hm _ _).1, (tr_C T hm _ _).2, Real.sinh_eq, smul_eq_mul, smul_eq_mul]; push_cast; ring
    · simp
  simp only [this]
  rw [← Finset.sum_filter, Finset.sum_const, card_ax h2, nsmul_eq_mul]; push_cast; ring
end id
/-! ## assembly -/
lemma log_ZexP (D : Local) (ε μ ν : ℝ) (d J : ℕ) (y : FHG.Fld) (g : ℝ) (h : y.s = 0) (hz : z1 D ε μ (FHG.tor d) y g (D.τ * J) ≠ 0) :
    Real.log (ZexP D ε μ ν d J y g) = -(y.v * ν * FHG.tvol d J) + 2 * Real.log (z1 D ε μ (FHG.tor d) y g (D.τ * J)) := by
  rw [ZexP_sq _ _ _ _ _ _ _ _ h, Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero 2 hz), Real.log_exp, Real.log_pow]; norm_num
/-- the derivative of `Z_d` in the skew field -/
lemma ZexP_s {D : Local} (ε μ ν : ℝ) {d : ℕ} (h2 : 2 ≤ d) (J : ℕ) (b1 b2 v : ℝ) (hor : Bool) (g : ℝ) {m : ℝ}
    (hm : ∀ x : (FHG.tor d).V, (TP D ε μ (FHG.tor d) ⟨b1, b2, v, 0, hor⟩ g (D.τ * J) * D.bF x).trace = m ∧ (TP D ε μ (FHG.tor d) ⟨b1, b2, v, 0, hor⟩ g (D.τ * J) * (D.bF x)ᴴ).trace = m) :
    HasDerivAt (fun x => ZexP D ε μ ν d J ⟨b1, b2, v, x, hor⟩ g) (Real.exp (-(v * ν * FHG.tvol d J)) * (D.τ * J * (4 * (d:ℝ)^2 * m^2 * Real.sinh (if hor then b1 else b2)))) 0 := by
  set y : FHG.Fld := ⟨b1, b2, v, 0, hor⟩ with hy
  set t := D.τ * J with ht
  have h := (re_der (tr_der ((t:ℂ) • two (KP D ε μ (FHG.tor d) y g)) ((t:ℂ) • SkP D (FHG.tor d) y))).const_mul (Real.exp (-(v * ν * FHG.tvol d J)))
  have v1 : (E ((t:ℂ) • two (KP D ε μ (FHG.tor d) y g)) * ((t:ℂ) • SkP D (FHG.tor d) y)).trace = ((t * (4 * (d:ℝ)^2 * m^2 * Real.sinh (bax y)) : ℝ) : ℂ) := by
    rw [mul_smul_comm, trace_smul, two_smul', E_two]
    have := tr_Sk y h2 (TP D ε μ (FHG.tor d) y g t) hm
    unfold TP at this; rw [this, smul_eq_mul, ← Complex.ofReal_mul]
  rw [v1, Complex.ofReal_re] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  show Real.exp (-(v * ν * FHG.tvol d J)) * (E (((D.τ * J : ℝ) : ℂ) • (two (KP D ε μ (FHG.tor d) y g) + (x : ℂ) • SkP D (FHG.tor d) y))).trace.re = _
  congr 4
  rw [smul_add, ← ht, smul_comm (t:ℂ) (x:ℂ)]; rfl
lemma pinS_opN {D : Local} (hD : D.Good) (d : ℕ) : opN (pinS D (FHG.tor d)) ≤ 2 * (d:ℝ)^2 := by
  unfold pinS
  refine (opN_sum _ _).trans ?_
  have : ∀ x ∈ (Finset.univ : Finset (FHG.tor d).V), opN ((D.bF x : Matrix ((FHG.tor d).V → Loc) ((FHG.tor d).V → Loc) ℂ) + (D.bF x)ᴴ) ≤ 2 := fun x _ => by
    have a := bF_opN hD (S := (FHG.tor d).V) x
    linarith [opN_add (D.bF x : Matrix ((FHG.tor d).V → Loc) ((FHG.tor d).V → Loc) ℂ) (D.bF x)ᴴ, opN_star_le (D.bF x : Matrix ((FHG.tor d).V → Loc) ((FHG.tor d).V → Loc) ℂ)]
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, show Fintype.card (FHG.tor d).V = d * d by simp [FHG.tor], nsmul_eq_mul]; push_cast; ring
instance (s : FHG.Shape) : Nonempty (s.V → Loc) := ⟨fun _ _ => false⟩
/-- without tilts the generator is Hermitian -/
lemma KP_herm (D : Local) (ε μ : ℝ) (s : FHG.Shape) (v s' g : ℝ) (hor : Bool) : Herm (-KP D ε μ s ⟨0, 0, v, s', hor⟩ g) := by
  show (_)ᴴ = _; rw [conjTranspose_neg, KP_star]; unfold fneg; simp only [neg_zero]
lemma z1_pf (D : Local) (ε μ : ℝ) (s : FHG.Shape) (v s' g t : ℝ) (hor : Bool) : z1 D ε μ s ⟨0, 0, v, s', hor⟩ g t = pf t (-KP D ε μ s ⟨0, 0, v, s', hor⟩ g) := by
  unfold pf; rw [Pm.gexp_exp (KP_herm D ε μ s v s' g hor), neg_smul_neg]; rfl
lemma z1_pos (D : Local) (ε μ : ℝ) (s : FHG.Shape) (v s' g t : ℝ) (hor : Bool) : 0 < z1 D ε μ s ⟨0, 0, v, s', hor⟩ g t := by
  rw [z1_pf]; exact pf_pos (KP_herm D ε μ s v s' g hor) t
lemma z1_lip1 {D : Local} (hD : D.Good) (ε μ : ℝ) (d : ℕ) (v s' g g' : ℝ) {t : ℝ} (ht : 0 < t) (hor : Bool) :
    Real.log (z1 D ε μ (FHG.tor d) ⟨0, 0, v, s', hor⟩ g t) - Real.log (z1 D ε μ (FHG.tor d) ⟨0, 0, v, s', hor⟩ g' t) ≤ t * (|g - g'| * (2 * (d:ℝ)^2)) := by
  set y : FHG.Fld := ⟨0, 0, v, s', hor⟩
  have hK := KP_herm D ε μ (FHG.tor d) v s' g hor
  have hP : Herm (((g' - g : ℝ):ℂ) • pinS D (FHG.tor d)) := by
    show (_)ᴴ = _; unfold pinS; rw [conjTranspose_smul, conjTranspose_sum, Complex.star_def, Complex.conj_ofReal]; congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  have h := Pm.gvar2 hK hP ht
  have e : -KP D ε μ (FHG.tor d) y g - ((g' - g : ℝ):ℂ) • pinS D (FHG.tor d) = -KP D ε μ (FHG.tor d) y g' := by
    rw [show g' = g + (g' - g) by ring, KP_g, neg_add, show g + (g' - g) - g = g' - g by ring, sub_eq_add_neg]; rfl
  rw [e, ← z1_pf, ← z1_pf] at h
  have b := ex_sand (rG_state hK t) (A := ((g' - g : ℝ):ℂ) • pinS D (FHG.tor d)) conjTranspose_one (one_mul 1) (by rw [one_mul, mul_one])
  have o1 : ex (rG t (-KP D ε μ (FHG.tor d) y g)) 1 = 1 := by unfold ex; rw [mul_one]; exact (rG_state hK t).tr
  rw [o1, Complex.one_re, mul_one, ← gib_rG] at b
  have n := opN_smul' ((g' - g : ℝ):ℂ) (pinS D (FHG.tor d))
  rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at n
  have n2 := mul_le_mul_of_nonneg_left (pinS_opN hD d) (abs_nonneg (g - g'))
  have := neg_le_of_abs_le (b.trans (n.trans n2))
  have := mul_le_mul_of_nonneg_left this ht.le
  linarith
/-- **(G19), field `g9.id19`**, for every good plaquette and every prefix, with `C = 4τ` -/
theorem modelP_id19 {D : Local} (hD : D.Good) (pref) : FHGR.Id19 (modelP D pref) := by
  have τ0 := hD.τpos
  refine ⟨4 * D.τ, by positivity, fun F q hF _ hq μ m d J hd hT => ?_⟩
  have h2 : 2 ≤ d := by omega
  have J1 : 1 ≤ J := by have := hT.2.2.1; omega
  have hd' : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hJ' : (0:ℝ) < J := by exact_mod_cast J1
  have hV : (0:ℝ) < FHG.tvol d J := by unfold FHG.tvol; positivity
  have Ve : FHG.tvol d J = (d:ℝ)^2 * J := rfl
  have ht : 0 < D.τ * J := by positivity
  refine ⟨fun b1 b2 v hor g hg hZ => ?_, fun b1 b2 v g => ?_, fun v g g' _ _ _ _ => ?_⟩
  · set y : FHG.Fld := ⟨b1, b2, v, 0, hor⟩ with hy
    have hZ' : 0 < ZexP D q.ε μ (2 * m) d J y g := hZ
    obtain ⟨mm, hm⟩ := mean_eq hD q.ε μ y g (D.τ * J) d h2
    set z := z1 D q.ε μ (FHG.tor d) y g (D.τ * J) with hz
    have z0 : z ≠ 0 := fun h => by rw [ZexP_sq _ _ _ _ _ _ _ _ rfl, ← hz, h] at hZ'; simp at hZ'
    have ez := ZexP_sq D q.ε μ (2 * m) d J y g rfl
    have dg : HasDerivAt (fun g => FHG.Pd (modelP D pref) q μ m d J y g) (4 * D.τ * (mm / z)) g := by
      have a := ((z1_g q.ε μ y g (D.τ * J) hm).pow 2).const_mul (Real.exp (-(y.v * (2 * m) * FHG.tvol d J)))
      have b := (a.log (by have := hZ'.ne'; rwa [ez] at this)).div_const (FHG.tvol d J)
      refine (b.congr_of_eventuallyEq (Filter.Eventually.of_forall fun g' => ?_)).congr_deriv ?_
      · show Real.log (ZexP D q.ε μ (2 * m) d J y g') / _ = _
        rw [ZexP_sq _ _ _ _ _ _ _ _ rfl]; rfl
      · simp only [Pi.pow_apply]
        rw [← hz, Ve]; have := Real.exp_ne_zero (-(y.v * (2 * m) * ((d:ℝ)^2 * J))); field_simp; ring
    refine ⟨dg.differentiableAt, fun h1 h2' => ?_, ?_⟩
    · have a := z1_diff D q.ε μ (FHG.tor d) g (D.τ * J) b1 b2 v 0 hor h1 h2' 0
      show DifferentiableAt ℝ (fun x => Real.log (ZexP D q.ε μ (2 * m) d J ⟨b1 + x * h1, b2 + x * h2', v, 0, hor⟩ g) / FHG.tvol d J) 0
      have k : (fun x => ZexP D q.ε μ (2 * m) d J ⟨b1 + x * h1, b2 + x * h2', v, 0, hor⟩ g) = fun x => Real.exp (-(v * (2 * m) * FHG.tvol d J)) * z1 D q.ε μ (FHG.tor d) ⟨b1 + x * h1, b2 + x * h2', v, 0, hor⟩ g (D.τ * J) ^ 2 := by
        funext x; exact ZexP_sq _ _ _ _ _ _ _ _ rfl
      refine DifferentiableAt.div_const (DifferentiableAt.log (by rw [k]; exact (a.pow 2).const_mul _) ?_) _
      simp only [zero_mul, add_zero]; exact hZ'.ne'
    · rw [dg.deriv]
      have a := ((ZexP_s q.ε μ (2 * m) h2 J b1 b2 v hor g hm).log hZ'.ne').div_const (FHG.tvol d J)
      refine a.deriv.trans ?_
      show _ / ZexP D q.ε μ (2 * m) d J y g / _ = _ / (4 * D.τ) * _
      rw [ez, ← hz, Ve]; have := Real.exp_ne_zero (-(v * (2 * m) * ((d:ℝ)^2 * J)))
      show Real.exp (-(v * (2 * m) * ((d:ℝ)^2 * J))) * _ / (Real.exp (-(v * (2 * m) * ((d:ℝ)^2 * J))) * z ^ 2) / _ = _
      field_simp
  · show Real.log (ZexP D q.ε μ (2 * m) d J _ g) / _ = Real.log (ZexP D q.ε μ (2 * m) d J _ g) / _
    rw [ZexP_sq _ _ _ _ _ _ _ _ rfl, ZexP_sq _ _ _ _ _ _ _ _ rfl]; rfl
  · show |Real.log (ZexP D q.ε μ (2 * m) d J _ g) / _ - Real.log (ZexP D q.ε μ (2 * m) d J _ g') / _| ≤ 4 * D.τ * |g - g'|
    rw [log_ZexP _ _ _ _ _ _ _ _ rfl (z1_pos _ _ _ _ _ _ _ _ _).ne', log_ZexP _ _ _ _ _ _ _ _ rfl (z1_pos _ _ _ _ _ _ _ _ _).ne', ← sub_div, abs_div, abs_of_pos hV, div_le_iff₀ hV]
    have a := z1_lip1 hD q.ε μ d v 0 g g' ht true
    have b := z1_lip1 hD q.ε μ d v 0 g' g ht true
    rw [abs_sub_comm g' g] at b
    have e : 4 * D.τ * |g - g'| * FHG.tvol d J = 2 * (D.τ * J * (|g - g'| * (2 * (d:ℝ)^2))) := by rw [Ve]; ring
    rw [e, abs_le]; constructor <;> linarith
#print axioms modelP_id19
end FH.P
