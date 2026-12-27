/-
FH.P_Pin: the pin raises the pressure at `b = 0`, `s = 0`: `P_d(v,0) ≤ P_d(v,g)` for every real `g` (first clause of the field `core.facts`), for every good plaquette and every prefix.
Reason: at `g = 0` the generator conserves the numbers of both spins, `b_x` does not, so `Tr e^{tK} b_x = 0`; then the variational bound. No axioms, no `sorry`.
-/
import FH.P_Id19
import FH.HX_H18

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.P
open FH.HI FH.HR FH.HX
lemma cons_pt {S : Type} [Fintype S] [DecidableEq S] {A : Matrix (S → Loc) (S → Loc) ℂ} (h : Cons A) {s s' : S → Loc} (n0 : A s s' ≠ 0) : cnt nup s = cnt nup s' := by
  have := congrFun (congrFun (h.h fun p => (p.1 : ℂ)) s) s'
  rw [mul_diagonal, diagonal_mul, mul_comm] at this
  exact_mod_cast (mul_right_cancel₀ n0 this).symm
lemma cons_b {D : Local} (hD : D.Good) {L : ℕ} [NeZero L] {T : FOp L} (h : Cons T) (x : HI.Site L) : (T * D.bF x).trace = 0 ∧ (T * (D.bF x)ᴴ).trace = 0 := by
  have a : ∀ s s', T s s' * (D.bF x : FOp L) s' s = 0 := fun s s' => by
    by_contra hc
    have h1 := cons_pt h (left_ne_zero_of_mul hc)
    have h2 := b_cc hD (right_ne_zero_of_mul hc)
    omega
  have a' : ∀ s s', T s s' * (D.bF x : FOp L)ᴴ s' s = 0 := fun s s' => by
    by_contra hc
    have h1 := cons_pt h (left_ne_zero_of_mul hc)
    have h2 := b_cc hD (s := s) (s' := s') (x := x) (fun h0 => right_ne_zero_of_mul hc (by rw [conjTranspose_apply, h0, star_zero]))
    omega
  constructor
  · simp only [Matrix.trace, diag_apply, mul_apply]; exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun s' _ => a s s'
  · simp only [Matrix.trace, diag_apply, mul_apply]; exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun s' _ => a' s s'
lemma gexp_cons {D : Local} (hD : D.Good) (ε μ v s' t : ℝ) (hor : Bool) (n : ℕ) (h2 : 2 ≤ n + 1) :
    Cons (S := HI.Site (n + 1)) (HI.gexp t (-KP D ε μ (FHG.tor (n + 1)) ⟨0, 0, v, s', hor⟩ 0)) := by
  have e : HP D ε (FHG.tor (n + 1)) ⟨0, 0, v, s', hor⟩ = Hhat D (n + 1) ε := by rw [← HP_tor D ε n h2]; unfold HP; congr 1
  have k : (-KP D ε μ (FHG.tor (n + 1)) ⟨0, 0, v, s', hor⟩ 0 : FOp (n + 1)) = Hhat D (n + 1) ε - ((μ + v / D.τ : ℝ) : ℂ) • Qop (n + 1) := by
    unfold KP; rw [e, Complex.ofReal_zero, zero_smul, add_zero, ← QS_tor, neg_add, neg_neg]; exact (sub_eq_add_neg _ _).symm
  have c : Cons (Hhat D (n + 1) ε - ((μ + v / D.τ : ℝ) : ℂ) • Qop (n + 1)) := (Hhat_cons hD (n + 1) ε).sub ((Qop_cons (n + 1)).smul _)
  rw [← k] at c
  exact c.fcal _
lemma tb0 {D : Local} (hD : D.Good) (ε μ v s' t : ℝ) (hor : Bool) (n : ℕ) (h2 : 2 ≤ n + 1) (x : (FHG.tor (n + 1)).V) :
    (HI.gexp t (-KP D ε μ (FHG.tor (n + 1)) ⟨0, 0, v, s', hor⟩ 0) * D.bF x).trace = 0 ∧ (HI.gexp t (-KP D ε μ (FHG.tor (n + 1)) ⟨0, 0, v, s', hor⟩ 0) * (D.bF x)ᴴ).trace = 0 :=
  cons_b hD (gexp_cons hD ε μ v s' t hor n h2) x
lemma pinS_herm (D : Local) (s : FHG.Shape) (g : ℝ) : Herm ((g:ℂ) • pinS D s) := by
  show (_)ᴴ = _; unfold pinS; rw [conjTranspose_smul, conjTranspose_sum, Complex.star_def, Complex.conj_ofReal]; congr 1
  exact Finset.sum_congr rfl fun x _ => by rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]
/-- **the pin raises the pressure** -/
theorem modelP_pin {D : Local} (hD : D.Good) (pref) (q : FHG.Par) (μ m : ℝ) (d J : ℕ) (h2 : 2 ≤ d) (hJ : 1 ≤ J) (v g : ℝ) :
    FHG.Pd (modelP D pref) q μ m d J { v := v } 0 ≤ FHG.Pd (modelP D pref) q μ m d J { v := v } g := by
  have τ0 := hD.τpos
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hV : (0:ℝ) ≤ FHG.tvol d J := by unfold FHG.tvol; positivity
  have ht : 0 < D.τ * J := by positivity
  show Real.log (ZexP D q.ε μ (2 * m) d J _ 0) / _ ≤ Real.log (ZexP D q.ε μ (2 * m) d J _ g) / _
  refine div_le_div_of_nonneg_right ?_ hV
  rw [log_ZexP _ _ _ _ _ _ _ _ rfl (z1_pos D q.ε μ (FHG.tor d) v 0 0 _ true).ne', log_ZexP _ _ _ _ _ _ _ _ rfl (z1_pos D q.ε μ (FHG.tor d) v 0 g _ true).ne']
  suffices Real.log (z1 D q.ε μ (FHG.tor d) ⟨0, 0, v, 0, true⟩ 0 (D.τ * J)) ≤ Real.log (z1 D q.ε μ (FHG.tor d) ⟨0, 0, v, 0, true⟩ g (D.τ * J)) by linarith
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hK := KP_herm D q.ε μ (FHG.tor (n + 1)) v 0 0 true
  have hP := pinS_herm D (FHG.tor (n + 1)) g
  have h := Pm.gvar2 hK hP ht
  have z : HI.gib (D.τ * J) (-KP D q.ε μ (FHG.tor (n + 1)) ⟨0, 0, v, 0, true⟩ 0) ((g:ℂ) • pinS D (FHG.tor (n + 1))) = 0 := by
    unfold HI.gib pinS
    rw [mul_smul_comm, trace_smul, tr_sm, Finset.sum_eq_zero, smul_zero, zero_div]
    intro x _
    obtain ⟨a1, a2⟩ := tb0 hD q.ε μ v 0 (D.τ * J) true n h2 x
    rw [mul_add, trace_add, a1, a2, add_zero]
  have e : -KP D q.ε μ (FHG.tor (n + 1)) ⟨0, 0, v, 0, true⟩ 0 - (g:ℂ) • pinS D (FHG.tor (n + 1)) = -KP D q.ε μ (FHG.tor (n + 1)) ⟨0, 0, v, 0, true⟩ g := by
    have := KP_g D q.ε μ (FHG.tor (n + 1)) ⟨0, 0, v, 0, true⟩ 0 g
    rw [zero_add] at this; rw [this, neg_add, sub_eq_add_neg]; rfl
  rw [z, Complex.zero_re, mul_zero, add_zero, e, ← z1_pf, ← z1_pf] at h
  exact h
end FH.P
#print axioms FH.P.modelP_pin
