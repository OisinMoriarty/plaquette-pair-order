/-
D.14, last gluing inequality. Integrate on the independent crossing intervals
of length s^(-6). Both the product of amplitudes and the Lebesgue volume
are accounted for, also in the case with zero crossings.
-/
import FH.QF_Tm
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin

def Eg (τ Cb Ct : ℝ) : ℝ := 2 * Cb + Ct * (|Real.log (τ / 2)| + 6)

theorem gl_exp {s Cb Ct ε τ X : ℝ} {n b : ℕ} (hs : 1 ≤ s) (τ0 : 0 < τ) (e1 : ε ≤ 1)
    (hb : (b:ℝ) ≤ Cb * s^2) (hn : (n:ℝ) ≤ Ct * s^2) :
    Real.exp (X - Eg τ Cb Ct * (s ^ 2 * (1 + Real.log s)^2)) ≤
      Real.exp (-(2 * ((b:ℝ) * ε))) * (τ / 2)^n * Real.exp X * ((s^6)⁻¹)^n := by
  have s0 : 0 < s := by linarith
  have l0 := Real.log_nonneg hs
  have p1 : (τ / 2) ^ n = Real.exp (n * Real.log (τ / 2)) := by rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
  have p2 : ((s^6)⁻¹)^n = Real.exp (n * -(6 * Real.log s)) := by
    rw [Real.exp_nat_mul]; congr 1
    rw [Real.exp_neg]; congr 1
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log s0]
  rw [p1, p2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  set T := |Real.log (τ / 2)| with ht
  have t0 := abs_nonneg (Real.log (τ / 2))
  have t1 : 0 ≤ T := t0
  have ct : 0 ≤ Ct*s^2 := (Nat.cast_nonneg n).trans hn
  have cb : 0 ≤ Cb*s^2 := (Nat.cast_nonneg b).trans hb
  have l1 : 1 ≤ (1 + Real.log s)^2 := by nlinarith
  have e2 := (mul_le_of_le_one_right (Nat.cast_nonneg b) e1).trans (hb.trans (le_mul_of_one_le_right cb l1))
  have m : (n:ℝ) * (T + 6 * Real.log s) ≤ Ct * s^2 * ((T + 6) * (1 + Real.log s)^2) := by
    refine mul_le_mul hn ?_ (by positivity) ct
    nlinarith [mul_le_mul_of_nonneg_left l1 t1]
  have x : -(n * T) ≤ (n:ℝ) * Real.log (τ / 2) := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) (Nat.cast_nonneg n)
  unfold Eg; rw [← ht]; linarith only [e2,m,x]

variable {ι : Type} {D : Cx ι} {Q : Box} {ℓ : ℝ} {ph : Phase} {sd : ι → ℝ} {Pal : Palette}
theorem cross_valid (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) {s : D.K → ℝ} (h : D.Tim Pal s) (κ : D.K) :
    Q.t0 < s κ ∧ s κ < Q.t1 ∧ s κ ∉ Sm3 D.G ∧ Cr D.I (D.V ph sd) (s κ) (D.evK κ) := by
  let j : ℕ := κ.1.2.2.2.val
  have hj : j < D.G.N := κ.1.2.2.2.2
  have p := Pal.hgap
  have r := h.mid κ
  have m1 : D.G.T j < s κ := by unfold j; linarith [r.1]
  have m2 : s κ < D.G.T (j+1) := by unfold j; linarith [r.2]
  have mono : ∀ {a b}, a ≤ b → b ≤ D.G.N → D.G.T a ≤ D.G.T b := fun ab bn => (hG.gr 2).mono ab bn
  refine ⟨hG.t0 ▸ (mono (Nat.zero_le _) hj.le).trans_lt m1, hG.t1 ▸ m2.trans_le (mono hj le_rfl), ?_,
    cr_x hG hF (Cx.sepK κ) (D.lt κ) ⟨m1,m2⟩⟩
  rintro ⟨k, ⟨_, hM⟩, e⟩
  have kn := mulR hG hM.le
  rcases le_or_gt (k * D.G.R) j with a|a
  · exact (not_le.2 m1) (e ▸ mono a hj.le)
  · exact (not_le.2 m2) (e ▸ mono a kn)

theorem glueD (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) {S : State} (hP : PotOk S.P S.Φ)
    (hM : DR.MeasOk S.Φ) (hE : Supp S.Φ) {e : Ext} {lam : Record} {W : ℝ → Word} (w0 : W Q.t0 = lam.wlo)
    (w1 : W Q.t1 = lam.whi) (ro : Ro Q lam (Sm3 D.G)) (he : e.ok Q lam) {m : ℕ} (eq : Fin m ≃ D.K) (α : Fin m → ℝ)
    (hs : 1 ≤ Q.s) {Cb Ct : ℝ} (hb : (((∑ i ∈ D.I, (bdC (D.V ph sd i)).card : ℕ)):ℝ) ≤ Cb * Q.s^2)
    (hn : (m:ℝ) ≤ Ct * Q.s^2)
    (good : ∀ t ∈ Set.univ.pi fun i => Set.Icc (α i) (α i + (Q.s^6)⁻¹),
      StrictMono t ∧ D.Tim Pal (fun k => t (eq.symm k))) (x : ι → ℝ)
    (hx : ∀ t ∈ Set.univ.pi fun i => Set.Icc (α i) (α i + (Q.s^6)⁻¹), ∀ i ∈ D.I,
      lower (x i) (Zfree S 0 .open_ (D.V ph sd i) (recP (D.V ph sd i) lam (lst t fun j => D.evK (eq j)) (W (D.V ph sd i).t0) (W (D.V ph sd i).t1)))) :
    lower (∑ i ∈ D.I, x i - Eg S.P.τ Cb Ct * (Q.s ^ 2 * (1 + Real.log Q.s)^2)) (Zfree S 0 e Q lam) := by
  have p := S.P.hτ
  have s0 : 0 < Q.s := by linarith
  let Sl := Set.univ.pi fun i => Set.Icc (α i) (α i + (Q.s^6)⁻¹)
  have a : ∀ b ∈ lam.acts, b.u.x ∈ Q.sites ∧ Q.t0 < b.t ∧ b.t < Q.t1 ∧ b.t ∉ Sm3 D.G :=
    fun b hb => ⟨(ro.wf b hb).1, (ro.wf b hb).2.1, (ro.wf b hb).2.2.1, ro.tm b hb⟩
  have G := glue_w (lay_of (ph := ph) (sd := sd) hG hF) hP hM hE (W₀ := W)
    (fun _ _ => by rw [w0]) (fun _ _ => by rw [w1]) a he (fun i => D.evK (eq i)) (fun i => ok_x hG hF _)
    (Sl := Sl) (MeasurableSet.univ_pi fun i => measurableSet_Icc)
    (fun t ht => ⟨(good t ht).1, fun i => by
      simpa only [Equiv.symm_apply_apply] using cross_valid (ph := ph) (sd := sd) hG hF (good t ht).2 (eq i)⟩)
    (A := S.P.τ / 2) (by positivity) (fun i t => (ampz _ _ rfl).ge) x hx
  have vol : volume Sl = ENNReal.ofReal (((Q.s^6)⁻¹)^m) := by
    unfold Sl; rw [volume_pi_pi, ENNReal.ofReal_pow (show 0 ≤ (Q.s^6)⁻¹ by positivity)]; simp [Real.volume_Icc, add_sub_cancel_left]
  rw [vol, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at G
  exact low_of ((ENNReal.ofReal_le_ofReal (gl_exp hs p hP.small hb hn)).trans G)
end FH.QF
#print axioms FH.QF.glueD
