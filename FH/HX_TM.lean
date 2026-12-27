/-
FH.HX_TM: the folded basis (A15) for two layers of the pure model and entrywise domination: `fold_dom`.
-/
import FH.HX_TL
import FH.HX_Glue

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

section dom
variable {n : Type} [Fintype n] [DecidableEq n]
lemma pf_sh {H : Matrix n n ℂ} (hH : Herm H) (β c : ℝ) : pf β (H - (c:ℂ) • 1) = Real.exp (β * c) * pf β H := by
  have hS : Herm (H - (c:ℂ) • 1) := hH.sub (Herm.rsmul (by unfold Herm; exact conjTranspose_one) c)
  have e : gexp β (H - (c:ℂ) • 1) = ((Real.exp (β * c) : ℝ):ℂ) • gexp β H := by
    unfold gexp
    have kk : (H - (c:ℂ) • 1) = HI.fcal H fun x => ((x - c : ℝ):ℂ) := by
      rw [fcal_def hH, eq_comm]
      have : (diagonal fun i => ((eE H hH i - c : ℝ):ℂ)) = (diagonal fun i => (eE H hH i : ℂ)) - (c:ℂ) • (1 : Matrix n n ℂ) := by
        ext i j; by_cases h : i = j
        · subst h; simp
        · simp [h]
      rw [this, mul_sub, sub_mul, ← eU_spec H hH, mul_smul_comm, mul_one, smul_mul_assoc, eU_mul]
    have s : ∀ i j, HasSum (fun k : ℕ => (((k.factorial : ℝ)⁻¹ * (-β) ^ k : ℝ) : ℂ) * ((H - (c:ℂ) • 1) ^ k) i j) ((((Real.exp (β * c) : ℝ):ℂ) • gexp β H) i j) := fun i j => by
      have p : ∀ k : ℕ, (H - (c:ℂ) • 1)^k = HI.fcal H fun x => (((x - c)^k : ℝ):ℂ) := fun k => by
        induction k with
        | zero => rw [pow_zero]; simp only [pow_zero, Complex.ofReal_one]; exact (fcal_one hH).symm
        | succ k ih => rw [pow_succ, ih, kk, fcal_mul hH]; congr 1; funext x; push_cast; ring
      have e : ∀ f : ℝ → ℂ, HI.fcal H f i j = ∑ l, eU H hH i l * f (eE H hH l) * star (eU H hH j l) := fun f => by
        rw [fcal_def hH, Matrix.mul_apply]; exact Finset.sum_congr rfl fun l _ => by rw [mul_diagonal, conjTranspose_apply]
      have t : ∀ l, HasSum (fun k : ℕ => eU H hH i l * (((k.factorial : ℝ)⁻¹ * (-β * (eE H hH l - c)) ^ k : ℝ) : ℂ) * star (eU H hH j l)) (eU H hH i l * ((Real.exp (-β * (eE H hH l - c)) : ℝ) : ℂ) * star (eU H hH j l)) := fun l => by
        refine HasSum.mul_right _ (HasSum.mul_left _ (Complex.hasSum_ofReal.mpr ?_))
        have := NormedSpace.expSeries_div_hasSum_exp ℝ (-β * (eE H hH l - c))
        rw [← Real.exp_eq_exp_ℝ] at this
        convert this using 2 with k; rw [div_eq_inv_mul]
      have := hasSum_sum (s := Finset.univ) fun l _ => t l
      convert this using 1
      · funext k; rw [p, e, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [mul_pow]; push_cast; ring
      · rw [Matrix.smul_apply]; unfold gexp; rw [e, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [show -β * (eE H hH l - c) = β * c + -β * eE H hH l by ring, Real.exp_add]; push_cast; ring
    ext i j; exact (gsum hS β i j).unique (s i j)
  unfold pf; rw [e, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
/-- entrywise domination -/
theorem dom_pf {H H' : Matrix n n ℂ} (hH : Herm H) (hH' : Herm H') {β : ℝ} (hβ : 0 ≤ β) (c : ℝ) (b : Matrix n n ℝ)
    (h1 : ∀ i j, ‖((c:ℂ) • 1 - H) i j‖ ≤ b i j) (h2 : ∀ i j, ((c:ℂ) • 1 - H') i j = b i j) : pf β H ≤ pf β H' := by
  have b0 : ∀ i j, 0 ≤ b i j := fun i j => (norm_nonneg _).trans (h1 i j)
  have e2 : ((c:ℂ) • 1 - H') = b.map Complex.ofReal := by ext i j; exact h2 i j
  have pw : ∀ k : ℕ, (∀ i j, ‖(((c:ℂ) • 1 - H)^k) i j‖ ≤ (b^k) i j) ∧ ((c:ℂ) • 1 - H')^k = (b^k).map Complex.ofReal := fun k => by
    induction k with
    | zero =>
      refine ⟨fun i j => ?_, ?_⟩
      · rw [pow_zero, pow_zero, one_apply, one_apply]; split_ifs <;> simp
      · rw [pow_zero, pow_zero]; ext i j; rw [map_apply, one_apply, one_apply]; split_ifs <;> simp
    | succ k ih =>
      refine ⟨fun i j => ?_, ?_⟩
      · rw [pow_succ, pow_succ, mul_apply, mul_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [norm_mul]; exact mul_le_mul (ih.1 i l) (h1 l j) (norm_nonneg _) ((norm_nonneg _).trans (ih.1 i l))
      · rw [pow_succ, ih.2, e2, pow_succ]; ext i j; simp only [mul_apply, map_apply]; push_cast; rfl
  have hs : ∀ {K : Matrix n n ℂ} (hK : Herm K), HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * β ^ k * ((((c:ℂ) • 1 - K) ^ k).trace).re) (pf β (K - (c:ℂ) • 1)) := fun {K} hK => by
    have hS : Herm (K - (c:ℂ) • 1) := hK.sub (Herm.rsmul (by unfold Herm; exact conjTranspose_one) c)
    have t := hasSum_sum (s := Finset.univ) fun i _ => gsum hS β i i
    have t' := (Complex.hasSum_iff _ _).mp t
    convert t'.1 using 1
    · funext k; rw [Complex.re_sum]; unfold Matrix.trace; rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (K - (c:ℂ) • 1)^k = ((-1:ℂ))^k • ((c:ℂ) • 1 - K)^k := by rw [← smul_pow]; congr 1; rw [neg_one_smul]; abel
      rw [this, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, show (((k.factorial : ℝ)⁻¹ * (-β) ^ k : ℝ) : ℂ) * (-1:ℂ)^k = (((k.factorial : ℝ)⁻¹ * β^k : ℝ):ℂ) by
        push_cast; rw [mul_assoc, ← mul_pow]; congr 2; ring, Complex.re_ofReal_mul]; rfl
  have k := hasSum_le (fun k => ?_) (hs hH) (hs hH')
  · rw [pf_sh hH, pf_sh hH'] at k; exact le_of_mul_le_mul_left k (Real.exp_pos _)
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold Matrix.trace; rw [Complex.re_sum, Complex.re_sum]; refine Finset.sum_le_sum fun i _ => ?_
    refine (Complex.re_le_norm _).trans (((pw k).1 i i).trans (le_of_eq ?_))
    rw [diag_apply, (pw k).2, map_apply, Complex.ofReal_re]
end dom

/-! ## The folded basis -/
section loc
abbrev V4 := Bool × Bool
def aa1 : Matrix V4 V4 ℂ := fun s t => if s.1 = false ∧ t.1 = true ∧ s.2 = t.2 then 1 else 0
def aa2 : Matrix V4 V4 ℂ := fun s t => if s.2 = false ∧ t.2 = true ∧ s.1 = t.1 then 1 else 0
/-- labels: `(f,f) = 0`, `(t,f) = +`, `(f,t) = -`, `(t,t) = 2` -/
def pp : Matrix V4 V4 ℂ := fun s t => if (s = (false,false) ∧ t = (true,false)) ∨ (s = (true,false) ∧ t = (true,true)) then 1 else 0
def rr' : Matrix V4 V4 ℂ := fun s t => if (s = (false,false) ∧ t = (false,true)) ∨ (s = (false,true) ∧ t = (true,true)) then 1 else 0
def sg2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
lemma sg2_sq : sg2 * sg2 = 1/2 := by unfold sg2; rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; norm_num
lemma sg2_c : conj sg2 = sg2 := Complex.conj_ofReal _
def uu : Matrix V4 V4 ℂ := fun s t =>
  match s, t with
  | (false,false), (false,false) => 1
  | (true,true), (true,true) => 1
  | (true,false), (true,false) => sg2
  | (true,false), (false,true) => sg2
  | (false,true), (true,false) => -Complex.I * sg2
  | (false,true), (false,true) => Complex.I * sg2
  | _, _ => 0
lemma uu_u : uu * uuᴴ = 1 := by
  have h := sg2_sq; have hc := sg2_c; have hi := Complex.I_mul_I
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [mul_apply, Fintype.sum_prod_type]; simp only [Fintype.sum_bool, conjTranspose_apply]
  cases a <;> cases b <;> cases c <;> cases d <;> simp [uu, one_apply, hc]
  all_goals first | linear_combination (-2 * Complex.I * Complex.I) * h - hi | linear_combination 2 * h | linear_combination -2 * Complex.I * Complex.I * h - hi | ring
lemma uu_1 : uu * aa1 = (sg2 • (pp + Complex.I • rr')) * uu := by
  have h := sg2_sq; have hi := Complex.I_mul_I
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [mul_apply, mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]; simp only [Fintype.sum_bool, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  cases a <;> cases b <;> cases c <;> cases d <;> simp [uu, aa1, pp, rr']
  all_goals first | linear_combination (-2:ℂ) * h + sg2 * sg2 * hi | linear_combination (-1:ℂ) * h + sg2 * sg2 * hi | linear_combination (-1:ℂ) * h - sg2 * sg2 * hi | linear_combination h | linear_combination (sg2 * sg2) * hi | linear_combination -(sg2 * sg2) * hi | ring
lemma uu_2 : uu * aa2 = (sg2 • (pp - Complex.I • rr')) * uu := by
  have h := sg2_sq; have hi := Complex.I_mul_I
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [mul_apply, mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]; simp only [Fintype.sum_bool, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  cases a <;> cases b <;> cases c <;> cases d <;> simp [uu, aa2, pp, rr']
  all_goals first | linear_combination (-2:ℂ) * h + sg2 * sg2 * hi | linear_combination (-1:ℂ) * h + sg2 * sg2 * hi | linear_combination (-1:ℂ) * h - sg2 * sg2 * hi | linear_combination h | linear_combination (sg2 * sg2) * hi | linear_combination -(sg2 * sg2) * hi | ring
end loc
end FH.HX.Pm
#print axioms FH.HX.Pm.dom_pf
#print axioms FH.HX.Pm.uu_u
#print axioms FH.HX.Pm.uu_1
#print axioms FH.HX.Pm.uu_2
