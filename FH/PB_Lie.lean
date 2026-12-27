/-
FH.PB_Lie: **formula (A9)** in a Banach algebra, with all commutators written out as lists: `list_sum` (sums over lists of operators), `exp_ad` (`e^{ad S} B = e^S B e^{-S}`), `A9`: if `[S₁,H₀] = -O`, `[S₂,H₀] = -O'`, the family of nested commutators of (A9), indexed by lists of single terms, sums absolutely to
`e^{ε²S₂} e^{εS₁} (H₀+εW) e^{-εS₁} e^{-ε²S₂} - H₀`. No smallness of `ε` enters (finite volume; the factorials suffice). No axioms, no `sorry`.
-/
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
open NormedSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.PB
section lists
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {α : Type*} [Fintype α]
/-- product of a list of operators, the first element acts first -/
def pl (T : α → A) (l : List α) : A := l.foldl (fun X a => T a * X) 1
lemma foldl_pl (T : α → A) (l : List α) (X : A) : l.foldl (fun X a => T a * X) X = pl T l * X := by
  unfold pl
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih => rw [List.foldl_append, List.foldl_append, ih]; simp [mul_assoc]
lemma pl_cons (T : α → A) (a : α) (l : List α) : pl T (a :: l) = pl T l * T a := by
  show l.foldl _ (T a * 1) = _; rw [foldl_pl, mul_one]
lemma pl_fin (T : α → A) (n : ℕ) : ∑ v : Fin n → α, pl T (List.ofFn v) = (∑ a, T a) ^ n := by
  induction n with
  | zero => simp [pl]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n+1) => α).sum_comp, Fintype.sum_prod_type, pow_succ, ← ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => ?_
    show pl T (List.ofFn (Fin.cons a v)) = _
    rw [List.ofFn_cons, pl_cons]
lemma pl_norm (T : α → A) (l : List α) : ‖pl T l‖ ≤ ‖(1:A)‖ * pl (fun a => ‖T a‖) l := by
  induction l using List.reverseRecOn with
  | nil => simp [pl]
  | append_singleton l a ih =>
    unfold pl at *; rw [List.foldl_append, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
    refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left ih (norm_nonneg _)).trans (le_of_eq (by ring)))
lemma pl_nn {T : α → ℝ} (h : ∀ a, 0 ≤ T a) (l : List α) : 0 ≤ pl T l := by
  induction l using List.reverseRecOn with
  | nil => simp [pl]
  | append_singleton l a ih => unfold pl at *; rw [List.foldl_append]; exact mul_nonneg (h a) ih
lemma sum_real {T : α → ℝ} (h : ∀ a, 0 ≤ T a) : Summable fun l : List α => ((l.length.factorial : ℝ))⁻¹ * pl T l := by
  rw [← (List.equivSigmaTuple (α := α)).symm.summable_iff]
  have e : ∀ p : (Σ n, Fin n → α), ((fun l : List α => ((l.length.factorial : ℝ))⁻¹ * pl T l) ∘ (List.equivSigmaTuple (α := α)).symm) p = ((p.1.factorial : ℝ))⁻¹ * pl T (List.ofFn p.2) := fun p => by
    show ((List.length (List.ofFn p.2)).factorial : ℝ)⁻¹ * pl T (List.ofFn p.2) = _; rw [List.length_ofFn]
  rw [summable_congr e, summable_sigma_of_nonneg fun p => mul_nonneg (by positivity) (pl_nn h _)]
  refine ⟨fun n => Summable.of_finite, ?_⟩
  refine (Real.summable_pow_div_factorial (∑ a, T a)).congr fun n => ?_
  rw [tsum_fintype]; show _ = ∑ v : Fin n → α, ((n.factorial : ℝ))⁻¹ * pl T (List.ofFn v)
  rw [← Finset.mul_sum, pl_fin]; ring
/-- **sums over lists**, with coefficients `|w n| ≤ 1/n!` -/
theorem list_sum [CompleteSpace A] (T : α → A) (w : ℕ → ℝ) (hw : ∀ n, |w n| ≤ ((n.factorial : ℝ))⁻¹) :
    (Summable fun l : List α => ‖w l.length • pl T l‖) ∧ HasSum (fun l : List α => w l.length • pl T l) (∑' n, w n • (∑ a, T a) ^ n) := by
  have s1 : Summable fun l : List α => ‖w l.length • pl T l‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_) ((sum_real (fun a => norm_nonneg (T a))).mul_left ‖(1:A)‖)
    rw [norm_smul, Real.norm_eq_abs]
    calc |w l.length| * ‖pl T l‖ ≤ ((l.length.factorial : ℝ))⁻¹ * (‖(1:A)‖ * pl (fun a => ‖T a‖) l) := by
          gcongr
          · exact hw _
          · exact pl_norm T l
      _ = _ := by ring
  refine ⟨s1, ?_⟩
  have s2 : Summable fun l : List α => w l.length • pl T l := s1.of_norm
  rw [← (List.equivSigmaTuple (α := α)).symm.hasSum_iff]
  have e : ((fun l : List α => w l.length • pl T l) ∘ (List.equivSigmaTuple (α := α)).symm) = fun p : (Σ n, Fin n → α) => w p.1 • pl T (List.ofFn p.2) := funext fun p => by
    show w (List.length (List.ofFn p.2)) • pl T (List.ofFn p.2) = _; rw [List.length_ofFn]
  have s3 : Summable fun p : (Σ n, Fin n → α) => w p.1 • pl T (List.ofFn p.2) := by rw [← e]; exact (List.equivSigmaTuple (α := α)).symm.summable_iff.2 s2
  have f : ∀ n, HasSum (fun v : Fin n → α => w n • pl T (List.ofFn v)) (w n • (∑ a, T a) ^ n) := fun n => by
    have := hasSum_fintype fun v : Fin n → α => w n • pl T (List.ofFn v)
    rwa [← Finset.smul_sum, pl_fin] at this
  rw [e]
  exact HasSum.sigma_of_hasSum (s3.sigma' (fun n => (f n).summable) |>.hasSum_iff.2 (tsum_congr fun n => (f n).tsum_eq) |> fun h => by
    have h2 : (fun n => ∑' v : Fin n → α, w n • pl T (List.ofFn v)) = fun n => w n • (∑ a, T a) ^ n := funext fun n => (f n).tsum_eq
    rwa [h2] at h) f s3
end lists

section phi
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
def w0 (n : ℕ) : ℝ := ((n.factorial : ℝ))⁻¹
def w1 (n : ℕ) : ℝ := (((n+1).factorial : ℝ))⁻¹
lemma hw0 (n : ℕ) : |w0 n| ≤ ((n.factorial : ℝ))⁻¹ := by unfold w0; rw [abs_of_nonneg (by positivity)]
lemma hw1 (n : ℕ) : |w1 n| ≤ ((n.factorial : ℝ))⁻¹ := by
  unfold w1; rw [abs_of_nonneg (by positivity)]
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))
/-- `(e^X - 1)/X` -/
def phi (X : A) : A := ∑' n, w1 n • X ^ n
lemma e_w0 (X : A) : ∑' n, w0 n • X ^ n = exp ℝ X := by rw [exp_eq_tsum]; rfl
lemma phi_X (X : A) : phi X * X = exp ℝ X - 1 := by
  have s1 : Summable fun n => w1 n • X ^ n := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun n => ‖X‖ ^ n / n.factorial) (Real.summable_pow_div_factorial _) ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    rw [norm_smul, Real.norm_eq_abs, div_eq_inv_mul]
    exact mul_le_mul (hw1 n) (norm_pow_le' X hn) (norm_nonneg _) (by positivity)
  have h : HasSum (fun n => w0 n • X ^ n) (exp ℝ X) := by simpa [w0] using exp_series_hasSum_exp' (𝕂 := ℝ) X
  have h1 := (hasSum_nat_add_iff' (f := fun n => w0 n • X ^ n) 1).2 h
  simp only [Finset.range_one, Finset.sum_singleton] at h1
  have h2 := s1.hasSum.mul_right X
  have e : (fun n => w1 n • X ^ n * X) = fun n => w0 (n + 1) • X ^ (n + 1) := funext fun n => by rw [smul_mul_assoc, ← pow_succ]; rfl
  rw [e] at h2
  rw [show phi X * X = _ from h2.unique h1]; simp [w0]
end phi

/-- a finite union of summable families -/
lemma fin_fib {M ι κ : Type*} [NormedAddCommGroup M] [CompleteSpace M] [Fintype ι] {f : ι × κ → M} {g : ι → M} (h : ∀ i, HasSum (fun k => f (i, k)) (g i)) : HasSum f (∑ i, g i) := by
  classical
  have e : f = fun x => ∑ i, (if x.1 = i then f x else 0) := funext fun x => by simp
  rw [e]
  refine hasSum_sum fun i _ => ?_
  have inj : Function.Injective fun k : κ => (i, k) := fun a b h => congrArg Prod.snd h
  refine (inj.hasSum_iff (fun x hx => ?_)).1 ((h i).congr_fun fun k => by simp)
  exact if_neg fun h' => hx ⟨x.2, by rw [← h']⟩
section ad
variable {M : Type*} [NormedRing M] [NormedAlgebra ℝ M]
/-- left and right multiplication, commutator -/
def Lm (S : M) : M →L[ℝ] M := ContinuousLinearMap.mul ℝ M S
def Rm (S : M) : M →L[ℝ] M := (ContinuousLinearMap.mul ℝ M).flip S
def adL (S : M) : M →L[ℝ] M := Lm S - Rm S
@[simp] lemma adL_ap (S B : M) : adL S B = S * B - B * S := rfl
lemma LR (S T : M) : Commute (Lm S) (Rm T) := by ext B; exact (mul_assoc S B T).symm
def LmH : M →+* (M →L[ℝ] M) where
  toFun := Lm
  map_one' := by ext B; exact one_mul B
  map_mul' S T := by ext B; exact mul_assoc S T B
  map_zero' := by ext B; exact zero_mul B
  map_add' S T := by ext B; exact add_mul S T B
def RmH : Mᵐᵒᵖ →+* (M →L[ℝ] M) where
  toFun S := Rm S.unop
  map_one' := by ext B; exact mul_one B
  map_mul' S T := by ext B; exact (mul_assoc B T.unop S.unop).symm
  map_zero' := by ext B; exact mul_zero B
  map_add' S T := by ext B; exact mul_add B S.unop T.unop
variable [CompleteSpace M]
theorem exp_ad (S B : M) : exp ℝ (adL S) B = exp ℝ S * B * exp ℝ (-S) := by
  have e : adL S = Lm S + Rm (-S) := by ext B; show S * B - B * S = S * B + B * (-S); rw [mul_neg, sub_eq_add_neg]
  have c1 : Continuous (LmH : M →+* (M →L[ℝ] M)) := (ContinuousLinearMap.mul ℝ M).continuous
  have c2 : Continuous (RmH : Mᵐᵒᵖ →+* (M →L[ℝ] M)) := (ContinuousLinearMap.mul ℝ M).flip.continuous.comp MulOpposite.continuous_unop
  have h1 : exp ℝ (Lm S) = Lm (exp ℝ S) := (map_exp ℝ LmH c1 S).symm
  have h2 : exp ℝ (Rm (-S)) = Rm (exp ℝ (-S)) := by
    have := (map_exp ℝ RmH c2 (MulOpposite.op (-S))).symm
    rw [exp_op] at this; exact this
  rw [e, exp_add_of_commute (LR S (-S)), h1, h2]
  exact (mul_assoc _ _ _).symm
end ad
section core
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {α β : Type*} [Fintype α] [Fintype β]
/-- a term of the first series -/
def cA (T1 : α → V →L[ℝ] V) (T2 : β → V →L[ℝ] V) (W O : α → V) (p : α × List β × List α) : V :=
  (w0 p.2.1.length • pl T2 p.2.1) ((w0 p.2.2.length • pl T1 p.2.2) (W p.1) - (w1 p.2.2.length • pl T1 p.2.2) (O p.1))
/-- a term of the second series -/
def cB (T2 : β → V →L[ℝ] V) (O' : β → V) (p : β × List β) : V := -(w1 p.2.length • pl T2 p.2) (O' p.1)
lemma evv {ι : Type*} {f : ι → (V →L[ℝ] V)} {F : V →L[ℝ] V} (B : V) (h : HasSum f F) : HasSum (fun i => f i B) (F B) := h.mapL (ContinuousLinearMap.apply ℝ V B)
lemma prs {ι κ : Type*} {f : ι → V →L[ℝ] V} {g g' : κ → V →L[ℝ] V} {E2 E1 F1 : V →L[ℝ] V} (nf : Summable fun i => ‖f i‖) (ng : Summable fun i => ‖g i‖) (ng' : Summable fun i => ‖g' i‖)
    (hf : HasSum f E2) (hg : HasSum g E1) (hg' : HasSum g' F1) (W O : V) : HasSum (fun q : ι × κ => f q.1 (g q.2 W - g' q.2 O)) (E2 (E1 W - F1 O)) := by
  have p0 : HasSum (fun q : ι × κ => f q.1 * g q.2) (E2 * E1) := hf.mul hg (summable_mul_of_summable_norm nf ng)
  have p1 : HasSum (fun q : ι × κ => f q.1 * g' q.2) (E2 * F1) := hf.mul hg' (summable_mul_of_summable_norm nf ng')
  have h := (evv W p0).sub (evv O p1)
  rw [map_sub]
  have e : (fun q : ι × κ => f q.1 (g q.2 W - g' q.2 O)) = fun q => (f q.1 * g q.2) W - (f q.1 * g' q.2) O := funext fun q => map_sub (f q.1) _ _
  rw [e]; exact h
lemma cA_sum (T1 : α → V →L[ℝ] V) (T2 : β → V →L[ℝ] V) (W O : α → V) : HasSum (cA T1 T2 W O) (exp ℝ (∑ p, T2 p) (exp ℝ (∑ a, T1 a) (∑ a, W a) - phi (∑ a, T1 a) (∑ a, O a))) := by
  have s0 := list_sum T1 w0 hw0
  have s1 := list_sum T1 w1 hw1
  have r0 := list_sum T2 w0 hw0
  rw [e_w0] at s0 r0
  have fib : ∀ a, HasSum (fun q : List β × List α => cA T1 T2 W O (a, q)) _ := fun a => prs r0.1 s0.1 s1.1 r0.2 s0.2 s1.2 (W a) (O a)
  have := fin_fib fib
  rwa [← map_sum, Finset.sum_sub_distrib, ← map_sum, ← map_sum] at this
lemma cB_sum (T2 : β → V →L[ℝ] V) (O' : β → V) : HasSum (cB T2 O') (-(phi (∑ p, T2 p) (∑ p, O' p))) := by
  obtain ⟨m1, r1⟩ := list_sum T2 w1 hw1
  change HasSum _ (phi _) at r1
  generalize phi (∑ p, T2 p) = F at *
  have := fin_fib fun p => show HasSum (fun q : List β => cB T2 O' (p, q)) (-(F (O' p))) from (evv (O' p) r1).neg
  rwa [Finset.sum_neg_distrib, ← map_sum] at this
lemma phi_ap (X : V →L[ℝ] V) (H O : V) (h : X H = -O) : phi X O = H - exp ℝ X H := by
  have : phi X (X H) = exp ℝ X H - H := congrArg (fun F : V →L[ℝ] V => F H) (phi_X X)
  rw [h, map_neg] at this; rw [← neg_sub, ← this, neg_neg]
end core
section A9
variable {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M] {α β : Type*} [Fintype α] [Fintype β]
lemma sum_adL {ι : Type*} [Fintype ι] (c : ℝ) (S : ι → M) : ∑ a, c • adL (S a) = adL (c • ∑ a, S a) := by
  ext B; simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, adL_ap, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_sub, Finset.sum_sub_distrib]
/-- **(A9)** -/
theorem A9 (H0 : M) (S1 W O : α → M) (S2 O' : β → M) (ε : ℝ) (h1 : (∑ a, S1 a) * H0 - H0 * ∑ a, S1 a = -∑ a, O a) (h2 : (∑ p, S2 p) * H0 - H0 * ∑ p, S2 p = -∑ p, O' p) :
    ∃ x y, HasSum (cA (fun a => ε • adL (S1 a)) (fun q => ε ^ 2 • adL (S2 q)) (fun a => ε • W a) (fun a => ε • O a)) x ∧ HasSum (cB (fun q => ε ^ 2 • adL (S2 q)) (fun p => ε ^ 2 • O' p)) y ∧
      x + y = exp ℝ (ε ^ 2 • ∑ p, S2 p) * (exp ℝ (ε • ∑ a, S1 a) * (H0 + ε • ∑ a, W a) * exp ℝ (-(ε • ∑ a, S1 a))) * exp ℝ (-(ε ^ 2 • ∑ p, S2 p)) - H0 := by
  refine ⟨_, _, cA_sum _ _ _ _, cB_sum _ _, ?_⟩
  rw [sum_adL, sum_adL, ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum]
  rw [phi_ap (adL (ε • ∑ a, S1 a)) H0 _ (by rw [adL_ap, smul_mul_assoc, mul_smul_comm, ← smul_sub, h1, smul_neg]),
    phi_ap (adL (ε ^ 2 • ∑ a, S2 a)) H0 _ (by rw [adL_ap, smul_mul_assoc, mul_smul_comm, ← smul_sub, h2, smul_neg])]
  simp only [map_sub, exp_ad]
  noncomm_ring
end A9
end FH.PB
#print axioms FH.PB.A9
