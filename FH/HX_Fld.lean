/-
FH.HX_Fld: (I11) for a flow on links, as used in step 4 of Lemma I.15: `flow1`, `flow2`.
-/
import FH.HX_I8

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HX
open FH.HI FH.HR
variable {L : ℕ} [NeZero L]
lemma hf_comp (x x' : Site L) : ∑ q, hf q x * hf q x' = if x = x' then 1 else 0 := by
  let M : Matrix (Site L) (Site L) ℝ := fun q x => hf q x
  have h : M * Mᵀ = 1 := by ext q q'; rw [mul_apply, one_apply]; exact hf_orth q q'
  have h2 := congrFun (congrFun (mul_eq_one_comm.mp h) x) x'
  rw [mul_apply, one_apply] at h2; exact h2
/-- the Laplacian is onto the mean-zero functions -/
lemma lapl_solve (g : Site L → ℝ) (hg : ∑ x, g x = 0) : ∃ f : Site L → ℝ, ∀ x, lapl f x = g x := by
  let c : Site L → ℝ := fun q => ∑ x, g x * hf q x
  have c0 : c 0 = 0 := by
    show ∑ x, g x * hf 0 x = 0
    have : ∀ x : Site L, hf 0 x = hf (0 : Site L) 0 := fun x => by
      have a : ∀ x : Site L, pdot 0 x = 0 := fun x => by unfold pdot pj mom co rep; simp
      unfold hf; rw [a, a]
    rw [Finset.sum_congr rfl fun x _ => by rw [this x], ← Finset.sum_mul, hg, zero_mul]
  refine ⟨fun x => ∑ q ∈ Finset.univ.erase 0, (c q / dq q) * hf q x, fun x => ?_⟩
  rw [lapl_sumJ]
  have h1 : ∀ q ∈ Finset.univ.erase (0 : Site L), c q / dq q * (dq q * hf q x) = c q * hf q x := fun q hq => by
    have : dq q ≠ 0 := fun h => (Finset.ne_of_mem_erase hq) (gam_one (by unfold dq at h; linarith))
    field_simp
  rw [Finset.sum_congr rfl h1, Finset.sum_erase _ (by rw [c0, zero_mul])]
  show ∑ q, (∑ x', g x' * hf q x') * hf q x = g x
  simp only [Finset.sum_mul]; rw [Finset.sum_comm]
  have h2 : ∀ x', ∑ q, g x' * hf q x' * hf q x = g x' * if x' = x then 1 else 0 := fun x' => by
    rw [← hf_comp x' x, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
  rw [Finset.sum_congr rfl fun x' _ => h2 x']; simp
/-- divergence of a flow -/
def dv (φ : Link L → ℝ) (x : Site L) : ℝ := ∑ e : Link L, φ e * ((if e.fst = x then 1 else 0) - (if e.snd = x then 1 else 0))
lemma dv_sum {M : Type*} [AddCommGroup M] [Module ℝ M] (φ : Link L → ℝ) (G : Site L → M) : ∑ x, dv φ x • G x = ∑ e : Link L, φ e • (G e.fst - G e.snd) := by
  unfold dv; simp only [Finset.sum_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [MulAction.mul_smul]; rw [← Finset.smul_sum]; congr 1
  simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul]; simp
lemma flow_ex (φ : Link L → ℝ) : ∃ f : Site L → ℝ, (∀ x, lapl f x = dv φ x) ∧ ∑ x, dv φ x * f x ≤ ∑ e, φ e ^ 2 := by
  have z : ∑ x, dv φ x = 0 := by
    have := dv_sum φ (fun _ => (1:ℝ)); simpa using this
  obtain ⟨f, hf⟩ := lapl_solve _ z
  refine ⟨f, hf, ?_⟩
  have h1 := dv_sum φ f; have h2 := lapl_sum f f
  simp only [hf, smul_eq_mul] at h1 h2
  have h3 : ∑ e : Link L, φ e * (f e.fst - f e.snd) ≤ 1/2 * ∑ e, φ e ^ 2 + 1/2 * ∑ e : Link L, (f e.fst - f e.snd) * (f e.fst - f e.snd) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun e _ => by nlinarith [sq_nonneg (φ e - (f e.fst - f e.snd))]
  rw [← h1, ← h2] at h3; linarith
theorem flow (hE : Even L) (hL : 4 ≤ L) (φ : Link L → ℝ) (v : Vec (Spin L)) :
    (EX L - 1/2 * ∑ e, φ e ^ 2) * ‖v‖^2 ≤ (ev v (HX L - ∑ e : Link L, (φ e : ℂ) • (s1 L e.fst - s1 L e.snd))).re ∧
    (EX L - 1/2 * ∑ e, φ e ^ 2) * ‖v‖^2 ≤ (ev v (HX L - ∑ e : Link L, (φ e : ℂ) • (s2 L e.fst - s2 L e.snd))).re := by
  obtain ⟨f, hf, hle⟩ := flow_ex φ
  have z : ∑ x, dv φ x = 0 := by have := dv_sum φ (fun _ => (1:ℝ)); simpa using this
  have h := (I_6_proof L inferInstance hE hL).2 (dv φ) f z hf v
  have e : ∀ G : Site L → SOp L, ∑ x, (dv φ x : ℂ) • G x = ∑ e : Link L, (φ e : ℂ) • (G e.fst - G e.snd) := fun G => by
    have := dv_sum φ G; simp only [← Complex.coe_smul] at this; exact this
  rw [e, e] at h
  have m : (EX L - 1/2 * ∑ e, φ e ^ 2) * ‖v‖^2 ≤ (EX L - 1/2 * ∑ x, dv φ x * f x) * ‖v‖^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  exact ⟨m.trans h.1, m.trans h.2⟩
#print axioms flow
end FH.HX
