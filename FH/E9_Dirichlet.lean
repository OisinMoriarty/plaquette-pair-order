/-
FH.E9_Dirichlet. The limiting weak pair, natural Euler equation and preservation of the boundary pairing.
-/
import FH.E9_Strong
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}
variable {S : ℕ → V → V} {φ : ℕ → V → ℝ} {m : ℝ}

theorem grad_limit (hU : MeasurableSet U) (hb : ∀ z ∈ U, |z 0| ≤ R) (hr : 0 < R)
    (hp : W12 U u P) (hf : ∀ n, Test U (φ n))
    (h : Cauchy₂ U (fun n => shift P (φ n))) :
    ∃ v G, W12 U v G ∧ Strong U (fun n => shift P (φ n)) G := by
  obtain ⟨G,hG,eg⟩ := L2_complete (fun n => fit hp.gr (hf n)) h
  have full := fun n => hp.plus (hf n).weak₂
  have cau : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ j ≥ N,
      Real.sqrt (∫ x in U, (u x+φ n x-(u x+φ j x))^2) ≤ ε := by
    intro ε he
    obtain ⟨N,a⟩ := h (ε/(2*R)) (by positivity)
    refine ⟨N,?_⟩
    intro n hn j hj
    have q := zero_poincare hU ((hf n).minus (hf j)) hb hr.le
    have w := (le_div_iff₀ (by positivity)).mp (a n hn j hj)
    simp only [shift,add_sub_add_left_eq_sub] at w
    rw [funext (grad_minus (hf n).1 (hf j).1)] at q
    simp only [add_sub_add_left_eq_sub]
    exact q.trans ((mul_comm _ _).trans_le w)
  obtain ⟨v,hv,ev⟩ := scalar_complete (fun n => (full n).fn) cau
  exact ⟨v,G,closed_pair full hv hG ev eg,strong_of eg⟩

theorem first_variation (h : Law C F A t L) (hg : L2v U G) (hl : lower U F G (action U F G)) :
    DivFree U (fun x => A (G x)) := by
  intro f hf
  have h0 := mul_nonneg (add_nonneg h.bound.le zero_le_one) (en_nn U (grad f))
  refine lin_zero (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h0) ?_
  intro a
  have k := (hl _ (hf.times a)).trans (h.bounds hg (fit hg (hf.times a))).2
  simp only [shift,grad_times hf.1,add_sub_cancel_left] at k
  rw [ip_smul,show en U (fun x => a • grad f x) = a^2*en U (grad f) by
    unfold en;simp_rw [sq_smul];rw [integral_const_mul]] at k
  linarith only [k]

theorem lower_limit (h : Law C F A t L) (hp : L2v U P) (hf : ∀ n, Test U (φ n))
    (hg : L2v U G) (lim : Strong U (fun n => shift P (φ n)) G)
    (hm : lower U F P m) : lower U F G m := by
  intro f t
  have l := lim.change (grad f)
  refine ge_of_tendsto (l.cost (fun n => (fit hp (hf n)).add t.gr₂)
    (hg.add t.gr₂) h) (Eventually.of_forall fun n => ?_)
  have k := hm _ ((hf n).plus t)
  unfold shift at k
  simpa only [shift,grad_plus (hf n).1 t.1,add_assoc] using k

theorem boundary (hp : L2v U P) (hf : ∀ n, Test U (φ n))
    (hg : L2v U G) (lim : Strong U (fun n => shift P (φ n)) G)
    (hj : L2v U J) (hd : DivFree U J) : ip U J G = ip U J P := by
  have g := lim.inner (fun n => fit hp (hf n)) hg hj
  refine tendsto_nhds_unique g (tendsto_const_nhds.congr fun n => ?_)
  change ip U J P = ip U J (fun x => P x + grad (φ n) x)
  rw [ip_add hj hp (hf n).gr₂,hd _ (hf n),add_zero]

#print axioms first_variation
#print axioms grad_limit
#print axioms boundary
end FHE.Interior
