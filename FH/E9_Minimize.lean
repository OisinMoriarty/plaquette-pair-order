/-
FH.E9_Minimize. Minimization over smooth zero-boundary perturbations, with a quantitative Cauchy estimate.
-/
import FH.E9_Action
import FH.E9_Poincare
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}

def shift (P : V → V) (f : V → ℝ) := fun x => P x + grad f x

theorem shift_zero (P : V → V) : shift P (fun _ => 0) = P := by
  ext x i;simp [shift,zero_grad]

theorem fit (h : L2v U P) (hf : Test U f) : L2v U (shift P f) := h.add hf.gr₂

theorem mid_shift (hf : Test U f) (hu : Test U u) :
    (fun x => (1/2:ℝ) • shift P f x + (1/2:ℝ) • shift P u x) =
    shift P (fun x => (1/2:ℝ)*(f x+u x)) := by
  funext x i
  simp only [shift,grad_times (hf.1.add hu.1),grad_plus hf.1 hu.1,
    Pi.smul_apply,Pi.add_apply,smul_eq_mul];ring

def lower (U : Set V) (F : V → ℝ) (P : V → V) (m : ℝ) :=
  ∀ f, Test U f → m ≤ action U F (shift P f)

def Cauchy₂ (U : Set V) (S : ℕ → V → V) :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ j ≥ N, Real.sqrt (en U fun x => S n x - S j x) ≤ ε

theorem near_min (h : Law C F A t L) (hp : L2v U P) :
    ∃ m, lower U F P m ∧ ∃ φ : ℕ → V → ℝ, (∀ n, Test U (φ n)) ∧
    Tendsto (fun n => action U F (shift P (φ n))) atTop (𝓝 m) ∧ Cauchy₂ U (fun n => shift P (φ n)) := by
  let J := fun f => action U F (shift P f)
  let S := J '' {f | Test U f}
  have hn : S.Nonempty := ⟨_,_,zero_test U,rfl⟩
  have hb : BddBelow S := ⟨0,by
    rintro _ ⟨f,hf,rfl⟩
    exact integral_nonneg (fun _ => h.data.nn _)⟩
  let m := sInf S
  have low : lower U F P m := fun f hf => csInf_le hb ⟨f,hf,rfl⟩
  have k : ∀ n : ℕ, ∃ f, Test U f ∧ J f < m+1/(n+1) := by
    intro n
    have ht : m < m+1/((n:ℝ)+1) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨_,⟨f,hf,rfl⟩,e⟩ := exists_lt_of_csInf_lt hn ht
    exact ⟨_,hf,e⟩
  choose φ hf g using k
  have v : Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨m,low,φ,hf,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using v.const_add m : Tendsto (fun n : ℕ => m+1/(n+1)) atTop (𝓝 m))
      (fun n => low _ (hf n)) (fun n => (g n).le)
  intro ε he
  have ht := h.pos
  obtain ⟨N,a⟩ := eventually_atTop.mp (v.eventually (gt_mem_nhds
    (show 0 < t/4*ε^2 by positivity)))
  refine ⟨N,?_⟩
  intro n hn' j hj
  have e := h.mid_action (fit hp (hf n)) (fit hp (hf j))
  rw [mid_shift (hf n) (hf j)] at e
  have z := low _ (((hf n).plus (hf j)).times (1/2))
  have r := g n
  have s := g j
  unfold J at r s
  refine Real.sqrt_le_iff.mpr ⟨he.le,le_of_mul_le_mul_left ?_ (show 0 < t/4 by positivity)⟩
  linarith only [e,z,r,s,a n hn',a j hj]

#print axioms near_min
end FHE.Interior
