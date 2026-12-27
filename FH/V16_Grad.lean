/- A zero-mean primitive converges by the sharp Poincare inequality. -/
import FH.V16_Budget
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace FHE.V16
open FHE
variable {q : V → ℝ} {cq Cq N σ C D ε η c d t a b y : ℝ} {lam : ℝ≥0∞}
  {J p r U : V → V} {u v ψ φ g : V → ℝ} {ℓ : (V → ℝ) → ℝ}

def Strong (s : ℕ → V → V) (p : V → V) :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, Real.sqrt (en Q fun x => s n x - p x) ≤ ε

theorem grad_closed {s : ℕ → V → V} (hw : ∀ n, ∃ u, W12 Q u (s n))
    (hc : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, Real.sqrt (en Q fun x => s n x - s m x) ≤ ε) :
    ∃ u p, W12 Q u p ∧ Strong s p := by
  choose u hu using hw
  obtain ⟨p,l,hp⟩ := L2_complete (fun n => (hu n).gr) hc
  let v (n : ℕ) (x : V) := u n x - ∫ y in Q, u n y
  have hv (n) : W12 Q (v n) (s n) := (hu n).shift _
  have cp : 0 ≤ CP := Real.sqrt_nonneg _
  obtain ⟨w,j,b⟩ := L2s_complete (fun n => (hv n).fn) (by
    intro ε e
    obtain ⟨K,z⟩ := hc (ε/(CP+1)) (by positivity)
    refine ⟨K,fun n hn m hm => ?_⟩
    have d := (hv n).sub (hv m)
    have eq : ∫ x in Q, (v n x-v m x) = 0 := by
      rw [integral_sub (L2s_int (hv n).fn) (L2s_int (hv m).fn),mean0 (hu n),mean0 (hu m),sub_zero]
    refine (sc_h1 _ _).trans ((h1_CP d eq).trans ?_)
    have b := (le_div_iff₀ (by positivity : 0 < CP+1)).mp (z n hn m hm)
    nlinarith [Real.sqrt_nonneg (en Q fun x => s n x - s m x)])
  exact ⟨w,p,W12_closed hv j l b hp,hp⟩

#print axioms grad_closed
end FHE.V16
