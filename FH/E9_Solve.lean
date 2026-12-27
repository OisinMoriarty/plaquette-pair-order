/-
FH.E9_Solve. A weak divergence-free solution for every regularized problem.
-/
import FH.E9_Dirichlet
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}

theorem open_box (R : ℝ) (x : V) : IsOpen (Qs R x) := by
  simp only [Qs,Set.setOf_forall]
  exact isOpen_iInter_of_finite (fun i =>
    isOpen_lt (((continuous_apply i).sub continuous_const).abs) continuous_const)

theorem box_sub (h : s ≤ R) (x : V) : Qs s x ⊆ Qs R x :=
  fun _ e i => (e i).trans_le h

structure Solution (U : Set V) (A : V → V) (u : V → ℝ) (P : V → V) : Prop where
  weak : W12 U u P
  free : DivFree U (fun x => A (P x))

theorem solve (h : Law C F A t L) (hp : W12 (Qs R x) u P) (hr : 0 < R) :
    ∃ v G, Solution (Qs R x) A v G ∧ action (Qs R x) F G ≤ action (Qs R x) F P ∧
      ∀ J, L2v (Qs R x) J → DivFree (Qs R x) J → ip (Qs R x) J G = ip (Qs R x) J P := by
  obtain ⟨m,low,φ,hφ,k,a⟩ := near_min h hp.gr
  obtain ⟨v,G,hg,lim⟩ := grad_limit (open_box R x).measurableSet (box_bound x)
    (add_pos_of_nonneg_of_pos (abs_nonneg _) hr) hp hφ a
  have e := tendsto_nhds_unique k (lim.cost (fun n => fit hp.gr (hφ n)) hg.gr h)
  subst m
  have b := low _ (zero_test _)
  rw [shift_zero] at b
  exact ⟨v,G,⟨hg,first_variation h hg.gr (lower_limit h hp.gr hφ hg.gr lim low)⟩,b,
    fun _ j d => boundary hp.gr hφ hg.gr lim j d⟩

/-- Uniform gradient growth on the strictly monotone problems. -/
def InteriorGrowth (C K ε : ℝ) :=
  ∀ (F : V → ℝ) (A : V → V) (t L : ℝ), Law C F A t L →
    ∀ x R, 0 < R → ∀ u P, Solution (Qs R x) A u P →
      ∀ s, 0 < s → s ≤ R →
      en (Qs s x) P ≤ K*(s/R)^(2+ε)*en (Qs R x) P

#print axioms solve
end FHE.Interior
