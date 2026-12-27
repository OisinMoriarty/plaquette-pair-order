/-
The two shared time cells of item 6, now for the full mixed derivative
coefficients. These are complex numbers after restricting the jumping
times and sampling the density legs, before the spatial contractions.
-/
import FH.J86D_Rows

open FH.HI FH.J86
noncomputable section
namespace FH.J86D

abbrev Mixed (L J : ℕ) := Hit L J → Hit L J → HI.Site L → HI.Site L → ℂ

variable {L J : ℕ} [NeZero L] {α : Type*} {K K' : Table L J}
    {f : Link L → HI.Site L → ℝ} {G : Mixed L J} {D C δ : ℝ}

/-- At i=(bond,t), j=(bond,s), the leg at y is in the kernel based at i
and sampled at the time of j. The leg at x has the reverse convention.
No factorization of the already integrated coefficients is needed. -/
structure Valid (K K' : Table L J) (D : ℝ) (G : Mixed L J) : Prop where
  sy : ∀ i j x, ZeroLeg (fun y => G i j y x)
  sx : ∀ i j y, ZeroLeg (G i j y)
  size : ∀ i j ξ ξ', ‖G i j (i.1.1 + ξ) (j.1.1 + ξ')‖ ≤
    D * (K i (ξ,j.2) * K' j (ξ',i.2))

def block (f : Link L → HI.Site L → ℝ) (G : Mixed L J) (i j : Hit L J) : ℂ :=
  ∑ y, ∑ x, (f j.1 y : ℂ) * G i j y x * (f i.1 x : ℂ)

def contract (f : Link L → HI.Site L → ℝ) (G : Mixed L J) : ℂ :=
  ∑ i, ∑ j, block f G i j

theorem Valid.anchor (h : Valid K K' D G) (f : Link L → HI.Site L → ℝ) (i j : Hit L J) :
    block f G i j = ∑ ξ, ∑ ξ',
       ((f j.1 (i.1.1 + ξ) : ℂ) - f j.1 i.1.1) *
         G i j (i.1.1 + ξ) (j.1.1 + ξ') * ((f i.1 (j.1.1 + ξ') : ℂ) - f i.1 j.1.1) := by
  have e := ZeroLeg.two (K := G i j) (h.sy i j) (h.sx i j)
    (fun y => (f j.1 y : ℂ)) (fun x => (f i.1 x : ℂ))
    (f j.1 i.1.1) (f i.1 j.1.1)
  refine e.trans (Eq.symm ?_)
  refine Fintype.sum_equiv (Equiv.addLeft i.1.1) _ _ fun ξ => ?_
  exact Fintype.sum_equiv (Equiv.addLeft j.1.1) _ _ fun ξ' => rfl

theorem Valid.block_norm (h : Valid K K' D G) (f : Link L → HI.Site L → ℝ) (i j : Hit L J) :
    ‖block f G i j‖ ≤ D * (cost K f i j * cost K' f j i) := by
  rw [h.anchor]
  unfold cost
  rw [Finset.sum_mul, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ' _ => ?_)
  rw [norm_mul, norm_mul, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.size i j ξ ξ') (abs_nonneg _)) (abs_nonneg _)).trans ?_
  unfold diff
  exact le_of_eq (by ring)

theorem Valid.norm (h : Valid K K' D G) (f : Link L → HI.Site L → ℝ) :
    ‖contract f G‖ ≤ D * crossed K K' f := by
  unfold contract crossed
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h.block_norm f i j)

theorem finite_norm {B : Book L J α} (hb : B.H8 4 δ) (hδ : 0 ≤ δ) (hf : Columns f C)
    (hC : 0 ≤ C) (hD : 0 ≤ D) {s t : Finset α} (h : Valid (table B s) (table B t) D G) :
    ‖contract f G‖ ≤ D * (128 * C ^ 2 * δ ^ 2 * (Nn L * J)) :=
  (h.norm f).trans (mul_le_mul_of_nonneg_left (finite_cross hb hδ hf hC s t) hD)

/-- A positive deterministic bound for one pair of support labels. -/
def pairBudget (B : Book L J α) (f : Link L → HI.Site L → ℝ) (p : α × α) : ℝ :=
  crossed (entry B p.1) (entry B p.2) f

theorem pairBudget_nn (B : Book L J α) (f : Link L → HI.Site L → ℝ) (p : α × α) :
    0 ≤ pairBudget B f p := by
  have hc (a : α) (i j : Hit L J) : 0 ≤ cost (entry B a) f i j :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (entry_nonneg _ _ _ _) (abs_nonneg _)
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hc _ _ _) (hc _ _ _)

theorem cost_table (B : Book L J α) (s : Finset α) (f : Link L → HI.Site L → ℝ)
    (i j : Hit L J) : cost (table B s) f i j = ∑ a ∈ s, cost (entry B a) f i j := by
  unfold cost table
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

/-- Exact redistribution over label pairs. Neither the two current
indices nor the two density labels are identified. -/
theorem crossed_rectangle (T : α → Table L J) (s t : Finset α)
    (f : Link L → HI.Site L → ℝ)
    (S U : Table L J)
    (hs : ∀ i j, cost S f i j = ∑ a ∈ s, cost (T a) f i j)
    (ht : ∀ i j, cost U f i j = ∑ b ∈ t, cost (T b) f i j) :
    ∑ p ∈ s ×ˢ t, crossed (T p.1) (T p.2) f = crossed S U f := by
  unfold crossed
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs i j, ht j i, Finset.sum_product, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum t (fun b => cost (T b) f j i) (cost (T a) f i j)).symm

theorem budget_rectangle (B : Book L J α) (s t : Finset α) (f : Link L → HI.Site L → ℝ) :
    ∑ p ∈ s ×ˢ t, pairBudget B f p = crossed (table B s) (table B t) f :=
  crossed_rectangle (entry B) s t f _ _ (cost_table B s f) (cost_table B t f)

/-- Every finite selection, not necessarily a product of finite selections. -/
theorem budget_finite {B : Book L J α} (hb : B.H8 4 δ) (hδ : 0 ≤ δ)
    (hf : Columns f C) (hC : 0 ≤ C) (u : Finset (α × α)) :
    ∑ p ∈ u, pairBudget B f p ≤ 128 * C ^ 2 * δ ^ 2 * (Nn L * J) := by
  classical
  refine (Finset.sum_le_sum_of_subset_of_nonneg (s := u) Finset.subset_product
    (fun _ _ _ => pairBudget_nn B f _)).trans ?_
  rw [budget_rectangle]
  exact finite_cross hb hδ hf hC _ _

theorem budget_series {B : Book L J α} (hb : B.H8 4 δ) (hδ : 0 ≤ δ)
    (hf : Columns f C) (hC : 0 ≤ C) :
    Summable (pairBudget B f) ∧
      ∑' p, pairBudget B f p ≤ 128 * C ^ 2 * δ ^ 2 * (Nn L * J) := by
  have he := budget_finite hb hδ hf hC
  have hs : Summable (pairBudget B f) := summable_of_sum_le (pairBudget_nn B f) he
  exact ⟨hs, hs.tsum_le_of_sum_le he⟩

theorem finite_labels {B : Book L J α} (hb : B.H8 4 δ) (hδ : 0 ≤ δ)
    (hf : Columns f C) (hC : 0 ≤ C) (hD : 0 ≤ D) (u : Finset (α × α))
    (G : α × α → Mixed L J)
    (hG : ∀ p ∈ u, Valid (entry B p.1) (entry B p.2) D (G p)) :
    ∑ p ∈ u, ‖contract f (G p)‖ ≤ D * (128 * C ^ 2 * δ ^ 2 * (Nn L * J)) := by
  refine (Finset.sum_le_sum fun p hp => (hG p hp).norm f).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (budget_finite hb hδ hf hC u) hD

/-- Absolute summability is proved from H8 even for general label types. -/
theorem labels {B : Book L J α} (hb : B.H8 4 δ) (hδ : 0 ≤ δ)
    (hf : Columns f C) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (G : α × α → Mixed L J)
    (hG : ∀ p, Valid (entry B p.1) (entry B p.2) D (G p)) :
    Summable (fun p => ‖contract f (G p)‖) ∧
      ‖∑' p, contract f (G p)‖ ≤ D * (128 * C ^ 2 * δ ^ 2 * (Nn L * J)) := by
  have hp (u : Finset (α × α)) := finite_labels hb hδ hf hC hD u G (fun p _ => hG p)
  have hs : Summable (fun p => ‖contract f (G p)‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hp
  exact ⟨hs, (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_le hp)⟩
end FH.J86D

#print axioms FH.J86D.Valid.anchor
#print axioms FH.J86D.Valid.block_norm
#print axioms FH.J86D.Valid.norm
#print axioms FH.J86D.finite_norm
#print axioms FH.J86D.pairBudget_nn
#print axioms FH.J86D.cost_table
#print axioms FH.J86D.crossed_rectangle
#print axioms FH.J86D.budget_rectangle
#print axioms FH.J86D.budget_finite
#print axioms FH.J86D.budget_series
#print axioms FH.J86D.finite_labels
#print axioms FH.J86D.labels
