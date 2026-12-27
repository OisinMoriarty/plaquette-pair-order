/- Almost optimal gradients with bounded energy. No obstacle maximizer is assumed. -/
import FH.V16_Budget
open MeasureTheory Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
namespace FHE.V16
open FHE
variable {q : V → ℝ} {cq Cq N σ C D ε η c d t a b y : ℝ} {lam : ℝ≥0∞}
  {J p r U : V → V} {u v ψ φ g : V → ℝ} {ℓ : (V → ℝ) → ℝ}

def Near (q : V → ℝ) (J : V → V) (ε : ℝ) (p : V → V) :=
  (∃ u, W12 Q u p) ∧ price q J ≤ work q J p + ε

theorem Budget.seek (h : Budget q ℓ σ lam J) (hd : Dat q cq Cq ℓ N σ)
    (hl : lam ≠ 0) (e : 0 < ε) : ∃ p, Near q J ε p := by
  by_contra! b
  have u : (Cl q ℓ σ lam).toReal ≤ (Cl q ℓ σ lam).toReal - ε := by
    refine (E_15_3_proof q cq Cq ℓ N σ hd lam hl).2.1.2 ?_
    rintro _ ⟨ψ,t,rfl⟩
    by_contra! v
    refine b (grad ψ) ⟨⟨ψ,t.Kl.1⟩,?_⟩
    unfold Jo at v
    unfold work
    linarith [h.strict ψ t]
  linarith

theorem Near.reg (h : Near q J ε p) : L2v Q p := h.1.choose_spec.gr

theorem Near.control (h : Near q J ε p) (hq : E1 q cq Cq) (hJ : L2v Q J) (e : ε ≤ 1) :
    en Q p ≤ (en Q J + 2*cq)/cq^2 := by
  have a := (le_abs_self _).trans (cs hJ h.reg)
  have y := h.2
  have b := qint_lo Sob_proof hq h.reg
  have c := hq.pos
  unfold work at y
  have z : cq * en Q p ≤ Real.sqrt (en Q J) * Real.sqrt (en Q p) + 1 := by
    linarith [price_nn hq J]
  rw [le_div_iff₀ (by positivity)]
  have x := Real.sq_sqrt (en_nn Q p)
  have d := Real.sq_sqrt (en_nn Q J)
  have u := sq_nonneg (cq * Real.sqrt (en Q p) - Real.sqrt (en Q J))
  nlinarith [mul_le_mul_of_nonneg_left z c.le,congrArg (fun y => cq^2*y) x]

#print axioms Budget.seek
#print axioms Near.control
end FHE.V16
