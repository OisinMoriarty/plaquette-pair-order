import FH.CT_Hop
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]

namespace Frame

variable {s t : FHG.Shape} {a : Frame s.V t.V}
    {R : Matrix (s.V → Loc) (t.V → Loc) ℂ} {b : SBas D}
    {p : (s.V → Loc) × (s.V → Loc)} {q : (t.V → Loc) × (t.V → Loc)}
    {α β : s.V → b.Λ} {α' β' : t.V → b.Λ}

lemma phase_cut {X : Finset s.V} (hD : D.Good)
    (h : vac D X p.1 ≠ 0) (g : vac D X p.2 ≠ 0) :
    Ks s p = ∏ x ∈ X, ∏ y ∈ X, if ord s y < ord s x then
      (-1:ℂ) ^ (pL (p.1 x) * pL (p.2 y)) else 1 := by
  unfold Ks
  rw [← Finset.prod_subset (Finset.subset_univ X) (f:=fun x =>
    ∏ y, if ord s y < ord s x then (-1:ℂ) ^ (pL (p.1 x) * pL (p.2 y)) else 1)]
  · refine Finset.prod_congr rfl fun x _ => (Finset.prod_subset (Finset.subset_univ _) ?_).symm
    intro y _ hy
    have e : pL (p.2 y) = 2 := outside g hD y hy
    split
    · rw [e,mul_comm, pow_mul]; norm_num
    · rfl
  · intro x _ hx
    have e : pL (p.1 x) = 2 := outside h hD x hx
    refine Finset.prod_eq_one fun y _ => ?_
    split
    · rw [e,pow_mul]; norm_num
    · rfl

lemma phase_eq (hD : D.Good) (h : a.Ordered (ord s) (ord t))
    (hn : (a.R D ⊗ₖ a.R D) p q ≠ 0) : Ks s p = Ks t q := by
  change a.R D p.1 q.1 * a.R D p.2 q.2 ≠ 0 at hn
  obtain ⟨e,f,g⟩ := good (left_ne_zero_of_mul hn)
  obtain ⟨e',f',g'⟩ := good (right_ne_zero_of_mul hn)
  rw [phase_cut hD f f', phase_cut hD g g',a.prod]
  refine Finset.prod_congr rfl fun x hx => ?_
  rw [a.prod]
  exact Finset.prod_congr rfl fun y hy => by simp only [h y hy x hx,e x hx,e' y hy]
end Frame

#print axioms Frame.phase_eq
end FH.CT
