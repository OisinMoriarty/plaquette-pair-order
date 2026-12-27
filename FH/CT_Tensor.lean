import FH.CT_Vacuum
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]

namespace Frame
variable {a : Frame S T} {b : SBas D} {α : S → b.Λ} {α' : T → b.Λ}

lemma tau_sum (h : States b a α α') (t t' : T → Loc) (x : S) :
    (∑ r : Loc × Loc, star (b.u (α x) r) * tau b a t t' x r) =
    if x ∈ a.X then star (b.u (α' (a.u x)) (t (a.u x),t' (a.u x))) else 1 := by
  by_cases hx : x ∈ a.X
  · simp [tau,hx,h.on x hx]
  · simp only [tau,if_neg hx,h.out x hx,b.ortho,if_true]

lemma tau_prod (h : States b a α α') (t t' : T → Loc) :
    (∏ x, ∑ r : Loc × Loc, star (b.u (α x) r) * tau b a t t' x r) *
      (vac D a.Y t * vac D a.Y t') = star (∏ y, b.u (α' y) (t y,t' y)) := by
  simp_rw [tau_sum h t t']
  rw [← Finset.prod_mul_prod_compl a.X,star_prod,← Finset.prod_mul_prod_compl a.Y]
  have g : (∏ x ∈ a.Xᶜ, if x ∈ a.X then star (b.u (α' (a.u x))
      (t (a.u x),t' (a.u x))) else 1) = 1 :=
    Finset.prod_eq_one fun x hx => if_neg (Finset.mem_compl.mp hx)
  rw [g,mul_one,a.prod]
  congr 1
  · exact Finset.prod_congr rfl fun x hx => if_pos hx
  · unfold vac
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun y hy => by simp [h.out' y (Finset.mem_compl.1 hy),b.he]

lemma vac_sum (h : States b a α α') (t t' : T → Loc) :
    (∑ p : (S → Loc) × (S → Loc), star (∏ x, b.u (α x) (p.1 x,p.2 x)) *
      (a.R D ⊗ₖ a.R D) p (t,t')) = star (∏ y, b.u (α' y) (t y,t' y)) := by
  rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow S (fun _ => Loc) (fun _ => Loc)),
      ← tau_prod h t t']
  rw [Fintype.prod_sum (fun x (r : Loc × Loc) => star (b.u (α x) r) * tau b a t t' x r),
      Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  change star (∏ x, b.u (α x) (r x)) * (a.R D ⊗ₖ a.R D)
    ((fun x => (r x).1), fun x => (r x).2) (t,t') = _
  rw [vacD b,star_prod,Finset.prod_mul_distrib,mul_assoc]

end Frame

#print axioms Frame.vac_sum
end FH.CT
