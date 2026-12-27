/-
Two-layer site basis signs cancel against the matrix sign.
-/
import FH.CY_ZPair
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.HI FH.HR FH.P FH.PA FH.CT FH.PC Matrix
open scoped Kronecker
variable {s : FHG.Shape} {e : s.V ≃ s.V}
    {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {r : Route s s}
    {A B : M2 s} {l : Lt s} {α β : s.V → b.Λ}
    {p u : (s.V → Loc) × (s.V → Loc)}

theorem precedence_move (e : s.V ≃ s.V) (p : (s.V → Loc) × (s.V → Loc)) :
    precedence (ord s) (parSite (double e p).1) (parSite (double e p).2) =
    precedence ((ord s) ∘ e) (parSite p.1) (parSite p.2) := by
  unfold precedence
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp e]
  simp only [double,parSite,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,relocate_at,Function.comp_apply]

theorem layerOrder (p : (s.V → Loc) × (s.V → Loc)) :
    Ks s p = AR.sg (precedence (ord s) (parSite p.1) (parSite p.2)) := by
  unfold Ks precedence
  rw [z_sum]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [z_sum]
  refine Finset.prod_congr rfl fun y _ => ?_
  split
  · unfold parSite
    rw [← Nat.cast_mul,z_nat]
  exact z_0.symm

theorem sum_labels (h : (∏ x, b.u (α x) (p.1 x,p.2 x)) ≠ 0) :
    b.par ∘ α = parSite p.1 + parSite p.2 := by
  funext x
  have hx : b.u (α x) (p.1 x,p.2 x) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp h) _ (Finset.mem_univ x)
  exact (par_nz b _ _ hx).trans (Nat.cast_add _ _)

theorem ks_move (e : s.V ≃ s.V) (h : (∏ x, b.u (α x) (p.1 x,p.2 x)) ≠ 0) :
    Ks s (double e p) = AR.sg (supportSign b e α + joint e p) * Ks s p := by
  rw [layerOrder,layerOrder,precedence_move,← z_add]
  congr 1
  unfold supportSign joint spatialSign
  rw [sum_labels h,inversions_add (ord_inj s)]
  generalize inversions (ord s) e (parSite p.1) + inversions (ord s) e (parSite p.2) = w
  generalize precedence (ord s) (parSite p.1) (parSite p.2) = m
  generalize precedence (ord s ∘ e) (parSite p.1) (parSite p.2) = n
  rw [add_comm w,add_assoc (m+n),CharTwo.add_self_eq_zero,add_zero,add_comm m,
    add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem Um_move (b : SBas D) (e : s.V ≃ s.V) (α : s.V → b.Λ)
    (p : (s.V → Loc) × (s.V → Loc)) :
    Um b s (relocate e α) (double e p) = AR.sg (supportSign b e α + joint e p) * Um b s α p := by
  unfold Um
  have hu : (∏ x, b.u (relocate e α x) ((double e p).1 x,(double e p).2 x)) =
      ∏ x, b.u (α x) (p.1 x,p.2 x) := by
    rw [← Equiv.prod_comp e]
    simp only [double,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,relocate_at]
  rw [hu]
  by_cases h : (∏ x, b.u (α x) (p.1 x,p.2 x)) = 0
  · simp [h]
  rw [ks_move e h,mul_assoc,StarMul.star_mul,z_star,mul_comm]

#print axioms Um_move
end FH.CY.GT
