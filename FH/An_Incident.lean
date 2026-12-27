/-
FH.An_Incident. The complete incoming and outgoing sums at every central copy. Each original incidence has exactly one representative in the five-copy window.
-/
import FH.An_Bound
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHG.Anchor
open FH
open Classical
variable {d J : ℕ} {G : FHG.Graph} {Q : Box}
attribute [local irreducible] FHG.cps
set_option maxRecDepth 6000
theorem in_two {a : Copy} (h : a ∈ cps 1) : a ∈ keys := by
  rw [R4.mem_cps (by norm_num)] at h ⊢
  omega

theorem difference {a x : Copy} (h : a ∈ cps 1) (k : x ∈ cps 1) : a-x ∈ keys := by
  rw [R4.mem_cps (by norm_num)] at h k ⊢
  simp only [Prod.fst_sub,Prod.snd_sub]
  omega

theorem sum_one {A : Type} [AddCommMonoid A] (G : FHG.Graph) {a x : Copy}
    (h : a ∈ cps 1) (k : x ∈ cps 1) (v u : Fin G.N) (r : A) :
    (∑ i : Index, if ix G (keys.get i + x) v = ix G a u then r else 0) =
      if v = u then r else 0 := by
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp (difference h k)
  have e (i : Index) : ix G (keys.get i + x) v = ix G a u ↔ i = j ∧ v = u := by
    rw [unique_addr G (in_two h),← eq_sub_iff_add_eq,← hj,nd2.get_inj_iff]
  rw [Finset.sum_eq_single j]
  · simp only [e,true_and]
  · exact fun i _ hi => if_neg (fun w => hi ((e i).mp w).1)
  simp

theorem ends {A : Type} [AddCommMonoid A] (hg : FHG.GraphOkT d J G) (p : Rooted G)
    {a : Copy} (h : a ∈ cps 1) (v : Fin G.N)
    (b : Bool) (f : Fin (liftWindow d J G).E → A) (g : Fin G.E → A)
    (e : ∀ (j : Index) (i : Fin G.E), f (label G j i) = g i) :
    let L := liftWindow d J G
    (∑ l, if (if b then (L.edge l).hd else (L.edge l).tl) = ix G a v then f l else 0) =
      ∑ i, if (if b then (G.edge i).hd else (G.edge i).tl) = v then g i else 0 := by
  let F : Fin (keys.length * G.E) → A := fun l =>
    if (if b then ((liftWindow d J G).edge l).hd else ((liftWindow d J G).edge l).tl) = ix G a v then f l else 0
  change ∑ i, F i = _
  rw [← Equiv.sum_comp finProdFinEquiv F,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨u,t⟩ := nearby hg p i
  have c (j : Index) := step_pair d J G j i
  dsimp only at c
  cases b
  · refine Eq.trans (b := ∑ j : Index, if ix G (keys.get j + offset d J (G.edge i).tl₀)
        (G.edge i).tl = ix G a v then g i else 0) ?_ (sum_one G h u _ _ _)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [F,← show label G j i = finProdFinEquiv (j,i) from rfl, Bool.false_eq_true,if_false,
      (c j).1,e]
  · refine Eq.trans (b := ∑ j : Index, if ix G (keys.get j + offset d J (G.edge i).hd₀)
        (G.edge i).hd = ix G a v then g i else 0) ?_ (sum_one G h t _ _ _)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [F,← show label G j i = finProdFinEquiv (j,i) from rfl,if_true,(c j).2.1,e]
#print axioms sum_one
#print axioms ends
end FHG.Anchor
