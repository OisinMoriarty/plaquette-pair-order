/-
The marked families include exactly one additional test per selected
slot and count each kept premium once. Omissions can only raise the
product of test probabilities.
-/
import FH.P84R_Lanes
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
variable {P : Params} {L J ℓ j : ℕ} {ρ δ : ℝ} {w : World}
    {e : FHG.Flag} {R Fl : List FHG.Flag}
namespace Pick
variable (p : Pick P L J ℓ ρ R)

theorem bundle_perm (δ : ℝ) (Fl : List FHG.Flag) (j : ℕ) :
    (p.bundle δ Fl j).Perm ((p.event j).toList ++ p.row δ Fl j) := by
  have t : (flatten (pieces L ℓ) (p.lanes δ Fl j)).Perm (p.row δ Fl j) :=
    distributed _ _ _ (fun _ _ => solid_subset _ _ (address_mem ..))
  refine List.Perm.trans ?_ (List.Perm.append_left _ t)
  apply List.perm_iff_count.mpr
  intro e
  let g (i : Index) := List.count e (p.lanes δ Fl j i)
  have z : (List.count e ∘ enrich (p.event j) (p.lanes δ Fl j)) =
      fun i => (if i = corners then List.count e (p.event j).toList else 0) + g i := by
    funext i
    by_cases h : i = corners <;> simp [enrich,h,g]
  rw [bundle,family,List.count_append,flatten,flatten,List.count_flatMap,List.count_flatMap,
    ← List.sum_toFinset _ (Finset.nodup_toList _),← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset,z,Finset.sum_add_distrib,Finset.sum_ite_eq',
    if_pos (solid_subset _ _ corner_mem)]
  rfl

theorem event_prod (d : 0 < δ) (u : δ < 1) {M : Type} [CommMonoid M] (g : FHG.Flag → M) :
    (∏ j ∈ p.marks δ, ((p.event j).toList.map g).prod) =
      ∏ i ∈ p.group, g (R.get i) := by
  rw [← Finset.prod_subset (p.kept d u) (f:=fun j => ((p.event j).toList.map g).prod)
    (by intro j _ t;simp [event,t])]
  unfold indices
  rw [Finset.prod_image p.solo]
  refine Finset.prod_congr rfl (fun i m => ?_)
  have h : timeslot L R i ∈ p.indices := Finset.mem_image_of_mem _ m
  have a : p.rep h = i := p.solo (p.rep_spec h).1 m (p.rep_spec h).2
  simp [event,h,a]

theorem bundle_prod (d : 0 < δ) (u : δ < 1)
    (z : ∀ e ∈ Fl, p.slot δ e ∈ p.marks δ) {M : Type} [CommMonoid M] (g : FHG.Flag → M) :
    (∏ j ∈ p.marks δ, ((p.bundle δ Fl j).map g).prod) =
      ((p.keep δ Fl).map g).prod * ∏ i ∈ p.group, g (R.get i) := by
  simp only [((p.bundle_perm δ Fl _).map g).prod_eq,List.map_append,List.prod_append]
  rw [Finset.prod_mul_distrib,p.event_prod d u,mul_comm]
  exact congrArg (· * _) (bin_prod _ _ _ (fun e h => z e (p.mem_keep.mp h).1) g)

theorem test_loss (d : 0 < δ) (u : δ < 1)
    (z : ∀ e ∈ Fl, p.slot δ e ∈ p.marks δ)
    (g : FHG.Flag → ℝ≥0∞) (h : ∀ e, g e ≤ 1) :
    (Fl.map g).prod * (R.map g).prod ≤
      ∏ j ∈ p.marks δ, ((p.bundle δ Fl j).map g).prod := by
  rw [p.bundle_prod d u z]
  exact mul_le_mul' (filter_loss g Fl h _) (pick_loss g R h _)

end Pick

def dispensed (Fl : List FHG.Flag) := (Fl.map fun e => e.rho*e.r^(3/2:ℝ)).sum

namespace Situated
variable {p : Pick w.P w.L w.J ℓ w.ρ R} (a : Situated w p δ Fl)

include a in
theorem premium_eq (j : ℕ) :
    dispensed (p.bundle δ Fl j) = premium (p.row δ Fl j) := by
  have t : dispensed (p.event j).toList = 0 := by
    cases h : p.event j with
    | none => simp [dispensed]
    | some e =>
      obtain ⟨i,_,_,rfl⟩ := p.event_some h
      have y : (R.get i).rho = 0 := by rw [p.tests.test _ (List.get_mem R i)];rfl
      simp only [dispensed,Option.toList_some,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,y,zero_mul,zero_add]
  unfold dispensed at t ⊢
  rw [((p.bundle_perm δ Fl j).map _).sum_eq,List.map_append,List.sum_append,t,zero_add]
  exact congrArg List.sum (List.map_congr_left fun e m =>
    by rw [a.coef e (p.mem_keep.mp (bin_mem.mp m).1).1,one_mul])

include a in
theorem cost_eq :
    premium Fl = premium (p.lost δ Fl) + ∑ j ∈ p.marks δ, dispensed (p.bundle δ Fl j) := by
  simp only [a.premium_eq]
  rw [p.price_split δ Fl,add_comm]
  exact congrArg (_ + ·) (bin_sum _ _ _
    (fun e h => a.mark e (p.mem_keep.mp h).1) (fun e => e.r^(3/2:ℝ))).symm

#print axioms Pick.bundle_perm
#print axioms Pick.event_prod
#print axioms Pick.bundle_prod
#print axioms Pick.test_loss
#print axioms premium_eq
#print axioms cost_eq
end Situated
end FH.P84R
