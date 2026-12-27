/-
The selected tests retain their actual law. One chosen placement works
for every fractional time offset, so physical node times can be avoided
after choosing the pattern.
-/
import FH.P84R_Mark
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
variable {L J k ℓ : ℕ} {ρ t δ : ℝ} {P : Params}
    {R : List FHG.Flag} {x : V3} {A : Shift}

def originTime (A : Shift) (δ : ℝ) := (A.2.2:ℝ)+δ

structure Pick (P : Params) (L J ℓ : ℕ) (ρ : ℝ) (R : List FHG.Flag) where
  grid : Grid L J P.K ℓ ρ
  tests : Retained L J ρ P.K R
  A : Shift
  ev : Even A.1 ∧ Even A.2.1 ∧ Even A.2.2
  inside : OnCover L A
  group : Finset (Fin R.length)
  many : R.length ≤ (8*P.K)^3 * group.card
  solo : Set.InjOn (timeslot L R) group
  depth : ∀ i ∈ group, ∀ δ : ℝ, 0 < δ → δ < 1 →
    Chosen P ℓ (grid.first A δ (timeslot L R i)) (R.get i)

theorem pick (p : Grid L J P.K ℓ ρ) (a : Retained L J ρ P.K R)
    (b : (P.B:ℝ)*P.K ≤ ρ) (h : 1 ≤ R.length) :
    Nonempty (Pick P L J ℓ ρ R) := by
  obtain ⟨m,count⟩ := p.popular a
  have ne : (p.fiber a m).Nonempty := by
    by_contra empty
    rw [Finset.not_nonempty_iff_eq_empty.mp empty,Finset.card_empty,mul_zero] at count
    omega
  obtain ⟨i,j⟩ := ne
  have eq : p.code a i = m := (Finset.mem_filter.mp j).2
  refine ⟨⟨p,a,origin ℓ ρ m,origin_even _ _ m,?_,p.fiber a m,count,?_,?_⟩⟩
  · rw [← eq]
    exact p.origin_ok (a.dom _ (List.get_mem _ i))
  · intro i j k l t
    exact p.unique a ((Finset.mem_filter.mp j).2.trans (Finset.mem_filter.mp l).2.symm) t
  intro i j δ d e
  have y : p.code a i = m := (Finset.mem_filter.mp j).2
  rw [← y]
  exact p.retained rfl b a i d e

namespace Pick
variable (v : Pick P L J ℓ ρ R)

def indices := v.group.image (timeslot L R)
def marks (δ : ℝ) := marked L J (originTime v.A δ) R

theorem many_indices : R.length ≤ (8*P.K)^3 * v.indices.card := by
  unfold indices
  rw [Finset.card_image_of_injOn v.solo]
  exact v.many

theorem few_marks (δ : ℝ) : (v.marks δ).card ≤ 3*R.length := marked_card .. 

theorem first_in {i : Fin R.length} (a : i ∈ v.group) (d : 0 < δ) (e : δ < 1) :
    inSlab L (originTime v.A δ) (timeslot L R i) (R.get i).x.2.2 := by
  have z := (v.depth i a δ d e).depth
    (RiskF.center_mem3 _ (by positivity))
  obtain ⟨l,r⟩ := z.2.2.2.2
  change (v.A.2.2:ℝ)+δ+timeslot L R i*L ≤ (R.get i).x.2.2 at l
  change (R.get i).x.2.2 ≤ (v.A.2.2:ℝ)+δ+timeslot L R i*L+ℓ at r
  exact ⟨l,r.trans (add_le_add le_rfl (by linarith [v.grid.high,v.grid.size] : (ℓ:ℝ) ≤ L))⟩

theorem kept (d : 0 < δ) (e : δ < 1) : v.indices ⊆ v.marks δ := by
  intro j m
  obtain ⟨i,g,rfl⟩ := Finset.mem_image.mp m
  refine v.grid.mark_of (v.grid.time_bound v.tests i) (v.first_in g d e) i 0 ?_
  simp only [Int.cast_zero,zero_mul,add_zero,sub_self,abs_zero]
  linarith [v.grid.long]

end Pick

#print axioms pick
#print axioms Pick.many_indices
#print axioms Pick.kept
end FH.P84R
