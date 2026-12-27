/-
Assign each original paid flag to its own time slot before testing
whether it fits the assigned cube.
-/
import FH.P84R_Route
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
variable {P : Params} {L J k ℓ : ℕ} {ρ δ s t u r : ℝ} {w : World}
    {x y : V3} {e : FHG.Flag} {A : Shift} {R Fl : List FHG.Flag}

def slotTime (L : ℕ) (A : Shift) (δ : ℝ) (x : V3) :=
  level L (x.2.2-originTime A δ)

def axisOne (A : Shift) (x : V3) := x.1 - xbase A
def axisTwo (A : Shift) (x : V3) := x.2.1 - ybase A
def axisTime (L : ℕ) (A : Shift) (δ : ℝ) (x : V3) :=
  offset L (x.2.2-originTime A δ)

def which (ℓ : ℕ) (z : ℝ) : ℕ := if z < ℓ then 0 else 1
def address (L ℓ : ℕ) (A : Shift) (δ : ℝ) (x : V3) : Index :=
  (which ℓ (axisOne A x),which ℓ (axisTwo A x),which ℓ (axisTime L A δ x))

theorem which_mem (ℓ z) : which ℓ z ∈ largeAxes := by
  unfold which
  split <;> simp [largeAxes]

theorem address_mem (L ℓ A δ x) : address L ℓ A δ x ∈ solid :=
  Finset.mem_product.mpr ⟨which_mem ..,Finset.mem_product.mpr ⟨which_mem ..,which_mem ..⟩⟩

namespace Charted
theorem times (h : Charted L J A δ x) :
    0 ≤ x.2.2-originTime A δ ∧ x.2.2-originTime A δ < J :=
  ⟨sub_nonneg.mpr h.2.2.1,by linarith only [h.2.2.2]⟩

theorem valid (h : Charted L J A δ x) (p : Grid L J k s ρ) :
    slotTime L A δ x < J/L := p.level_lt h.times.1 h.times.2

theorem coords (h : Charted L J A δ x) (p : Grid L J k s ρ) :
    (0 ≤ axisOne A x ∧ axisOne A x < (L:ℝ)) ∧
    (0 ≤ axisTwo A x ∧ axisTwo A x < (L:ℝ)) ∧
    0 ≤ axisTime L A δ x ∧ axisTime L A δ x < (L:ℝ) := by
  unfold axisOne axisTwo
  exact ⟨⟨sub_nonneg.mpr h.1.1,by linarith only [h.1.2]⟩,
    ⟨sub_nonneg.mpr h.2.1.1,by linarith only [h.2.1.2]⟩,p.offset_mem h.times.1⟩

theorem at_slot (h : Charted L J A δ x) (p : Grid L J k s ρ) :
    inSlab L (originTime A δ) (slotTime L A δ x) x.2.2 := by
  obtain ⟨a,b⟩ := (h.coords p).2.2
  unfold axisTime offset at a b
  unfold slotTime
  constructor <;> linarith

theorem marked_slot (h : Charted L J A δ x) (p : Grid L J k s ρ)
    (q : ¬Far L J R x (30*ρ)) :
    slotTime L A δ x ∈ marked L J (originTime A δ) R := by
  by_contra m
  exact q ((p.outside (x:=x) (h.valid p) (h.at_slot p) m).mono (by linarith [p.long]))
end Charted

theorem near_copy (h : ¬Far L J R x r) (q : Shift) :
    ¬Far L J R (move L J q x) r := by
  obtain ⟨e,m,j,z⟩ := Far.covered h
  have i := (move_box L J q).mpr z
  rw [move_add] at i
  exact fun k => k e m ⟨_,i⟩

structure Situated (w : World) (p : Pick w.P w.L w.J ℓ w.ρ R) (δ : ℝ)
    (Fl : List FHG.Flag) : Prop where
  scale : ∀ e ∈ Fl, w.r₀ ≤ e.r ∧ e.r ≤ w.rm
  chart : ∀ e ∈ Fl, Charted w.L w.J p.A δ e.x
  mark : ∀ e ∈ Fl, slotTime w.L p.A δ e.x ∈ p.marks δ
  disj : Fl.Pairwise fun e f => Disjoint (Q3 e.x (16*e.r)) (Q3 f.x (16*f.r))
  coef : ∀ e ∈ Fl, e.rho = 1
  law : ∀ e ∈ Fl, ∑' ph,e.law ph = 1

namespace State
variable (a : State w) (p : Pick w.P w.L w.J ℓ w.ρ a.R)

def batch (δ : ℝ) := a.Fl.map (routed w.L w.J p.A δ)

theorem situated (g : a.Gathered) (δ : ℝ) : Situated w p δ (a.batch p δ) := by
  have h : 0 < w.L := by have := p.grid.Lpos;omega
  constructor
  · intro e m
    obtain ⟨f,k,rfl⟩ := List.mem_map.mp m
    exact a.ok.scale f k
  · intro e m
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp m
    exact routed_mem h p.grid.Jpos _ _ _
  · intro e m
    obtain ⟨f,k,rfl⟩ := List.mem_map.mp m
    refine (routed_mem h p.grid.Jpos _ _ _).marked_slot p.grid ?_
    rw [routed_x]
    exact near_copy (g _ k) _
  · refine List.pairwise_map.mpr (a.ok.disj.imp ?_)
    intro e f y
    rw [routed_x,routed_x]
    exact shift_disjoint y _ _
  · intro e m
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp m
    rfl
  intro e m
  obtain ⟨f,k,rfl⟩ := List.mem_map.mp m
  rw [routed_law]
  exact a.ok.law _ k

theorem batch_premium (δ : ℝ) : premium (a.batch p δ) = premium a.Fl := by
  rw [premium,batch,List.map_map]
  rfl

#print axioms Charted.marked_slot
#print axioms situated
#print axioms batch_premium
end State
end FH.P84R
