/-
The integer shift is chosen before the common fractional time offset.
The selected cube contains the original centre, without a change of its
period copy. All shifts stay within the cover's three-period inner window.
-/
import FH.P84R_Tag
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
variable {L J k ℓ : ℕ} {s ρ t δ : ℝ}
    {R : List FHG.Flag} {x : V3} {i : ℕ} {A : Shift}

def anchor (s ρ : ℝ) (i : ℕ) : ℤ := 2 * ⌊(i*ρ-s/2)/2⌋

def origin (s ρ : ℝ) (m : Tag k) : Shift :=
  (anchor s ρ m.1,anchor s ρ m.2.1,anchor s ρ m.2.2)

def OnCover (L : ℕ) (A : Shift) : Prop :=
  (-(L:ℤ) < A.1 ∧ A.1 < L) ∧ (-(L:ℤ) < A.2.1 ∧ A.2.1 < L) ∧
    (-(L:ℤ) < A.2.2 ∧ A.2.2 < L)

def start (A : Shift) (δ : ℝ) (L j : ℕ) := (A.2.2:ℝ)+δ+j*(L:ℝ)
def cube (x : Site) (u : ℝ) (ℓ : ℕ) (p : 0 < ℓ) : Box :=
  ⟨x.1,x.2,ℓ,ℓ,u,ℓ,ℓ,⟨x,false,false,false⟩,by exact_mod_cast p⟩

theorem cube_is (d : b₀ ∣ ℓ) (x : Site) (u : ℝ) (p : 0 < ℓ) :
    (cube x u ℓ p).IsCube := by
  simp only [Box.IsCube,Box.OnLattice,cube,sub_self,dvd_zero,d,true_and,and_true,abs_zero]
  positivity

theorem origin_even (s ρ : ℝ) (m : Tag k) :
    Even (origin s ρ m).1 ∧ Even (origin s ρ m).2.1 ∧ Even (origin s ρ m).2.2 :=
  ⟨even_two_mul _,even_two_mul _,even_two_mul _⟩

theorem Bin.interior (h : Bin ρ i t) (m : 1024 ≤ ρ) (w : 512*ρ ≤ s) :
    (anchor s ρ i:ℝ) + 1 + s/8 ≤ t ∧ t + s/8 ≤ (anchor s ρ i:ℝ) + s - 1 := by
  have u := Int.floor_le ((i*ρ-s/2)/2)
  have r := Int.lt_floor_add_one ((i*ρ-s/2)/2)
  unfold anchor
  push_cast
  constructor <;> linarith [h.1,h.2]

theorem Bin.within (h : Bin ρ i t) (m : 1024 ≤ ρ) (w : 512*ρ ≤ s)
    (hi : s ≤ (L:ℝ)/2) (u : 0 ≤ t) (y : t < (L:ℝ)) :
    -(L:ℤ) < anchor s ρ i ∧ anchor s ρ i < L := by
  obtain ⟨j,l⟩ := h.interior m w
  have a : -(L:ℝ) < anchor s ρ i := by linarith
  have b : (anchor s ρ i:ℝ) < L := by linarith
  exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩

namespace Grid
variable (p : Grid L J k s ρ)
include p
theorem wide : 512*ρ ≤ s := by
  rw [← p.scale]
  nlinarith [p.long,p.big]

theorem origin_ok (h : Dom L J x) : OnCover L (origin s ρ (p.key h)) := by
  obtain ⟨a,b,c⟩ := p.key_bins h
  obtain ⟨d,e⟩ := p.offset_mem h.2.2.2.2.1
  exact ⟨a.within p.long p.wide p.high h.1 h.2.1,
    b.within p.long p.wide p.high h.2.2.1 h.2.2.2.1,c.within p.long p.wide p.high d e⟩

end Grid

namespace Grid
variable (p : Grid L J k ℓ ρ)
include p

theorem side_pos : 0 < ℓ := by
  have r : 0 < (ℓ:ℝ) := by linarith [p.low,p.size]
  exact_mod_cast r

def first (A : Shift) (δ : ℝ) (j : ℕ) :=
  cube (A.1,A.2.1) (start A δ L j) ℓ p.side_pos

theorem first_deep (h : Dom L J x) (d : 0 < δ) (e : δ < 1) :
    (p.first (origin ℓ ρ (p.key h)) δ (level L x.2.2)).gdeep x (ℓ/8) := by
  obtain ⟨a,b,c⟩ := p.key_bins h
  obtain ⟨a₀,a₁⟩ := a.interior p.long p.wide
  obtain ⟨b₀,b₁⟩ := b.interior p.long p.wide
  obtain ⟨c₀,c₁⟩ := c.interior p.long p.wide
  unfold offset at c₀ c₁
  intro z hz
  obtain ⟨x₀,x₁⟩ := abs_le.mp hz.1
  obtain ⟨y₀,y₁⟩ := abs_le.mp hz.2.1
  obtain ⟨t₀,t₁⟩ := abs_le.mp hz.2.2
  simp only [Box.gset,first,cube,origin,start,Box.t1,Set.mem_setOf_eq]
  exact ⟨by linarith only [a₀,x₀],by linarith only [a₁,x₁],
    by linarith only [b₀,y₀],by linarith only [b₁,y₁],
    by linarith only [c₀,t₀,e],by linarith only [c₁,t₁,d]⟩

theorem retained {P : Params} (j : P.K = k) (b : (P.B:ℝ)*k ≤ ρ)
    (a : Retained L J ρ k R) (i : Fin R.length) (d : 0 < δ) (e : δ < 1) :
    Chosen P ℓ (p.first (origin ℓ ρ (p.code a i)) δ (timeslot L R i)) (R.get i) := by
  have m := List.get_mem R i
  obtain ⟨l,u⟩ := a.radius _ m
  have big : 0 < (k:ℝ) := by linarith [p.big]
  refine ⟨?_,p.first_deep (a.dom _ m) d e,?_,?_,?_⟩
  · rw [a.test _ m]
    exact fresh_law _ _
  · apply le_of_mul_le_mul_left _ big
    linarith
  · rw [j,← p.scale]
    exact mul_le_mul_of_nonneg_left l (by positivity)
  rw [j,← p.scale]
  exact (mul_le_mul_of_nonneg_left u.le (by positivity : 0 ≤ 2*(k:ℝ))).trans_eq (by ring)

end Grid

#print axioms cube_is
#print axioms Grid.origin_ok
#print axioms Grid.first_deep
#print axioms Grid.retained
end FH.P84R
