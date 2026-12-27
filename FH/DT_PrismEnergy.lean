/-
The squared field cost is O(s³ ∑ b²). This includes short or empty prisms, repeated wraps, and the oversampling of a time slot by the integer mesh.
-/
import FH.DT_Multiplicity
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Oct
open Classical
open Partition
variable {m i j k n a : ℕ} {u v : Spot} {p r : Pad} {G : Pad → Prop} {σ C : ℝ}

open Net
variable {M L : ℕ} [NeZero M] [NeZero L] {w x y : ZMod M} {r d : ℕ}
variable {l : ℤ} {s t f : ℝ}

variable [NeZero m] {q : Prism i} {c : Colors i}

variable {α : boxRoots m L i c → ℝ} {z z' : boxRoots m L i c} {g : Grid m L}

def extent (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (q : Prism i) (z : Grid m L) :=
  points m 0 1 z.1.1 (widthX q) ×ˢ (points m 0 1 z.1.2 (widthY q) ×ˢ
    points m t (dt m L) z.2 (widthT q))

theorem extent_mem (u : Spot) (hu : u ∈ space m) (z : Grid m L)
    (a : mult q z (tag m L t u) ≠ 0) : u ∈ extent m L t q z := by
  simp only [mult,tag,ne_eq,mul_eq_zero,not_or] at a
  obtain ⟨hx,hy,ht⟩ := space_mem.1 hu
  simp only [extent,Finset.mem_product,points,Finset.mem_filter,Finset.mem_range,
    index_const,index_slot]
  exact ⟨⟨hx,a.1.1⟩,⟨hy,a.1.2⟩,ht,a.2⟩

theorem extent_card (a : Frame m m i 0 1) (b : Frame m L i t (dt m L)) (q : Prism i) (z : Grid m L) :
    (extent m L t q z).card ≤ (54*2^i)^3 := by
  rw [extent,Finset.card_product,Finset.card_product,pow_succ,sq,mul_assoc]
  exact Nat.mul_le_mul (points_card a (dimX q) _) (Nat.mul_le_mul
    (points_card a (dimY q) _) (points_card b (dimT q) _))

def geoK : ℝ := 216^2 * 54^3

theorem weight_sum (a : Frame m m i 0 1) (b : Frame m L i t (dt m L)) (q : Prism i)
    (z : Grid m L) :
    (∑ u ∈ space m, (mult q z (tag m L t u):ℝ)^2) ≤ geoK*((2:ℝ)^i)^3 := by
  let J := extent m L t q z
  have le : (J.card:ℝ) ≤ (54*2^i:ℝ)^3 := by exact_mod_cast extent_card a b q z
  have h (u : Spot) (hu : u ∈ space m) : (mult q z (tag m L t u):ℝ)^2 ≤
      if u ∈ J then (216:ℝ)^2 else 0 := by
    split
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast mult_bound a.size b.size q z (tag m L t u)) _
    next hx =>
      have v : mult q z (tag m L t u) = 0 := by_contra fun e => hx (extent_mem u hu z e)
      simp [v]
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have d : ((Finset.filter (· ∈ J) (space m)).card:ℝ) ≤ J.card := by
    exact_mod_cast Finset.card_le_card (show Finset.filter (· ∈ J) (space m) ⊆ J from
      fun _ hu => (Finset.mem_filter.1 hu).2)
  refine le_trans (mul_le_mul_of_nonneg_right (d.trans le) (sq_nonneg (216:ℝ))) ?_
  unfold geoK
  exact le_of_eq (by ring)

def quad (i : ℕ) {α : Type} [Fintype α] (b : α → ℝ) := ((2:ℝ)^i)^3 * ∑ z, (b z)^2

theorem field_sq (a : Frame m m i 0 1) (b : Frame m L i t (dt m L)) (q : Prism i)
    (α : boxRoots m L i c → ℝ) :
    (∑ u ∈ space m, (coeff q c α (tag m L t u))^2) ≤ geoK * quad i α := by
  simp_rw [coeff_sq]
  rw [Finset.sum_comm,quad,← mul_assoc,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← Finset.mul_sum,mul_comm (geoK * _)]
  exact mul_le_mul_of_nonneg_left (weight_sum a b q z.1) (sq_nonneg _)

theorem coeff_flat (a : Frame m m i 0 1) (b : Frame m L i t (dt m L))
    (u : p.Fits m) (v : stable m L t q c p)
    (α : boxRoots m L i c → ℝ) {x : Site} {r : ℝ}
    (hx : x ∈ p.box.sites) (hr : p.box.t0 ≤ r ∧ r < p.box.t1) :
    coeff q c α (coord m x,slot m L t r) = coeff q c α (sample m L t p) := by
  exact Finset.sum_congr rfl fun z _ => by rw [mult_flat a b u v z hx hr]

theorem tag_flat (a : Frame m m i 0 1) (b : Frame m L i t (dt m L))
    (g : p.Fits m) (v : stable m L t q c p)
    (α : boxRoots m L i c → ℝ) (h : u ∈ region p) :
    coeff q c α (tag m L t u) = coeff q c α (sample m L t p) := by
  obtain ⟨ax,bx,ay,by',at',bt⟩ := region_mem.1 h
  have hx : ((u.1:ℤ),(u.2.1:ℤ)) ∈ p.box.sites := by
    rw [mem_s]
    dsimp [Pad.box]
    omega
  have ht : p.box.t0 ≤ (u.2.2:ℝ) ∧ (u.2.2:ℝ) < p.box.t1 := by
    rw [Pad.fin,show p.box.t0 = (p.T:ℝ) by rfl]
    exact ⟨by exact_mod_cast at',by exact_mod_cast bt⟩
  simpa only [tag,coord,Int.cast_natCast] using coeff_flat a b g v α hx ht

end Oct
end FH.DT
#print axioms FH.DT.Oct.field_sq
#print axioms FH.DT.Oct.tag_flat

