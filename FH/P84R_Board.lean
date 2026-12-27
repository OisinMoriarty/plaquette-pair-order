/-
The box chart for one marked slab, including the zero-strip case.
-/
import FH.P84R_Axes
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical HX.Cu
variable {L ℓ : ℕ}

abbrev Index := ℕ × ℕ × ℕ
def pieces (L ℓ : ℕ) : Finset Index := axes L ℓ ×ˢ (axes L ℓ ×ˢ axes L ℓ)
def solid : Finset Index := largeAxes ×ˢ (largeAxes ×ˢ largeAxes)
def corners : Index := (0,0,0)

theorem solid_card : solid.card = 8 := by
  norm_num [solid,largeAxes,Finset.card_product]
theorem corner_mem : corners ∈ solid := by simp [corners,solid,largeAxes]
theorem solid_subset (L ℓ) : solid ⊆ pieces L ℓ := by
  have h : largeAxes ⊆ axes L ℓ := by unfold axes;split <;> simp
  exact Finset.product_subset_product h (Finset.product_subset_product h h)
theorem pieces_card (L ℓ) : (pieces L ℓ).card ≤ 27 := by
  rw [pieces,Finset.card_product,Finset.card_product]
  exact Nat.mul_le_mul (axes_small ..) (Nat.mul_le_mul (axes_small ..) (axes_small ..))

structure Board (L ℓ : ℕ) where
  pos : 0 < ℓ
  room : 2*ℓ ≤ L
  origin : Site
  clock : ℝ

namespace Board
variable (v : Board L ℓ) {i : Index}

def slab := cube v.origin v.clock L (by have := v.room;have := v.pos;omega)
def site (i : Index) := (axisZ v.origin.1 ℓ i.1,axisZ v.origin.2 ℓ i.2.1)
def atTime (i : Index) := axisR v.clock ℓ i.2.2

def piece (i : Index) : Box :=
  ⟨(v.site i).1,(v.site i).2,width L ℓ i.1,width L ℓ i.2.1,
    v.atTime i,max (width L ℓ i.2.2:ℝ) 1,ℓ,⟨v.site i,false,false,false⟩,
    one_pos.trans_le (le_max_right _ _)⟩

theorem len (h : i ∈ pieces L ℓ) : (v.piece i).len = width L ℓ i.2.2 := by
  have e := (Finset.mem_product.mp (Finset.mem_product.mp h).2).2
  exact max_eq_left (by exact_mod_cast (axis_pos v.pos e : 1 ≤ width L ℓ i.2.2))

theorem one (i : Index) : 1 ≤ (v.piece i).len := le_max_right _ _

theorem isP : IsP v.piece (axes L ℓ) (axes L ℓ) (axes L ℓ)
    (axisZ v.origin.1 ℓ) (width L ℓ)
    (axisZ v.origin.2 ℓ) (width L ℓ)
    (axisR v.clock ℓ) (fun i => width L ℓ i) :=
  fun _ h => ⟨rfl,rfl,rfl,rfl,rfl,v.len h⟩

theorem division : Dv (pieces L ℓ) v.piece v.slab (cuts v.clock ℓ) :=
  prod_dv (Q:=v.slab) (axis_z v.room v.origin.1) (axis_z v.room v.origin.2)
    (axis_r v.pos v.room v.clock) v.isP

theorem solid_box (h : i ∈ solid) :
    v.piece i = cube (v.site i) (v.atTime i) ℓ v.pos := by
  have eq : ∀ x ∈ largeAxes, width L ℓ x = ℓ := by
    intro x hx
    simp only [largeAxes,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> norm_num [width]
  obtain ⟨x,y⟩ := Finset.mem_product.mp h
  obtain ⟨y,z⟩ := Finset.mem_product.mp y
  have u : 1 ≤ (ℓ:ℝ) := by exact_mod_cast v.pos
  simp only [piece,cube,eq _ x,eq _ y,eq _ z,max_eq_left u]

theorem corner_box :
    v.piece corners = cube v.origin v.clock ℓ v.pos := by
  rw [v.solid_box corner_mem]
  simp [site,atTime,corners,axisZ,axisR]

theorem solid_is (d : b₀ ∣ ℓ) (h : i ∈ solid) : (v.piece i).IsCube := by
  rw [v.solid_box h]
  exact cube_is d _ _ _

theorem solid_vol (h : i ∈ solid) : (v.piece i).vol = (ℓ:ℝ)^3 := by
  rw [v.solid_box h]
  unfold cube Box.vol
  dsimp
  ring

theorem slab_vol : v.slab.vol = (L:ℝ)^3 := by
  unfold slab cube Box.vol
  dsimp
  ring

def charge (cost rate discount : ℝ) (i : Index) :=
  (if i ∈ solid then cost else rate * (v.piece i).vol) -
    (if i = corners then discount else 0)

theorem charge_sum (cost rate discount : ℝ) :
    ∑ i ∈ pieces L ℓ, v.charge cost rate discount i =
      8*cost-discount+rate*((L:ℝ)^3-8*(ℓ:ℝ)^3) := by
  have q : (pieces L ℓ).filter (· ∈ solid) = solid := by
    ext j
    rw [Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨solid_subset _ _ h,h⟩⟩
  calc
    _ = ∑ i ∈ pieces L ℓ,
          (rate * (v.piece i).vol + (if i ∈ solid then cost-rate*(ℓ:ℝ)^3 else 0) -
          (if i = corners then discount else 0)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold charge
      by_cases y : i ∈ solid
      · rw [if_pos y,if_pos y,v.solid_vol y]
        ring
      rw [if_neg y,if_neg y,add_zero]
    _ = _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,v.division.vol,
        v.slab_vol,← Finset.sum_filter,q,Finset.sum_const,solid_card,nsmul_eq_mul,
        Finset.sum_ite_eq',if_pos (solid_subset _ _ corner_mem)]
      push_cast
      ring

#print axioms division
#print axioms solid_is
#print axioms corner_box
#print axioms charge_sum
end Board
end FH.P84R
