/-
  Linear interpolation in time produces the same triangular weight on every movement and on every temporal step of the occupation.
-/
import FH.SH_HTime
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

variable {H : Observer} {o : Fin 3} {Q : Box} {c : ℝ}

open FH.HX.Cu
variable {p : Pos} {fl : FreeList} {j : Jump} {R : Box} {x₀ : Site} {κ ψ : ℝ → ℝ}
variable {u₀ v₀ : Node} {G : Graph}

def xy (p : Pos) : Site := (p.1,p.2.1)
def clock (x : Site) (k : ℤ) : Pos := (x.1,x.2,k)
def mark (x y : Site) : ℝ := if x = y then 1 else 0

theorem hat_eq (k : ℤ) (t : ℝ) :
    hat k t = (if ⌊t⌋ = k then 1-(t-⌊t⌋) else 0) +
      (if ⌊t⌋ = k-1 then t-⌊t⌋ else 0) := by
  have hl := Int.floor_le t
  have hu := Int.lt_floor_add_one t
  by_cases h : ⌊t⌋ = k
  · rw [h] at hl hu
    rw [h,if_pos rfl,if_neg (by omega),hat,ramp_inside (by linarith) (by linarith),
      ramp_after (by linarith)];ring
  rw [if_neg h,zero_add]
  by_cases g : ⌊t⌋ = k-1
  · rw [g] at hl hu
    push_cast at hl hu
    rw [if_pos g,g,hat,ramp_before (by linarith),ramp_inside
      (by linarith) (by linarith)]
    push_cast;ring
  rw [if_neg g]
  by_contra hh
  have hh' := hat_support hh
  have e : k-1 ≤ ⌊t⌋ := Int.le_floor.mpr (by push_cast;linarith)
  have e' : ⌊t⌋ < k+1 := Int.floor_lt.mpr (by push_cast;linarith)
  omega

theorem hat_nn (k : ℤ) (t : ℝ) : 0 ≤ hat k t := by
  rw [hat_eq]
  have hl := Int.floor_le t
  have hu := Int.lt_floor_add_one t
  split_ifs <;> linarith

theorem jump_eq (j : Jump) (p : Pos) :
    j.atCell p + (j.fraction * j.atCell (p + -Z) - j.fraction * j.atCell p) =
      mark j.site (xy p) * j.w * hat p.2.2 j.t := by
  have hc : j.cell = p ↔ j.site = xy p ∧ ⌊j.t⌋ = p.2.2 := by
    simp only [Jump.cell,Prod.ext_iff,xy];tauto
  have hc' : j.cell = p + -Z ↔ j.site = xy p ∧ ⌊j.t⌋ = p.2.2-1 := by
    simp [Z,Jump.cell,Prod.ext_iff,xy,sub_eq_add_neg,and_assoc]
  simp only [Jump.atCell,hc,hc',mark,Jump.fraction,hat_eq]
  by_cases hh : j.site = xy p <;> simp only [hh,true_and,if_true,if_false,false_and] <;>
    split_ifs <;> ring

def carry (H : Observer) (o : Fin 3) (fl : FreeList) (κ : ℝ → ℝ) (x : Site) :=
  stock H o fl fun j => mark j.site x * j.w * κ j.t

theorem soft_eq (ho : o ≠ 2) (H : Observer) (fl : FreeList) (p : Pos) :
    soft H o fl p = carry H o fl (hat p.2.2) (xy p) := by
  rw [soft,if_neg ho]
  simp only [back,Pi.add_apply,Pi.sub_apply,slide_apply,hard_hor ho,fractionSheet,carry,stock]
  rw [show ∀ a b c d e f : ℝ, (a+b)+(c+d-(e+f)) = (a+(c-e))+(b+(d-f)) by intros;ring]
  simp only [←Finset.sum_sub_distrib,←Finset.sum_add_distrib,jump_eq]

#print axioms hat_eq
#print axioms soft_eq
end FH.QG.SH.MF.Tr
