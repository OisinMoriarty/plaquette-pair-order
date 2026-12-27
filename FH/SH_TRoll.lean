/-
  Shifts, interval sums and interval averages of fields on the integer lattice.
-/
import FH.SH_TPaid
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

abbrev Pos := ℤ × ℤ × ℤ
abbrev Sheet := FreeList → Pos → ℝ
abbrev Op := Sheet →ₗ[ℝ] Sheet

def X : Pos := (1,0,0)
def Y : Pos := (0,1,0)
def Z : Pos := (0,0,1)

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

def slide (x : Pos) : Op where
  toFun := fun f fl p => f fl (p+x)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def roll (x : Pos) (n : ℕ) : Op := ∑ i ∈ Finset.range n, slide (i • x)

def mix (x : Pos) (n : ℕ) : Op := (n:ℝ)⁻¹ • roll x n

def drift (x : Pos) (n : ℕ) : Op := (n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, roll x i

def diff (x : Pos) : Op := slide x - LinearMap.id

theorem slide_apply (x : Pos) (f : Sheet) (fl : FreeList) (p : Pos) :
    slide x f fl p = f fl (p+x) := rfl

theorem roll_eval (x : Pos) (n : ℕ) (f : Sheet) :
    roll x n f = ∑ i ∈ Finset.range n, slide (i • x) f := by
  simp only [roll,LinearMap.sum_apply]

theorem roll_apply (x : Pos) (n : ℕ) (f : Sheet) (fl : FreeList) (p : Pos) :
    roll x n f fl p = ∑ i ∈ Finset.range n, f fl (p + i • x) := by
  simp only [roll_eval,Finset.sum_apply,slide_apply]

theorem mix_eval (x : Pos) (n : ℕ) (f : Sheet) :
    mix x n f = (n:ℝ)⁻¹ • roll x n f := rfl

theorem mix_apply (x : Pos) (n : ℕ) (f : Sheet) (fl : FreeList) (p : Pos) :
    mix x n f fl p = (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, f fl (p + i • x) := by
  simp only [mix_eval,Pi.smul_apply,smul_eq_mul,roll_apply]

theorem drift_eval (x : Pos) (n : ℕ) (f : Sheet) :
    drift x n f = (n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, roll x i f := by
  simp only [drift,LinearMap.smul_apply,LinearMap.sum_apply]

theorem diff_eval (x : Pos) (f : Sheet) : diff x f = slide x f - f := rfl

@[simp] theorem slide_zero (f : Sheet) : slide 0 f = f := by
  ext; simp [slide_apply]

@[simp] theorem roll_zero (x : Pos) (f : Sheet) : roll x 0 f = 0 := by
  simp [roll_eval]

@[simp] theorem roll_one (x : Pos) (f : Sheet) : roll x 1 f = f := by
  simp [roll_eval]

@[simp] theorem mix_one (x : Pos) (f : Sheet) : mix x 1 f = f := by
  simp [mix_eval]

theorem slide_slide (x y : Pos) (f : Sheet) : slide x (slide y f) = slide (x+y) f := by
  ext; simp only [slide_apply,add_assoc]

theorem slide_comm (x y : Pos) (f : Sheet) : slide x (slide y f) = slide y (slide x f) := by
  rw [slide_slide,slide_slide,add_comm]

theorem slide_roll (x y : Pos) (n : ℕ) (f : Sheet) :
    slide x (roll y n f) = roll y n (slide x f) := by
  rw [roll_eval,roll_eval,map_sum]
  exact Finset.sum_congr rfl fun _ _ => slide_comm _ _ _

theorem roll_comm (x y : Pos) (n m : ℕ) (f : Sheet) :
    roll x n (roll y m f) = roll y m (roll x n f) := by
  rw [roll_eval,roll_eval x,map_sum]
  exact Finset.sum_congr rfl fun _ _ => slide_roll _ _ _ _

theorem mix_roll (x y : Pos) (n m : ℕ) (f : Sheet) :
    mix x n (roll y m f) = roll y m (mix x n f) := by
  rw [mix_eval,mix_eval,map_smul,roll_comm]

theorem slide_mix (x y : Pos) (n : ℕ) (f : Sheet) :
    slide x (mix y n f) = mix y n (slide x f) := by
  rw [mix_eval,mix_eval,map_smul,slide_roll]

theorem mix_comm (x y : Pos) (n m : ℕ) (f : Sheet) :
    mix x n (mix y m f) = mix y m (mix x n f) := by
  rw [mix_eval y,mix_eval y,map_smul,mix_roll]

#print axioms roll_comm
#print axioms mix_roll
#print axioms slide_mix
#print axioms mix_comm
end FH.QG.SH.MF.Tr
