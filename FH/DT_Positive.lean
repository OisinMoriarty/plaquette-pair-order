/-
Nonnegative kernels in extended scalars, with Euclidean norm bounds. Multiplication and monotonicity retain their exact constants without any counting cost at the seam.
-/
import FH.DT_ProbeRow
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

namespace Transfer
open Classical FH.F4
abbrev Op (X : Type) := X → X → ℝ≥0∞
variable {X : Type} [Fintype X] [DecidableEq X] {M N T : Op X} {a b c : ℝ} {f g : Eu X}

def Pos (f : Eu X) : Prop := ∀ x, 0 ≤ f x
def action (M : Op X) (f : Eu X) (x : X) := ∑ y, M x y * er (f y)
def product (M N : Op X) : Op X := fun x y => ∑ z, M x z * N z y
def scale (a : ℝ) (M : Op X) : Op X := fun x y => er (Real.exp a) * M x y

def Bound (M : Op X) (a : ℝ) : Prop :=
  ∀ f : Eu X, Pos f → ∃ g : Eu X, Pos g ∧ ‖g‖ ≤ Real.exp a * ‖f‖ ∧
    ∀ x, action M f x ≤ er (g x)

theorem Bound.mono (h : Bound M a) (p : ∀ x y, N x y ≤ M x y) (k : a ≤ b) : Bound N b := by
  intro f hf
  obtain ⟨g,q,u,v⟩ := h f hf
  exact ⟨g,q,u.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 k) (norm_nonneg _)),
    fun x => (Finset.sum_le_sum fun y _ => mul_le_mul_right' (p x y) _).trans (v x)⟩

theorem Bound.mult (h : Bound M a) (k : Bound N b) : Bound (product M N) (a+b) := by
  intro f hf
  obtain ⟨g,hg,u,v⟩ := k f hf
  obtain ⟨r,hr,i,j⟩ := h g hg
  refine ⟨r,hr,?_,fun x => ?_⟩
  · rw [Real.exp_add,mul_assoc]
    exact i.trans (mul_le_mul_of_nonneg_left u (Real.exp_pos _).le)
  · refine le_trans ?_ (j x)
    simp only [action,product,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun z _ => by rw [← Finset.mul_sum]; exact mul_le_mul_left' (v z) _

theorem Bound.scaled (h : Bound M a) (b : ℝ) : Bound (scale b M) (b+a) := by
  intro f hf
  obtain ⟨g,hg,u,v⟩ := h f hf
  refine ⟨Real.exp b • g,fun x => mul_nonneg (Real.exp_pos _).le (hg x),?_,fun x => ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left u (Real.exp_pos _).le
  · change _ ≤ er (Real.exp b * g x)
    simp only [action,scale,mul_assoc,← Finset.mul_sum]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_left' (v x) _

theorem basis_norm (x : X) : ∃ f : Eu X, Pos f ∧ ‖f‖ = 1 ∧ f x = 1 := by
  let f : Eu X := WithLp.toLp 2 fun y => if y = x then (1:ℝ) else 0
  refine ⟨f, fun y => ?_,?_,?_⟩
  · simp [f]; split <;> norm_num
  · have q : ‖f‖^2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [f]
    nlinarith [norm_nonneg f]
  · simp [f]

theorem Bound.entry (h : Bound M a) (x y : X) : M x y ≤ er (Real.exp a) := by
  obtain ⟨f,hf,n,e⟩ := basis_norm y
  obtain ⟨g,_,u,v⟩ := h f hf
  rw [n,mul_one] at u
  have b := Finset.single_le_sum (f:=fun z => M x z * er (f z))
    (fun _ _ => zero_le _) (Finset.mem_univ y)
  dsimp only at b
  rw [e,ENNReal.ofReal_one,mul_one] at b
  exact (b.trans (v x)).trans (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
    ((PiLp.norm_apply_le g x).trans u)))

end Transfer
end FH.DT
#print axioms FH.DT.Transfer.Bound.mult
#print axioms FH.DT.Transfer.Bound.entry

