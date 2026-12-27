/-
  Exact representation of the two horizontal hard currents and a bound on the contributions to be shifted by one layer.
-/
import FH.SH_QJump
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

theorem hard_hor (ho : o ≠ 2) (H : Observer) (fl : FreeList) (p : Pos) :
    hard H o fl p = stock H o fl (fun j => j.atCell p) := by
  classical
  simp only [hard,Observer.J,reading,current,Observer.hist,lst,List.map_ofFn,List.sum_ofFn,
    Function.comp_apply,vertical,totalWire,wire,atom_z ho,zero_mul,Finset.sum_const_zero,
    intervalIntegral.integral_zero,add_zero,atom_move,aggregate,atom_edge ho,stock,active,
    Finset.sum_filter]
  rw [add_comm]

def fractionSheet (H : Observer) (o : Fin 3) : Sheet :=
  fun fl p => stock H o fl (fun j => j.fraction * j.atCell p)

def soft (H : Observer) (o : Fin 3) : Sheet :=
  if o = 2 then slide (-Z) (hard H o) else hard H o + back (fractionSheet H o)

def good (H : Observer) (fl : FreeList) := ∀ i, (fl.2.2 i).ok H.Q.sites

def massBound (H : Observer) (fl : FreeList) := (fl.1:ℝ) + 24 * (nFull H.Q H.G:ℝ)

theorem stock_le (hg : FH.GraphOk H.Q H.G) {fl : FreeList} (hf : good H fl)
    (o : Fin 3) (u : Jump → ℝ) (hu : ∀ j, u j ≤ |j.w|) :
    stock H o fl u ≤ massBound H fl := by
  unfold stock massBound
  refine add_le_add ?_ ?_
  · have t : ∀ i, u (move o (fl.2.1 i,fl.2.2 i)) ≤ 1 := fun i =>
      (hu _).trans ((move_le (hf i) (axis o)).trans (unit_axis _).le)
    exact (Finset.sum_le_sum fun i _ => t i).trans_eq (by simp)
  · have t : ∀ e, u (hop o H.G e) ≤ 24 := fun e =>
      (hu _).trans (displacement_le hg (unit_axis _).le e)
    exact (Finset.sum_le_sum fun e _ => t e).trans_eq
      (by rw [Finset.sum_const,nsmul_eq_mul,mul_comm];rfl)

theorem stock_sum (H : Observer) (o : Fin 3) (fl : FreeList) (I : Finset ι)
    (u : ι → Jump → ℝ) :
    ∑ i ∈ I, stock H o fl (u i) = stock H o fl (fun j => ∑ i ∈ I, u i j) := by
  simp only [stock,Finset.sum_add_distrib]
  congr 1 <;> rw [Finset.sum_comm]

theorem stock_abs (H : Observer) (o : Fin 3) (fl : FreeList) (u : Jump → ℝ) :
    |stock H o fl u| ≤ stock H o fl (fun j => |u j|) :=
  (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))

theorem frac_abs (S : Finset Pos) (j : Jump) :
    ∑ p ∈ S, |j.fraction * j.atCell p| ≤ |j.w| := by
  have h : j.fraction * |j.w| ≤ |j.w| := mul_le_of_le_one_left (abs_nonneg _) j.frac_le
  simp only [Jump.atCell,mul_ite,mul_zero,abs_ite,abs_zero,Finset.sum_ite_eq,
    abs_mul,abs_of_nonneg j.frac_nn]
  split <;> [exact h;exact abs_nonneg _]

theorem fraction_tv (hg : FH.GraphOk H.Q H.G) (hf : ∀ fl, μ.live fl → good H fl)
    (hm : Paid μ (massBound H) M) (o : Fin 3) : Variation μ (fractionSheet H o) M := by
  intro S
  refine hm.shrink fun fl hh => ?_
  refine (Finset.sum_le_sum fun p _ => stock_abs H o fl (fun j => j.fraction * j.atCell p)).trans ?_
  rw [stock_sum]
  exact stock_le hg (hf fl hh) o _ (frac_abs S)

#print axioms hard_hor
#print axioms fraction_tv
end FH.QG.SH.MF.Tr
