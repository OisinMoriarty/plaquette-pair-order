/-
  Step functions and their unit-time averages. Both formulas retain the orientation of the integral even for a reversed edge.
-/
import FH.SH_QLocal
import FH.B_Work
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

def past (t u : ℝ) : ℝ := if u ≤ t then 1 else 0
def window (s t : ℝ) : ℝ := if s ≤ t ∧ t < s+1 then 1 else 0
def ramp (s t : ℝ) := max (s+1-t) 0 - max (s-t) 0
def hat (k : ℤ) (t : ℝ) := ramp k t - ramp ((k:ℝ)-1) t

theorem past_int (a b t : ℝ) : IntervalIntegrable (fun u => past u t) volume a b := by
  have he : (fun u => past u t) = (Set.Ici t).indicator (fun _ => (1:ℝ)) := rfl
  rw [he,intervalIntegrable_iff]
  exact (integrableOn_const (by simp [Set.uIoc])).indicator measurableSet_Ici

theorem int_up {a b : ℝ} (h : a ≤ b) (t : ℝ) :
    (∫ u in a..b, past u t) = max (b-t) 0 - max (a-t) 0 := by
  have he : (fun u => past u t) = (Set.Ici t).indicator (fun _ => (1:ℝ)) := rfl
  have hs : Set.Icc a b ∩ Set.Ici t = Set.Icc (max a t) b := by
    ext x;simp only [Set.mem_inter_iff,Set.mem_Icc,Set.mem_Ici,max_le_iff];tauto
  rw [he,intervalIntegral.integral_of_le h,←integral_Icc_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Ici,hs,setIntegral_const,Real.volume_real_Icc,
    smul_eq_mul,mul_one]
  simp only [max_def]
  split_ifs <;> linarith

theorem int_past (a b t : ℝ) :
    (∫ u in a..b, past u t) = max (b-t) 0 - max (a-t) 0 := by
  rcases le_total a b with h | h
  · exact int_up h _
  · rw [intervalIntegral.integral_symm,int_up h,neg_sub]

theorem int_ramp (s t : ℝ) : (∫ u in s..s+1, past u t) = ramp s t := int_past _ _ _

theorem window_eq (s : ℝ) : window s = fun t => past t s - past t (s+1) := by
  funext t
  simp only [window,past]
  split_ifs <;> simp_all <;> linarith

theorem int_window (s a b : ℝ) : (∫ t in a..b, window s t) = ramp s a - ramp s b := by
  rw [window_eq,intervalIntegral.integral_sub (past_int _ _ _) (past_int _ _ _),int_past,int_past]
  have e (x y : ℝ) : max (x-y) 0 = x-y + max (y-x) 0 := by
    simp only [max_def];split_ifs <;> linarith
  rw [e b s,e a s,e b (s+1),e a (s+1),ramp,ramp]
  ring

theorem ramp_before {a t : ℝ} (h : t ≤ a) : ramp a t = 1 := by
  rw [ramp,max_eq_left (by linarith),max_eq_left (by linarith)]
  ring

theorem ramp_after {a t : ℝ} (h : a+1 ≤ t) : ramp a t = 0 := by
  rw [ramp,max_eq_right (by linarith),max_eq_right (by linarith),sub_zero]

theorem ramp_inside {a t : ℝ} (hl : a ≤ t) (hu : t ≤ a+1) : ramp a t = a+1-t := by
  rw [ramp,max_eq_left (by linarith),max_eq_right (by linarith),sub_zero]

theorem hat_support {k : ℤ} {t : ℝ} (h : hat k t ≠ 0) : (k:ℝ)-1 < t ∧ t < k+1 := by
  constructor
  · by_contra! hu
    exact h (by rw [hat,ramp_before (by linarith),ramp_before hu,sub_self])
  · by_contra! hl
    exact h (by rw [hat,ramp_after hl,ramp_after (by linarith),sub_self])

#print axioms int_window
#print axioms hat_support
end FH.QG.SH.MF.Tr
