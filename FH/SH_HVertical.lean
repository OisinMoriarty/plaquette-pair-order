/-
  The vertical unit-cell current equals the average centered occupation, including cells with integer endpoints.
-/
import FH.SH_HWord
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

theorem step_time (x y : Site) (k : ℤ) (t : ℝ) :
    step (atom (clock x k)) (axis 2) y t 2 = mark y x * window k t := by
  rw [step_atom]
  have he : (y.1,y.2,⌊t⌋) = clock x k ↔ y = x ∧ (k:ℝ) ≤ t ∧ t < k+1 := by
    simp only [clock,Prod.ext_iff,Int.floor_eq_iff];tauto
  simp only [he,mark,window]
  split_ifs <;> simp_all [axis]

theorem step_space (p : Pos) (y : Site) (t : ℝ) {i : Fin 3} (hi : i ≠ 2) :
    step (atom p) (axis 2) y t i = 0 := by
  rw [step_atom]
  split <;> simp [axis,Ne.symm hi]

theorem window_wire (H : Observer) (fl : FreeList) {x : Site} (hx : x ∈ H.Q.sites)
    (k : ℤ) (t : ℝ) :
    totalWire H.P (step (atom (clock x k)) (axis 2)) H.Q.sites H.lam.wlo (logbook (H.hist fl)) t =
      (Set.Ico (k:ℝ) (k+1)).indicator
        (fun u => (((H.hist fl).word u x).n:ℝ) - H.P.ν) t := by
  rw [totalWire,Finset.sum_eq_single_of_mem x hx]
  · rw [wire,step_time,mark,if_pos rfl,one_mul,window,Set.indicator]
    simp only [Set.mem_Ico]
    split
    · rw [one_mul];rfl
    · rw [zero_mul]
  · intro y _ h
    rw [wire,step_time,mark,if_neg h,zero_mul,zero_mul]

theorem atom_vert (h : validPath H fl) {x : Site} {k : ℤ}
    (hx : x ∈ H.Q.sites) (hl : H.Q.t0 ≤ k) (hu : (k:ℝ)+1 ≤ H.Q.t1) :
    vertical H.P (step (atom (clock x k)) (axis 2)) H.Q H.lam.wlo (logbook (H.hist fl)) =
      beginAt H x + record x (ramp k) (logbook (H.hist fl)) := by
  have he : Set.Icc H.Q.t0 H.Q.t1 ∩ Set.Ico (k:ℝ) (k+1) = Set.Ico (k:ℝ) (k+1) :=
    Set.inter_eq_self_of_subset_right fun _ ht => ⟨hl.trans ht.1,ht.2.le.trans hu⟩
  rw [vertical,intervalIntegral.integral_of_le (by linarith)]
  simp only [window_wire H fl hx]
  rw [←integral_Icc_eq_integral_Ioc,setIntegral_indicator measurableSet_Ico,he,
    ←integral_Icc_eq_integral_Ico,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (show (k:ℝ) ≤ k+1 by linarith),int_word h]

#print axioms atom_vert
end FH.QG.SH.MF.Tr
