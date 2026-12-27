/-
The vertical array corrected by the two spatial differences equals the actual time-average of the occupation over the whole slot. The fractional time parameter lies in [0,1).
-/
import FH.DT_CycleAvg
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

namespace Net
open Classical
open Mesh
variable {m L : ℕ} [NeZero m] [NeZero L] {t u : ℝ} {P : Params} {h : THist} {i k s : ℕ}

variable {j a b : ℕ} {o x : ℤ} {z : Site} {hm : 0 < m} {f : Face}

variable {N : ℕ} {y : Site} {U : ℕ → ℝ}

open Squares
variable {Φ : ℕ → History → ℝ} {w : V3_D} {A' C V C₃ : ℝ}

variable {α β : Type} {C' D E : ℝ}

variable {r : ℝ}

def after (u v : ℝ) := (Set.Ici u).indicator (fun _ => v)
theorem after_int (u v : ℝ) : IntegrableOn (after u v) (Set.Ico 0 1) :=
  (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).indicator measurableSet_Ici

theorem after_sum (u v : ℝ) :
    (∫ s in Set.Ico 0 1, after u v s) = min 1 (max 0 (1-u))*v := by
  rw [after,setIntegral_indicator measurableSet_Ici,Set.Ico_inter_Ici,setIntegral_const,
    Real.volume_real_Ico,smul_eq_mul]
  congr 1
  rcases le_total 0 u with h|h
  · rw [max_eq_right h,min_eq_right (max_le (by norm_num) (by linarith)),max_comm]
  · rw [max_eq_left h,max_eq_right (by linarith : 0 ≤ 1-u),min_eq_left (by linarith)]
    norm_num

theorem step_list {ι : Type} (u v : ι → ℝ) (a : ℝ) (l : List ι) :
    let X := fun s => a + (l.map fun x => after (u x) (v x) s).sum
    IntegrableOn X (Set.Ico 0 1) ∧ (∫ s in Set.Ico 0 1, X s) =
      a + (l.map fun x => min 1 (max 0 (1-u x))*v x).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil,List.sum_nil,add_zero]
    exact ⟨integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top),by rw [setIntegral_const,Real.volume_real_Ico]; simp⟩
  | cons b l ih =>
    have e (s : ℝ) : a + ((b::l).map fun x => after (u x) (v x) s).sum =
        after (u b) (v b) s + (a + (l.map fun x => after (u x) (v x) s).sum) := by
      rw [List.map_cons,List.sum_cons,add_left_comm]
    simp only [e]
    refine ⟨Integrable.add (after_int _ _) ih.1,?_⟩
    rw [integral_add (after_int _ _) ih.1,after_sum,ih.2,List.map_cons,List.sum_cons]
    ring

def instant (m L : ℕ) [NeZero L] (t : ℝ) (z : Grid m L) (e : TE) : ℝ :=
  ((if slot m L t e.1 = z.2 then change (stamps m e) (origin z.1) else 0:ℤ):ℝ)

theorem margin_eq (reg : RegT m (0,0) h) (z : Grid m L) (t : ℝ) :
    err m L t h z = (h.2.map fun e => left m L t e.1 z.2 * instant m L t z e).sum := by
  have e (u : TE) (hu : u ∈ h.2) :
      left m L t u.1 z.2 * instant m L t z u =
      flow m L t true u z - flow m L t true u (z + d m L true) +
      (flow m L t false u z - flow m L t false u (z + d m L false)) := by
    rw [instant,← move_change z.1 z.2 t u (reg.mv u hu)]
    simp only [flow,Prod.mk.eta,Int.cast_sub,Int.cast_add,d,Prod.snd_add,add_zero]
    ring
  rw [List.map_congr_left e,List.sum_map_add,sub_sum,sub_sum]
  rfl

def phaseN (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (h : THist) (z : Grid m L) (s : ℝ) :=
  ((h.word m (liftR m 0 (progress m L t z.2 s)) (origin z.1)).n:ℝ)-P.ν

theorem phase_eqn (hm : 2 ≤ m) (reg : RegT m (0,0) h) (a : t ∈ Set.Ico 0 (dt m L))
    (ht : Clear m L t h) (P : Params) (z : Grid m L) (e : r ∈ Set.Ico 0 1) :
    phaseN P m L t h z r = standing P m L t h z +
      (h.2.map fun x => after (tick m L t x.1 z.2) (instant m L t z x) r).sum := by
  have p (x : TE) : after (tick m L t x.1 z.2) (instant m L t z x) r =
      ((if slot m L t x.1 = z.2 ∧ tick m L t x.1 z.2 ≤ r then change (stamps m x) (origin z.1)
        else 0 : ℤ):ℝ) := by
    simp only [after,Set.indicator_apply,Set.mem_Ici,instant]
    split_ifs <;> simp_all
  have e' := congrArg (Int.cast (R:=ℝ)) (mid_slot hm reg a ht (origin z.1) z.2 e)
  rw [Int.cast_list_sum,List.map_map,Int.cast_sub] at e'
  simp only [Function.comp_def] at e'
  rw [List.map_congr_left (fun x _ => p x),e',phaseN,standing]
  ring

theorem true_occupation (hm : 2 ≤ m) (reg : RegT m (0,0) h) (a : t ∈ Set.Ico 0 (dt m L))
    (ht : Clear m L t h) (P : Params) (z : Grid m L) :
    (∫ s in Set.Ico 0 1, phaseN P m L t h z s) = (standing P m L t h + err m L t h) z := by
  rw [Pi.add_apply,margin_eq reg]
  refine (integral_congr_ae ((ae_restrict_mem measurableSet_Ico).mono
    (fun s hs => phase_eqn hm reg a ht P z hs))).trans ?_
  exact (step_list (fun x : TE => tick m L t x.1 z.2) (instant m L t z) _ h.2).2
end Net
end FH.DT
#print axioms FH.DT.Net.true_occupation

