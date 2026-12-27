/-
The wrap-around time slot. Its indicator is a difference of cumulative indicators with a full-period correction exactly at the seam.
-/
import FH.DT_Grid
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

theorem slot_window (a : t ∈ Set.Ico 0 (dt m L)) (k : ZMod L) (b : 0 < u) (b' : u < m)
    (e : ∀ i < L, u ≠ time m L t i) :
    slot m L t u = k ↔
    time m L t k.val ≤ rr m t u ∧ rr m t u < time m L t (k.val+1) := by
  have hL := NeZero.pos L
  have t1 : t < m := by simpa only [time_zero] using (in_time a hL).2
  have x : u ≠ t := by simpa only [time_zero] using e 0 hL
  have s := liftR_mem (NeZero.pos m) t u
  have v := slot_iff (m:=m) (L:=L) (k:=0) (t:=t) (u:=liftR m t u)
    (by simpa only [Nat.zero_add,time_zero,time_L,Set.mem_Ico] using s)
    (Nat.zero_le k.val) (by simpa only [Nat.zero_add] using k.val_lt)
  rw [slot_lift,liftR_rr a.1 t1 b b' x,Set.mem_Ico,show (k.val:ZMod L) = k by simp] at v
  exact v

theorem slot_change (a : t ∈ Set.Ico 0 (dt m L)) (k : ZMod L) (b : 0 < u) (b' : u < m)
    (e : ∀ i < L, u ≠ time m L t i) (x : ℤ) :
    (if slot m L t u = k then x else 0) =
    (if u ≤ time m L t (k+1).val then x else 0) -
    (if u ≤ time m L t k.val then x else 0) + (if k.val+1 = L then x else 0) := by
  have p := k.val_lt
  have x0 := e k.val p
  have s := (in_time a p).2
  have q : t ≤ time m L t k.val := by
    simpa only [time_zero] using (time_strict m L t).monotone (Nat.zero_le k.val)
  have nk : (k+1).val = (k.val+1)%L := by
    rw [show (k+1:ZMod L) = ((k.val+1:ℕ):ZMod L) by simp,ZMod.val_natCast]
  simp only [slot_window a k b b' e,nk]
  unfold rr
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt p) with v|v
  · rw [Nat.mod_eq_of_lt v,if_neg (ne_of_lt v)]
    have y := e _ v
    have z := (in_time a v).2
    have o := time_strict m L t (Nat.lt_succ_self k.val)
    split_ifs <;> simp_all only [sub_zero,sub_self,add_zero] <;> grind
  · have nt : u ≠ t := by simpa only [time_zero] using e 0 (NeZero.pos L)
    change k.val+1 = L at v
    rw [v,Nat.mod_self,time_zero,time_L,if_pos rfl]
    split_ifs <;> simp_all only [sub_zero,sub_self] <;> grind

end Net
end FH.DT
#print axioms FH.DT.Net.slot_change

