/-
The normal time cut follows exactly the time grid. Every spatial patch uses an integral number s of consecutive time slots, with no rounding error.
-/
import FH.DT_Span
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

theorem time_patch (e : 2^j*s = L) (k i : ℕ) (hm : 0 < m) (z : Site) (t : ℝ) :
    tplane (cutBox m hm (z,time m L t k)) j i = time m L t (k+i*s) := by
  rw [tplane,time_add]
  change time m L t k + (m:ℝ)*i/2^j = _
  have x : 0 < L := NeZero.pos _
  have g : (2:ℝ)^j*s = L := by exact_mod_cast e
  have d : 0 < (s:ℝ) := pos_of_mul_pos_right (g.symm ▸ (by exact_mod_cast x : 0 < (L:ℝ))) (by positivity)
  unfold dt
  rw [← g]
  field_simp
  push_cast
  ring

theorem floor_coord (m L : ℕ) [NeZero m] [NeZero L] (t u : ℝ) (i : ℕ) :
    (i:ℤ) ≤ ⌊(u-t)/dt m L⌋ ↔ time m L t i ≤ u := by
  rw [Int.le_floor,le_div_iff₀ (positive m L),time]
  push_cast
  constructor <;> intro <;> linarith

theorem time_scan (e : 2^j*s = L) (hi : i < 2^j) (k : ℕ)
    (hm : 0 < m) (z : Site) (t u v : ℝ) :
    (∑ l ∈ Finset.range s, if slot m L t u = ((k+i*s:ℕ):ZMod L)+l then v else 0) =
      if liftR m (time m L t k) u ∈ ivlt (cutBox m hm (z,time m L t k)) j i then v else 0 := by
  let x := liftR m (time m L t k) u
  let y := ⌊(x-t)/dt m L⌋
  have b : (k:ℤ) ≤ y ∧ y < (k:ℤ)+L := by
    have h : time m L t k ≤ x ∧ x < time m L t k + m := liftR_mem hm _ _
    refine ⟨(floor_coord _ _ _ _ _).2 h.1,?_⟩
    rw [← Int.natCast_add,← not_le,floor_coord,time_add,period]
    exact not_le_of_gt h.2
  have p : k+i*s+s ≤ k+L := by
    rw [add_assoc,← Nat.succ_mul,e.symm]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right s hi) k
  have q : ((k+i*s:ℕ):ℤ)+s ≤ (k:ℤ)+L := by exact_mod_cast p
  have a : (y:ZMod L) = slot m L t u := slot_lift _ _ _ _ _
  have w := scan L a b.1 b.2 (show (k:ℤ) ≤ ((k+i*s:ℕ):ℤ) by omega) q v
  rw [Int.cast_natCast] at w
  rw [w]
  have f : ((k+i*s:ℕ):ℤ) ≤ y ∧ y < ((k+i*s:ℕ):ℤ)+s ↔
      x ∈ ivlt (cutBox m hm (z,time m L t k)) j i := by
    rw [ivlt,Set.mem_Ico,time_patch e,time_patch e,add_mul,one_mul,← Nat.add_assoc,
      ← Int.natCast_add,← not_le]
    exact and_congr (floor_coord _ _ _ _ _) ((not_congr (floor_coord _ _ _ _ _)).trans not_le)
  simp only [f,x]

theorem side_scan (hd : b₀ ∣ m) (hk : k < 2^j) (x o : ℤ) (v : ℝ) :
    (∑ i ∈ Finset.range (width m j k), if (x:ZMod m) = ((o+start m j k:ℤ):ZMod m) + i
      then v else 0) =
    if (liftZ m o x:ℝ) ∈ Set.Ico (xp m o j k:ℝ) (xp m o j (k+1)) then v else 0 := by
  obtain ⟨a,b⟩ := start_range hd hk
  obtain ⟨u,w,h⟩ := lfZ (NeZero.pos m) o x
  have h' : ((liftZ m o x:ℤ):ZMod m) = (x:ZMod m) := (ZMod.intCast_eq_intCast_iff _ _ _).2 h
  rw [scan m h' u w (by omega : o ≤ o+start m j k) (by omega : o+start m j k+width m j k ≤ o+m)]
  simp only [xmem hd]

end Net
end FH.DT
#print axioms FH.DT.Net.time_scan
#print axioms FH.DT.Net.side_scan

