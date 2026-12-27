/-
Rounded planes, lower widths and the lattice of each physical cell after fitting the virtual cell to the outside walls.
-/
import FH.C8_Warp
import FH.QF_Mk2
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}


theorem plane_mod {o a b : ℤ} (d : Bool) (ha : (b₀:ℤ) ∣ a-o) (hb : (b₀:ℤ) ∣ b-o)
    (k i : ℕ) : (b₀:ℤ) ∣ xplane o d a b k i - o := by
  induction k generalizing i with
  | zero => simp only [xplane]; split <;> assumption
  | succ k ih =>
    rw [xplane]
    split
    · exact ih _
    · unfold roundTo; split <;> simp

def cell (Q V : Box) (k : ℕ) (u : N3) :=
  (grid Q V k).bx V.ph (size V k) u (fun i => u i + 1)
namespace Fit
variable (h : Fit c Q V k)
include h
theorem xlatt (i : ℕ) : (b₀:ℤ) ∣ X Q V k i - V.ph.o.1 := by
  have a : (b₀:ℤ) ∣ Q.x1 - V.ph.o.1 := by simpa using dvd_add h.ax h.cube.1.1
  have b : (b₀:ℤ) ∣ Q.x1+Q.L1 - V.ph.o.1 := by
    rw [add_sub_right_comm];exact dvd_add a (by exact_mod_cast h.near.1.2.2.1)
  unfold X warp; split_ifs
  · exact a
  · exact b
  · refine plane_mod _ h.cube.1.1 ?_ _ _
    rw [add_sub_right_comm];exact dvd_add h.cube.1.1 (by exact_mod_cast h.cube.1.2.2.1)
theorem ylatt (i : ℕ) : (b₀:ℤ) ∣ Y Q V k i - V.ph.o.2 := by
  have a : (b₀:ℤ) ∣ Q.x2 - V.ph.o.2 := by simpa using dvd_add h.ay h.cube.1.2.1
  have b : (b₀:ℤ) ∣ Q.x2+Q.L2 - V.ph.o.2 := by
    rw [add_sub_right_comm];exact dvd_add a (by exact_mod_cast h.near.1.2.2.2)
  unfold Y warp; split_ifs
  · exact a
  · exact b
  · refine plane_mod _ h.cube.1.2.1 ?_ _ _
    rw [add_sub_right_comm];exact dvd_add h.cube.1.2.1 (by exact_mod_cast h.cube.1.2.2.2)

theorem width (d : Fin 3) (hi : i < 2 ^ k) :
    |(grid Q V k).P d (i+1) - (grid Q V k).P d i - size V k| ≤ c.k₀ := by
  fin_cases d
  · exact h.wx hi
  · exact h.wy hi
  · exact h.wz hi

theorem ok : (grid Q V k).Ok Q 16 := by
  refine ⟨by simp [grid], one_pos, le_rfl,fun d => ⟨by norm_num,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have hw := (abs_le.mp (h.width d (show i < 2 ^ k by simpa [grid,Gd.N] using hi))).1
    linarith [h.k0,h.room]
  all_goals simp [grid,Gd.N,X,Y,Z,warp_hi _ _ (show 0 < 2 ^ k from by positivity)]

theorem ends (hu : ∀ i, u i < 2 ^ k) :
    let W := cell Q V k u
    W.x1 + W.L1 = X Q V k (u 0+1) ∧ W.x2 + W.L2 = Y Q V k (u 1+1) ∧
    W.len = Z Q V k (u 2+1) - Z Q V k (u 2) ∧ W.t1 = Z Q V k (u 2+1) := by
  have hx := bx_x (lo := u) (hi := fun i => u i + 1) (ph := V.ph) (s := size V k)
    h.ok (fun i => ⟨Nat.lt_succ_self _, hu i⟩)
  simpa [cell,grid] using hx

theorem near_cell (hP : 0 ≤ c.cP) (hu : ∀ i, u i < 2 ^ k) : Near c (cell Q V k u) := by
  let W := cell Q V k u
  obtain ⟨x,y,t,-⟩ := h.ends hu
  have x0 : W.x1 = X Q V k (u 0) := by simp [W,cell,grid,Gd.bx]
  have y0 : W.x2 = Y Q V k (u 1) := by simp [W,cell,grid,Gd.bx]
  have a : (b₀:ℤ) ∣ W.x1 - W.ph.o.1 := by rw [x0]; exact h.xlatt _
  have b : (b₀:ℤ) ∣ W.x2 - W.ph.o.2 := by rw [y0]; exact h.ylatt _
  have c1 : (b₀:ℤ) ∣ W.x1 + W.L1 - W.ph.o.1 := by rw [x]; exact h.xlatt _
  have c2 : (b₀:ℤ) ∣ W.x2 + W.L2 - W.ph.o.2 := by rw [y]; exact h.ylatt _
  have lat : W.OnLattice := by
    have d : (b₀:ℤ) ∣ (W.L1:ℤ) := by simpa using dvd_sub c1 a
    have e : (b₀:ℤ) ∣ (W.L2:ℤ) := by simpa using dvd_sub c2 b
    exact ⟨a,b,by exact_mod_cast d,by exact_mod_cast e⟩
  have kn : Kn c W.s = c.k₀ := by
    exact min_eq_left (show c.k₀ ≤ size V k / 16 + 2*c.cP from by linarith [h.k0,h.room])
  change W.IsNearCube (Kn c W.s)
  rw [kn]
  refine ⟨lat,?_,?_,?_⟩
  · have m := h.wx (hu 0)
    rw [← x,← x0] at m
    simpa [W] using m
  · have m := h.wy (hu 1)
    rw [← y,← y0] at m
    simpa [W] using m
  · rw [t]; exact h.wz (hu 2)
end Fit
end FH.C8
#print axioms FH.C8.Fit.near_cell
