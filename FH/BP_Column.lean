/-
FH.BP_Column. Stability of site membership under all phase-dependent rounding conventions.
-/
import FH.BP_Planes
import FH.F_Cite4
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

variable {u : ℝ}

theorem apart (hu : 0 < u) (i : Axis) (x a : ℝ) {s : V3 → ℝ}
    (h : ∀ v, |s v - (coord i v+a)| ≤ 256) :
    Cover u (4096/u) (fun v => 4 < |x-s v|) := by
  have t := outside hu (show (0:ℝ) ≤ 512 by norm_num) i (x-a)
  rw [show (8:ℝ)*512=4096 by norm_num] at t
  refine t.weaken ?_
  intro v _ e
  by_contra! no
  have k := abs_le.mp (h v)
  exact e.not_ge (abs_le.mpr ⟨by linarith [abs_le.mp no],by linarith [abs_le.mp no]⟩)

theorem same_side {x y z : ℝ} (h : |x-y| ≤ 4) (e : 4 < |x-z|) :
    (z ≤ x ↔ z ≤ y) ∧ (x < z ↔ y < z) ∧ (z < x ↔ z < y) := by
  rw [abs_le] at h
  rcases lt_abs.mp e with a|a <;> exact
    ⟨⟨fun _ => by linarith,fun _ => by linarith⟩,⟨fun _ => by linarith,fun _ => by linarith⟩,
      ⟨fun _ => by linarith,fun _ => by linarith⟩⟩

theorem same_column (hu : 0 < u) (i : Axis) (z : ℝ) (o : ℤ) (up : Bool)
    {x y : ℤ} (h : |x-y| ≤ 1) :
    let s := fun v => rndR o up (z+1/2+coord i v - Lof u/2)
    Cover u (8192/u)
      (fun v => (s v ≤ x ∧ x < s v + Lof u) ↔ (s v ≤ y ∧ y < s v + Lof u)) := by
  intro s
  have hs (v : V3) : |(s v:ℝ)-(z+1/2+coord i v - Lof u/2)| ≤ 256 := rndR_near ..
  have a := apart hu i x (z+1/2-Lof u/2) (s:=fun v => (s v:ℝ)) fun v => by
    rw [show coord i v+(z+1/2-Lof u/2) = z+1/2+coord i v-Lof u/2 by ring]; exact hs v
  have b := apart hu i x (z+1/2+Lof u/2) (s:=fun v => (s v:ℝ)+Lof u) fun v => by
    rw [show (s v:ℝ)+Lof u-(coord i v+(z+1/2+Lof u/2)) =
      (s v:ℝ)-(z+1/2+coord i v - Lof u/2) by ring]; exact hs v
  have k := a.both b
  rw [← add_div,show (4096:ℝ)+4096=8192 by norm_num] at k
  have hx : |(x:ℝ)-y| ≤ 4 := by exact_mod_cast h.trans (show (1:ℤ) ≤ 4 by norm_num)
  refine k.weaken ?_
  intro v _ t
  have p := (same_side hx t.1).1
  have q := (same_side hx t.2).2.1
  dsimp only at p q
  exact_mod_cast and_congr p q
#print axioms same_column
end FH.BP
