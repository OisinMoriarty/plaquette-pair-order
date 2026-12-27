/-
During a mesh slot the change in occupation is exactly the contribution of the movements seen so far, even across time zero.
-/
import FH.DT_Ramp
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

def progress (m L : ℕ) [NeZero L] (t : ℝ) (k : ZMod L) (s : ℝ) :=
  time m L t k.val + s * dt m L

theorem progress_slot (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (k : ZMod L)
    (e : r ∈ Set.Ico 0 1) :
    progress m L t k r ∈ Set.Ico (time m L t k.val) (time m L t (k.val+1)) := by
  rw [progress,time_add,Nat.cast_one,one_mul]
  exact ⟨le_add_of_nonneg_right (mul_nonneg e.1 (positive _ _).le),
    add_lt_add_left (mul_lt_of_lt_one_left (positive _ _) e.2) _⟩

theorem progress_end (a : t ∈ Set.Ico 0 (dt m L)) (k : ZMod L) (e : r ∈ Set.Ico 0 1) :
    progress m L t k r ∈ Set.Ico 0 (t+m) := by
  have b := progress_slot m L t k e
  have z := (time_strict m L t).monotone (Nat.succ_le_of_lt k.val_lt)
  rw [time_L] at z
  exact ⟨(in_time a k.val_lt).1.trans b.1,b.2.trans_le z⟩

theorem reduce_time {v : ℝ} (hm : 0 < m) (a : v ∈ Set.Ico 0 (2*m:ℝ)) :
    liftR m 0 v = if (m:ℝ) ≤ v then v-m else v := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  rw [liftR,sub_zero]
  split
  next p =>
    have y : ⌊v/m⌋ = 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨(one_le_div h).2 p,(div_lt_iff₀ h).2 (by linarith [a.2])⟩
    simp [y]
  next p =>
    rw [Int.floor_eq_zero_iff.2 ⟨div_nonneg a.1 h.le,(div_lt_one h).2 (lt_of_not_ge p)⟩]
    simp

theorem progress_change (a : t ∈ Set.Ico 0 (dt m L)) (k : ZMod L) (e : r ∈ Set.Ico 0 1)
    (b : 0 < u) (b' : u < m) (p : ∀ i < L, u ≠ time m L t i) (x : ℤ) :
    (if slot m L t u = k ∧ tick m L t u k ≤ r then x else 0) =
    (if u ≤ liftR m 0 (progress m L t k r) then x else 0) -
    (if u ≤ time m L t k.val then x else 0) +
    (if (m:ℝ) ≤ progress m L t k r then x else 0) := by
  have v := progress_end a k e
  have g := progress_slot m L t k e
  have y : t < m := by simpa only [time_zero] using (in_time a (NeZero.pos L)).2
  have f : t ≤ time m L t k.val := by
    simpa only [time_zero] using (time_strict m L t).monotone (Nat.zero_le _)
  have x₀ := p k.val k.val_lt
  have s := (in_time a k.val_lt).2
  have hx : u ≠ t := by simpa only [time_zero] using p 0 (NeZero.pos L)
  have z : tick m L t u k ≤ r ↔ rr m t u ≤ progress m L t k r := by
    rw [tick,div_le_iff₀ (positive _ _),progress]
    constructor <;> intro <;> linarith
  rw [reduce_time (NeZero.pos m) (show progress m L t k r ∈ Set.Ico 0 (2*m:ℝ) from
    ⟨v.1,by linarith [v.2]⟩)]
  simp only [slot_window a k b b' p,z]
  have g₀ := g.1
  have g₁ := g.2
  have v₁ := v.2
  unfold rr
  split_ifs <;> grind

theorem mid_slot (hm : 2 ≤ m) (reg : RegT m (0,0) h) (a : t ∈ Set.Ico 0 (dt m L))
    (ht : Clear m L t h) (x : Site) (k : ZMod L) (e : r ∈ Set.Ico 0 1) :
    (h.2.map fun u => if slot m L t u.1 = k ∧ tick m L t u.1 k ≤ r
      then change (stamps m u) x else 0).sum =
      (h.word m (liftR m 0 (progress m L t k r)) x).n - (h.word m (time m L t k.val) x).n := by
  rw [List.map_congr_left (fun u hu =>
    progress_change a k e (reg.rng u hu).1 (reg.rng u hu).2 (ht u hu) (change (stamps m u) x)),
    List.sum_map_add,sub_sum,word_change hm reg,word_change hm reg]
  by_cases hk : (m:ℝ) ≤ progress m L t k r
  · simp only [if_pos hk,closed_change reg]
    ring
  · simp [hk]
end Net
end FH.DT
#print axioms FH.DT.Net.mid_slot

