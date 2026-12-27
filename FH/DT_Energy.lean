/-
Reducing the integrated trace on actual cuts to uniform-on-phase exponential moments of the three volume currents, with no tilt.
-/
import FH.DT_MeshCost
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

def Energy (P : Params) (Φ : ℕ → History → ℝ) (m : ℕ) [NeZero m] (C t : ℝ) : Prop :=
  ∃ Y : ℕ → THist → ℝ,
    (∀ h, RegT m (0,0) h → Clear m (binsT m) t h →
      Packed P m (binsT m) t h (Nat.log 2 m) (fun i => Y i h)) ∧
    (∀ i ≤ Nat.log 2 m, Moment0 P Φ m C i (Y i))

theorem cash (hC : 0 < C) (V : ℝ) : 0 ≤ price C V := by unfold price; positivity

theorem charge_sum (a : Tilt P Φ m w A' C₃ V) (hC : 0 < C)
    (lv : Level m (binsT m) j N) {Y : ℕ → THist → ℝ}
    (y : ∀ i ≤ Nat.log 2 m, Moment0 P Φ m C i (Y i)) :
    ZperF P Φ m w (fun h => ∑ i ∈ Finset.range (N+1), er ((2:ℝ)^i) * er (Y i h)) ≤
      er (price C V * ((2 + geom P.σ) * (m:ℝ) * Rows.share P m A' j)) * Zper P Φ m w := by
  have k (i : ℕ) (hi : i ∈ Finset.range (N+1)) := y i (by
    have := log_level lv
    have := Finset.mem_range.1 hi
    omega)
  rw [zf_sum a.meas _ (fun i h => er ((2:ℝ)^i) * er (Y i h))
    (fun i hi x n ev => ((k i hi).meas x n ev).const_mul _)]
  refine er_sum (fun i => price C V * ((2:ℝ)^i * (A' + reserve P m (Nat.log 2 m - i)))) ?_ ?_ ?_
  · intro i _
    exact mul_nonneg (cash hC _) (mul_nonneg (by positivity)
      (add_nonneg a.nn (reserve_nn a.size _)))
  · intro i hi
    rw [zf_smul _ ENNReal.ofReal_ne_top]
    exact er_smul (by positivity) ((k i hi).pay a hC) (le_of_eq (by ring))
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (account a.size lv a.nn) (cash hC _)

theorem collect (hd : b₀ ∣ m) (hm : 0 < m) (lv : Level m (binsT m) j N)
    (a : Tilt P Φ m w A' C₃ V) (hC : 0 < C)
    (p : t ∈ Set.Ico 0 (dt m (binsT m))) (e : Energy P Φ m C t) (z : Site) :
    ZperF P Φ m w (phases m (binsT m) z t (cutX m hm (trL P (rj m j) j))) ≤
      er (denom m (binsT m)) *
        (er (1872 * price C V * (2 + geom P.σ) * norm * Rows.share P m A' j) * Zper P Φ m w) := by
  obtain ⟨Y,k,y⟩ := e
  have b := charge_sum a hC lv y
  let X := fun h => ∑ i ∈ Finset.range (N+1), er ((2:ℝ)^i) * er (Y i h)
  refine le_trans (b:=ZperF P Φ m w (fun h => er (1872*(m:ℝ)^2)*X h))
    (zf_clear hd hm (binsT m) t ?_) ?_
  · intro h r q
    have hN : N ≤ Nat.log 2 m := by have := log_level lv; omega
    have u : Packed P m (binsT m) t h N (fun i => Y i h) := fun i hi => k h r q i (hi.trans hN)
    refine (sample_tr hd lv r p q u hm z).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    unfold total X
    rw [ENNReal.ofReal_sum_of_nonneg (fun i hi =>
      mul_nonneg (by positivity) (u i (Nat.le_of_lt_succ (Finset.mem_range.1 hi))).1)]
    exact congrArg (fun s => er (1872*(m:ℝ)^2)*s)
      (Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (by positivity))
  · rw [zf_smul _ ENNReal.ofReal_ne_top]
    refine (er_smul (by positivity) b le_rfl).trans ?_
    have g : 0 < 2 + geom P.σ := by linarith [geom_one a.size.σ]
    have v := cash hC V
    exact normalized hd lv (by positivity) (Rows.share_nn a.size a.nn j) (le_of_eq (by ring))

theorem trace (hd : b₀ ∣ m) (hm : 0 < m) (hj : j ≤ lastLevel P.B m)
    (a : Tilt P Φ m w A' C₃ V) (hC : 0 < C)
    (e : ∀ t ∈ Set.Ico 0 (dt m (binsT m)), Energy P Φ m C t) (z : Site) :
    mix P Φ m w z (cutX m hm (trL P (rj m j) j)) ≤
      er (1872 * price C V * (2 + geom P.σ) * norm * Rows.share P m A' j) * Zper P Φ m w :=
  phase_bound hd hm (binsT m) a.meas jm_tr z fun t p => collect hd hm (level a.size hj) a hC p (e t p) z
end Net
end FH.DT
#print axioms FH.DT.Net.trace

