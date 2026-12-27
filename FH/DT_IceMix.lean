/-
Turning the zero-field checkerboard count bound into the integrated bad-tile estimate at the prescribed field.
-/
import FH.DT_Ice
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

theorem ice_sample (hd : b₀ ∣ m) (lv : Level m L j (N+1))
    (p : t ∈ Set.Ico 0 (dt m L)) (h : THist) (hm : 0 < m) (z : Site) :
    phases m L z t (cutX m hm (frozenL (rj m j) j)) h ≤
      er (6*(m:ℝ)^2*rj m j) * er (ice m L t N h) := by
  have r : 0 < rj m j := by linarith [lv.width]
  have nn : 0 ≤ ice m L t N h := ice_nn h
  unfold phases cutX
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => frozen_nn r.le),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold frozenL
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun T ht => frozen_sample hd lv p h hm z
    (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have u : (((tilesAt j).filter (fun T => T.f.temporal = true)).card:ℝ) ≤ 6*4^j :=
    le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (card_tilesAt _)
  refine (mul_le_mul_of_nonneg_right u (by positivity)).trans_eq ?_
  unfold rj
  rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,mul_comm 2 j,pow_mul]
  field_simp

theorem ice_scale (a : Rows.Shape P m) (lv : Level m (binsT m) j (N+1)) (hA : 0 ≤ A') :
    rj m j * (A' + reserve P m (Nat.log 2 m - N)) ≤
      2*(m:ℝ)*Rows.share P m A' j := by
  have d := a.pos
  have r := Rows.r_pos a j
  have e := log_level lv
  have u : rj m j * reserve P m (Nat.log 2 m - N) ≤ 2 * (m:ℝ)^3 * (rj m j)^P.σ := by
    rw [show Nat.log 2 m - N = j+1 by omega,reserve]
    have v := Real.rpow_le_rpow (Rows.r_pos a (j+1)).le
      (show rj m (j+1) ≤ rj m j by rw [half_rj]; linarith) a.σ.le
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left v (sq_nonneg (m:ℝ))) (by positivity)) r.le)
      (le_of_eq ?_)
    unfold rj
    rw [pow_succ]
    field_simp
  have v : (m:ℝ) * Rows.share P m A' j = rj m j * A' + (m:ℝ)^3 * (rj m j)^P.σ := by
    unfold Rows.share
    field_simp
  rw [mul_assoc 2, v]
  linarith [mul_nonneg r.le hA]

theorem ice_collect (hd : b₀ ∣ m) (hm : 0 < m) (lv : Level m (binsT m) j (N+1))
    (a : Tilt P Φ m w A' C₃ V) (hC : 0 < C) (p : t ∈ Set.Ico 0 (dt m (binsT m)))
    (e : Moment0 P Φ m C N (ice m (binsT m) t N)) (z : Site) :
    ZperF P Φ m w (phases m (binsT m) z t (cutX m hm (frozenL (rj m j) j))) ≤
      er (denom m (binsT m)) *
        (er (12 * price C V * norm * Rows.share P m A' j) * Zper P Φ m w) := by
  refine le_trans (zf_mono (fun h => ice_sample hd lv p h hm z)) ?_
  rw [zf_smul _ ENNReal.ofReal_ne_top]
  have v := cash hC V
  have r := Rows.r_pos a.size j
  refine (er_smul (by positivity) (e.pay a hC) le_rfl).trans ?_
  refine normalized hd lv (by positivity) (Rows.share_nn a.size a.nn j) ?_
  have u := mul_le_mul_of_nonneg_left (ice_scale a.size lv a.nn)
    (show 0 ≤ 6*(m:ℝ)^2*price C V by positivity)
  linarith

def Checkers (P : Params) (Φ : ℕ → History → ℝ) (m : ℕ) [NeZero m] (C t : ℝ) : Prop :=
  ∀ i < Nat.log 2 m, Moment0 P Φ m C i (ice m (binsT m) t i)

theorem checker (hd : b₀ ∣ m) (hm : 0 < m) (hj : j ≤ lastLevel P.B m)
    (a : Tilt P Φ m w A' C₃ V) (hC : 0 < C)
    (e : ∀ t ∈ Set.Ico 0 (dt m (binsT m)), Checkers P Φ m C t) (z : Site) :
    mix P Φ m w z (cutX m hm (frozenL (rj m j) j)) ≤
      er (12 * price C V * norm * Rows.share P m A' j) * Zper P Φ m w := by
  have l := level a.size hj
  have g : 0 < Nat.log 2 m - j := by
    by_contra! q
    have b := l.big
    rw [Nat.eq_zero_of_le_zero q,pow_zero] at b
    linarith [l.width]
  obtain ⟨N,hN⟩ := Nat.exists_eq_succ_of_ne_zero g.ne'
  rw [hN] at l
  exact phase_bound hd hm (binsT m) a.meas jm_frozen z fun t p =>
    ice_collect hd hm l a hC p (e t p N (by omega)) z
end Net
end FH.DT
#print axioms FH.DT.Net.checker

