/-
  The gap at three quarters of the parent side pays a positive fraction of the scaled test price, uniformly through infinite prices.
-/
import FH.SH_INet
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Gauge
open FH
local notation "er" => ENNReal.ofReal

open FH.T FH.F8
variable {X : FHG.Fix3} {Cs ps : ℝ} {rk : RankRule} {c : Case} {w : Wit}
variable {Q : Box} {P : Params} {G : Graph} {lam : Record} {F : Flag}
variable {H Ha H' : ℝ≥0∞} {g g' γ β d s u B C Cb : ℝ}
variable {x : Fin 3 → ℝ} {Φ : MPot} {E : ExtM} {Fl : List Flag}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {fl : FreeList}
variable {md : Mode} {q L Df0 CA : ℝ} {ℓ : ℝ≥0∞}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}

def lowered (c : Case) := er (1 - (3/4*c.D)^(-c.P.δ)) * c.H

def gap (c : Case) := ((4/3:ℝ)^c.P.δ-1)*c.D^(-c.P.δ)

theorem gap_eq (hd : 0 ≤ c.D) :
    gap c = (3/4*c.D)^(-c.P.δ) - c.D^(-c.P.δ) := by
  rw [gap,Real.mul_rpow (by norm_num) hd,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3/4),
    ← Real.inv_rpow (by norm_num),show ((3:ℝ)/4)⁻¹ = 4/3 by norm_num]
  ring

theorem gap_pos (hd : 2 ≤ c.D) (hp : 0 < c.P.δ) : 0 < gap c := by
  have hu : 1 < (4/3:ℝ)^c.P.δ := Real.one_lt_rpow (by norm_num) hp
  unfold gap
  exact mul_pos (sub_pos.mpr hu) (by positivity)

theorem lower_top (hd : 2 ≤ c.D) (hp : 0 < c.P.δ) (h : B9 c.P c.D c.H c.Hact)
    (hh : c.H = ⊤) : c.Hact = ⊤ := by
  have hu : 0 < 1 - c.D^(-c.P.δ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith))
  apply top_unique
  refine le_trans ?_ h.1
  rw [hh,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hu).ne']

theorem gap_cost (hd : 2 ≤ c.D) (hp : 0 < c.P.δ) (h : B9 c.P c.D c.H c.Hact) :
    c.g ≤ Real.exp (-(gap c*c.Hs)) * gOf (lowered c) := by
  have hl : 0 < 1 - (3/4*c.D)^(-c.P.δ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith))
  have hu : 0 < 1 - c.D^(-c.P.δ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith))
  unfold Case.g gOf
  by_cases hh : c.H = ⊤
  · rw [if_pos (lower_top hd hp h hh)]
    split <;> positivity
  have hf := ne_top_of_le_ne_top hh h.2
  have hz : lowered c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hh
  have ht := ENNReal.toReal_mono hf h.1
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hu.le] at ht
  rw [if_neg hf,if_neg hz,←Real.exp_add,Real.exp_le_exp,lowered,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hl.le]
  have hn : c.Hs ≤ c.H.toReal := ENNReal.toReal_mono hh (min_le_left _ _)
  have hv := mul_le_mul_of_nonneg_left hn (gap_pos hd hp).le
  rw [gap_eq (by linarith : 0 ≤ c.D)] at hv ⊢
  nlinarith

#print axioms gap_cost
end FH.QG.SH.Gauge
