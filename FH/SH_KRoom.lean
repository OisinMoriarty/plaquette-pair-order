/-
  Every allowed pin price eventually supports four powers of the chosen depth exponent, uniformly over the three gauge modes.
-/
import FH.SH_KScale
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
open FH.QG.SH.MF FH.QG.SH.MF.Tr
variable {α ε A M R r σ : ℝ} {ι : Type} {S : Finset Pos}

variable {Y : Fixd}

theorem gap_floor (hy : FixOk Y) (he : SameP Y.P₀ c.P) (hd : 1 ≤ c.D) (hr : Range c)
    (md : Mode) (hq : 0 < q) :
    min q (((4/3:ℝ)^Y.P₀.δ-1)*cstar Y.P₀) * c.D^(Y.c₁-Y.P₀.δ) ≤ eta c md q * c.a := by
  have hd' : 0 < c.D := by linarith
  have hδ : 0 < Y.P₀.δ := by unfold Params.δ;linarith [hy.g11.1]
  have hz := sub_pos.mpr (Real.one_lt_rpow (show (1:ℝ) < 4/3 by norm_num) hδ)
  unfold eta
  split
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans ?_
    have h₁ := (Real.rpow_le_rpow_of_exponent_le hd (show Y.c₁-Y.P₀.δ ≤ Y.c₁ by linarith)).trans
      (at_high hy he hd)
    exact (mul_le_mul_of_nonneg_left h₁ hq.le).trans_eq (by ring)
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
    rw [same_δ he,sub_eq_add_neg Y.c₁,Real.rpow_add hd']
    have h := mul_le_mul_of_nonneg_left (scale hy he hd hr)
      (mul_nonneg hz.le (Real.rpow_nonneg hd'.le (-Y.P₀.δ)))
    linarith only [h]

theorem grow {x y t : ℝ} (h : x < y) (ht : 0 < t) :
    ∀ᶠ s : ℝ in atTop, s^x ≤ t*s^y := by
  filter_upwards [(tendsto_rpow_neg_atTop (sub_pos.mpr h)).eventually (gt_mem_nhds ht),
      eventually_gt_atTop 0] with s hs hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs.le (Real.rpow_nonneg hd.le _))
  rw [← Real.rpow_add hd]
  exact le_of_eq (by congr 1;ring)

theorem depth_room (hy : FixOk Y) (hq : 0 < q) :
    ∀ᶠ s : ℝ in atTop, ∀ c : Case, c.D = s → SameP Y.P₀ c.P → Range c → ∀ md : Mode,
      s^(4*Y.κd) ≤ eta c md q * c.a := by
  have hδ : 0 < Y.P₀.δ := by unfold Params.δ;linarith [hy.g11.1]
  have hc : 0 < cstar Y.P₀ := by unfold cstar;positivity
  have hz := sub_pos.mpr (Real.one_lt_rpow (show (1:ℝ) < 4/3 by norm_num) hδ)
  have hk : 4*Y.κd < Y.c₁-Y.P₀.δ := by
    unfold Params.δ;linarith [hy.g8.1,hy.g8.2,hy.g11.2.2.2.2.2.2]
  filter_upwards [grow hk (lt_min hq (mul_pos hz hc)),eventually_ge_atTop 1] with s hs hd
  intro c e he hr md
  subst s
  exact hs.trans (gap_floor hy he hd hr md hq)

#print axioms depth_room
end FH.QG.SH.Gauge
