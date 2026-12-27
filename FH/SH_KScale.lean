/-
  F.20 for every allowed case. At the crossover one may use the direct minimum formula without an asymptotic split.
-/
import FH.SH_KPins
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

theorem cstar_le (hy : FixOk Y) : cstar Y.P₀ ≤ 1 := by
  have hx : 0 < Y.P₀.ξ₁ := by linarith [hy.g11.1,hy.g11.2.2.2.2.2.1]
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (by nlinarith [sq_nonneg (Y.P₀.K:ℝ)]) (by linarith)

theorem at_high (hy : FixOk Y) (he : SameP Y.P₀ c.P) (hd : 1 ≤ c.D) :
    c.D^Y.c₁ ≤ c.a*(c.a*c.D) := by
  have hd' : 0 < c.D := by linarith
  have ha : c.D^(-c.P.γ) ≤ c.a := le_max_left _ _
  have h₁ : c.D^(-c.P.γ) * (c.D^(-c.P.γ)*c.D) = c.D^(1-2*Y.P₀.γ) := by
    rw [he.2.1,←Real.rpow_add_one hd'.ne',←Real.rpow_add hd']
    congr 1;ring
  refine (Real.rpow_le_rpow_of_exponent_le hd hy.g7.2.1.le).trans ?_
  rw [←h₁]
  exact mul_le_mul ha (mul_le_mul_of_nonneg_right ha hd'.le) (by positivity)
    ((Real.rpow_nonneg hd'.le _).trans ha)

theorem at_low (hy : FixOk Y) (he : SameP Y.P₀ c.P) (hd : 1 ≤ c.D) (hr : Range c)
    (hf : c.H ≠ ⊤) : cstar Y.P₀*c.D^Y.c₁ ≤ c.a*c.H.toReal := by
  have hp : 0 < c.P.p₁ := by rw [he.2.2.2.2.2.1]; exact hy.g12.1
  have hc : 0 < cstar Y.P₀ := by unfold cstar;positivity
  have hd' : 0 < c.D := by linarith
  have hh := (ENNReal.ofReal_le_iff_le_toReal hf).mp hr
  rw [same_cstar he] at hh
  have ht : c.P.ξ₁*(-c.P.p₁) = -c.P.θ₁ := by unfold Params.ξ₁;field_simp
  have h₁ : c.D^Y.c₁ ≤ c.D^(c.P.ξ₁*(1-c.P.p₁)) := by
    rw [same_ξ he,he.2.2.2.2.2.1,mul_comm]
    exact Real.rpow_le_rpow_of_exponent_le hd hy.g7.2.2.le
  have h₂ : c.D^(c.P.ξ₁*(1-c.P.p₁)) = c.D^(-c.P.θ₁)*c.D^c.P.ξ₁ := by
    rw [←Real.rpow_add hd']
    congr 1;linarith
  have h₃ : 0 < c.H.toReal := lt_of_lt_of_le (by positivity) hh
  have h₄ : min (c.D^(-c.P.θ₁)) (c.H.toReal^(-c.P.p₁)) ≤ c.a := by
    rw [ENNReal.toReal_rpow]
    exact le_max_right _ _
  refine (mul_le_mul_of_nonneg_left h₁ hc.le).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right h₄ h₃.le))
  rw [min_mul_of_nonneg _ _ h₃.le]
  refine le_min ?_ ?_
  · rw [h₂,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  · rw [←Real.rpow_add_one h₃.ne',Real.rpow_mul hd'.le]
    have hk : -c.P.p₁+1 = 1-c.P.p₁ := by ring
    have hm : 0 ≤ 1-c.P.p₁ := by rw [he.2.2.2.2.2.1];linarith [hy.g12.2.1]
    rw [hk]
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hh hm)
    rw [Real.mul_rpow hc.le (by positivity)]
    exact mul_le_mul_of_nonneg_right (by
      simpa using Real.rpow_le_rpow_of_exponent_ge hc (cstar_le hy) (by linarith : 1-c.P.p₁ ≤ 1))
      (by positivity)

theorem scale (hy : FixOk Y) (he : SameP Y.P₀ c.P) (hd : 1 ≤ c.D) (hr : Range c) :
    cstar Y.P₀*c.D^Y.c₁ ≤ c.a*c.Hs := by
  rcases le_total (er (c.a*c.D)) c.H with h|h
  · rw [Case.Hs,min_eq_right h,ENNReal.toReal_ofReal (by
      have ha : 0 ≤ c.a := (show 0 ≤ c.D^(-c.P.γ) by positivity).trans (le_max_left _ _)
      positivity)]
    exact (mul_le_of_le_one_left (by positivity) (cstar_le hy)).trans (at_high hy he hd)
  · rw [Case.Hs,min_eq_left h]
    exact at_low hy he hd hr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)

#print axioms scale
end FH.QG.SH.Gauge
