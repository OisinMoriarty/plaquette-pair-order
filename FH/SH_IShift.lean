/-
  The old restriction may be dropped after paying the prescribed number of pins. The identity is pointwise even at simultaneous events.
-/
import FH.SH_ISplit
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

structure Shift (rk : RankRule) (c : Case) (w : Wit) (test pay : ℝ≥0∞)
    (β γ net d : ℝ) : Prop where
  pins : ∀ fl, value c w c.g fl ≠ 0 → net - γ ≤ d * (w.h fl).M
  raise : c.g ≤ Real.exp (-(β+d)) * gOf pay
  trials : ∀ fl, votes rk c w c.H fl = votes rk c w test fl

theorem Shift.point (a : Shift rk c w H Ha β γ B d) (fl : FreeList) :
    value c w c.g fl * er (Real.exp (β * (w.h fl).M)) ≤
      er (Real.exp (γ-B)) * value c w (gOf Ha) fl := by
  by_cases hv : value c w c.g fl = 0
  · rw [hv,zero_mul];exact zero_le _
  have h₁ := mul_le_mul_right' (value_pull (FH.U.gOf_nn _).1 a.raise c w fl)
    (er (Real.exp (β * (w.h fl).M)))
  rw [mul_right_comm _ (value _ _ _ _),expo] at h₁
  refine h₁.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _)
  nlinarith [a.pins fl hv]

theorem Shift.insert (a : Shift rk c w H Ha β γ B d) (h : FH.U.WitOk rk w c Cb)
    (f : FreeList → ℝ≥0∞) :
    w.mass rk c (fun fl => er (Real.exp (β * (w.h fl).M)) * f fl) ≤
      er (Real.exp (γ - B)) * Zw rk c.P (gOf Ha) w.b c.Φ w.ext w.Q (strip w.wall) w.G H w.Fl f := by
  rw [mass_eq,zw_strip,zw_split,mul_left_comm _ (fee _),←bill_mul _ _ ENNReal.ofReal_ne_top]
  apply mul_le_mul_left'
  refine bill_mono _ fun fl => ?_
  rw [a.trials]
  have he := mul_le_mul_right' (h.ev1 fl) (er (Real.exp (β * (w.h fl).M)) * f fl)
  rw [one_mul] at he
  refine (mul_le_mul_left' (mul_le_mul_left' he _) _).trans ?_
  rw [mul_left_comm (votes _ _ _ _ _),← mul_assoc,← mul_assoc (er (Real.exp (γ-B)))]
  exact mul_le_mul_right' (a.point _) _

theorem Shift.done (a : Shift rk c w H Ha β γ B d) (h : FH.U.WitOk rk w c Cb)
    (hb : 0 ≤ β) (hp : FH.F8.Price X (3/4*c.D) H Ha)
    (hl : er (Real.exp (c.P.p*w.Q.vol - w.B - B)) ≤ w.mass rk c (fun _ => 1)) :
    Nonempty (Offer rk X c w β γ) :=
  ⟨⟨H,Ha,B,hb,hp,strip_wall h,strip_ext h.ext,hl,a.insert h⟩⟩

#print axioms Shift.insert
#print axioms Shift.done
end FH.QG.SH.Gauge
