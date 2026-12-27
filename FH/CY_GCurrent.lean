/-
The three ordinary field factors and the skew correction in the actual current normalization.
-/
import FH.CY_GFactor
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.RiskH.Wire FH.RiskH.Charts
open FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Bridge
open FHG (tbox redT)
variable {d J : ℕ} {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
  {x y : Pl d} {t : ℝ} {j : Fin J}

variable [NeZero d] {n : ℕ} {P : Params} {g : ℝ} {f : FHG.Fld}
  {ts : Fin n → ℝ} {ev : Fin n → EvT d} {w : PA.KT d} {Γ : FHG.Graph}
  {ω : Hs d}

open FH.R4 (TV chain Srt Dst One)
open FH.PD (hc)
variable {L : List Timed} {a : ℝ × Ac d} {z : Site}

variable [NeZero J]

open FH.PD (taR wR)
open FHG (er)

omit [NeZero d] in
theorem current_eq (P : Params) (f : FHG.Fld) (d J : ℕ) [NeZero J]
    (e : Fin n → FreeEvent) (s : ℝ) :
    ∑ i, f.vec i * current P (tbox d J) e s i =
      ∑ i, dsp f (e i) + f.v * (s - P.ν * ((d:ℝ)^2 * J)) := by
  have v : (tbox d J).vol = (d:ℝ)^2 * J := by
    have l : (tbox d J).len = J := if_pos (NeZero.pos J)
    unfold Box.vol
    rw [l]
    change (d:ℝ) * d * J = _
    ring
  rw [Fin.sum_univ_three]
  simp only [current,FHG.Fld.vec,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,v]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases e i with
  | pin => simp [dsp]
  | move x b a b' c' d' => cases b <;> simp [dsp]

omit [NeZero d] in
theorem skew_nn (hs : |f.s| ≤ 1/2) (e : EvT d) :
    0 ≤ 1 + f.s * FHG.skw f.hor e.1 := by
  have h : |FHG.skw f.hor e.1| ≤ 2 := by
    obtain ⟨a,ha⟩ := e
    have ht := evo_mem.mp ha
    cases a with
    | move x h a b a' b' => exact FHG.skw_le _ _ _ _ _ _ _ ht.2
    | pin => simp [FHG.skw]
  have a := mul_le_mul hs h (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at a
  linarith [(abs_le.mp a).1]

omit [NeZero d] [NeZero J] in
theorem skew_eq (hs : |f.s| ≤ 1/2) (ev : Fin n → EvT d) (ts : Fin n → ℝ) :
    FHG.skewF f ⟨n,ts,fun i => (ev i).1⟩ =
      er (∏ i, (1 + f.s * FHG.skw f.hor (ev i).1)) :=
  (ENNReal.ofReal_prod_of_nonneg fun i _ => skew_nn hs (ev i)).symm

#print axioms current_eq
end FH.CY.GT
