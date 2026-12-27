/-
Two-sided diagonal comparison of the periodic and open densities, including paths with zero weight.
-/
import FH.P84A_CloseEnergy
import FH.P84A_Compare
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : MPot} {ε : ℝ} {d u v n : ℕ} {X : Finset Cell}
  {a b c j : ℤ} {L : List Ev} {l l' : List Timed} {w y z : Word} {i k m : PA.KT d}

open FH.R4
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {x : Site}

variable {B : ℝ}

def periodic (P : Params) (Φ : MPot) (d u : ℕ) (i : PA.KT d)
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : ℝ≥0∞ :=
  weightT P 0 Fld.zero Φ (FH.P.TH d u (perW i) ts ev)

theorem periodic_eq (hd : 0 < d) (hs : ts ∈ Sx 0 u n) (i : PA.KT d)
    (ev : Fin n → FreeEvent) (P : Params) (Φ : MPot) :
    periodic P Φ d u i ts ev =
      if legal d (lst ts ev) ∧ run (acts d (lst ts ev)) (canonicalWord i) = some (canonicalWord i)
      then er (factor P (lst ts ev)) * er (Real.exp (torusPrice P Φ d u i ts ev))
      else 0 := by
  have hsk (fl : FreeList) : skewF Fld.zero fl = 1 := by simp [skewF,Fld.zero]
  have zero : Fld.zero.vec = 0 := by
    funext j
    fin_cases j <;> rfl
  unfold periodic weightT
  have cond :
      ((∀ q, okT d (ev q)) ∧
        ∃ w, run (FH.P.TH d u (perW i) ts ev).acts (perW i) = some w ∧
          ∀ x ∈ sites d, w x = perW i x) ↔
      (legal d (lst ts ev) ∧ run (acts d (lst ts ev)) (canonicalWord i) = some (canonicalWord i)) := by
    rw [closed_iff hd hs.1,legal_lst,acts_lst]
  refine if_congr cond ?_ rfl
  rw [hsk,mul_one,zero]
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
  rw [← ENNReal.ofReal_mul (factor_nn _ _),factor_lst]
  rfl

theorem close_point (hd : 2 ≤ d) (hu : 1 ≤ u) (hs : ts ∈ Sx 0 u n)
    (hΦ : FHGR.U.PotOkM ε Φ) (hB : 22 ≤ B) (P : Params)
    (i : PA.KT d) (ev : Fin n → FreeEvent) :
    er (Real.exp (-(B*d^2))) * density P Φ d 0 u i i (lst ts ev) ≤ periodic P Φ d u i ts ev ∧
      periodic P Φ d u i ts ev ≤
        er (Real.exp (B*d^2)) * density P Φ d 0 u i i (lst ts ev) := by
  rw [periodic_eq (by omega) hs,density]
  split
  next h =>
    have D := (closed_legal (d:=d) (by omega) hs i ev).mpr h
    have loss := abs_le.mp ((closing_price hd hu D hΦ P).trans
      (mul_le_mul_of_nonneg_right hB (sq_nonneg _)))
    constructor
    · exact exp_fee _ (by linarith only [loss.1])
    · rw [mul_left_comm (er (Real.exp _)) (er (factor _ _)),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
      exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (by linarith only [loss.2]))) _
  next => simp

theorem Zper_eq (hu : 1 ≤ u) (P : Params) (Φ : MPot) (d : ℕ) :
    FHG.Zper P 0 Fld.zero Φ d u = ∑ i : PA.KT d, ∑' n : ℕ, ∑' ev : Fin n → FreeEvent,
      ∫⁻ ts in Sx 0 u n, periodic P Φ d u i ts ev := by
  have eq (n : ℕ) : simplex (tbox d u) n = Sx 0 u n := by
    unfold simplex Sx
    rw [show (tbox d u).t1 = u by simp [tbox,Box.t1,show 0 < u from hu]]
    rfl
  have g : er ((0:ℝ) ^ (Finset.univ.filter fun q => (FHG.Graph.empty.node q).src ≠ 0).card *
      Real.exp (edgeXT .empty Fld.zero.vec)) = 1 := by
    simp [FHG.Graph.empty,edgeXT]
  unfold FHG.Zper FHG.ZT
  simp only [g,one_mul,eq,mul_one]
  rfl

#print axioms periodic_eq
#print axioms close_point
#print axioms Zper_eq
end FH.P84A
