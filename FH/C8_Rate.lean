/-
A single coefficient absorbs all perimeter terms on shifted outer tiles. The volume term for the unsigned count keeps exactly the increment 6/B².
-/
import FH.C8_Solve
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
open Classical
variable {f : Face} {w r : Record} {W : Box} {a ω : ℝ} {v : V3_D} {T : Tile} {j : ℕ} {hk : 5 ≤ k}
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile)
variable {y : N3}
variable {d : CoreDatum} {ts : Fin d.n → ℝ} {lam : Record} {Qc : Box} {b : Action}
  {L L' : List Action} {t : ℝ}
open FH.QG.SH.B (old layer)
variable {x : Site} {E : List Ev} {W₀ : ℝ → Word}
open FH.QG.SH.B (Good amount mem_layer mem_old)
variable {Pal : Palette} {l : Face → ℝ}
variable {J : ℕ} {κ R A U : ℝ}
variable {Cm U₀ w₁ : ℝ}


def coeff (B κ : ℝ) :=
  (2 * 1 * ((256+κ) + 2)^2 + (16 + 2 * (100 * B^2)) * (2*(256+κ)+7))
def keep (P : Params) (c : DConst) :=
  max 8 (max (coeff P.B c.k₀) (max (Ccnt (256+c.k₀+c.k₀) 0) (6*P.B + (256+c.k₀)+1)))

theorem keep8 (P : Params) (c : DConst) : 8 ≤ keep P c := le_max_left _ _

structure Rate (P : Params) (κ R y Cm A : ℝ) : Prop where
  b8 : (8192:ℝ) ≤ P.B
  bdiv : b₀ ∣ P.B
  low : (P.B:ℝ) ≤ R
  high : R ≤ 2 * P.B
  k0 : 0 ≤ κ
  amp : |y| * (2 * P.B)^2 ≤ 1
  widen : 32 * |y| ≤ A
  fee : coeff P.B κ ≤ Cm
  cnt : Ccnt (256+κ+κ) 0 ≤ Cm
  whole : 6 * P.B + (256+κ)+1 ≤ Cm

namespace Rate
variable {y : ℝ} (h : Rate P κ R y Cm A)
include h
theorem one : |y| * R^2 ≤ 1 := by
  have := h.low
  refine le_trans ?_ h.amp
  gcongr <;> first | exact h.high | linarith

theorem room : 2 * (|y| * R^2) / (P.B-257:ℝ)^2 ≤ A := by
  have h8 := h.b8
  have e : R ^ 2 ≤ 16 * (P.B-257:ℝ)^2 := by
    have hr : 0 ≤ R := by linarith [h.low]
    rw [show (16:ℝ) = 4^2 by norm_num,← mul_pow]
    gcongr;linarith [h.high]
  refine le_trans ?_ h.widen
  rw [div_le_iff₀ (by have : (0:ℝ)<P.B-257 := by linarith
                      positivity)]
  linarith [mul_le_mul_of_nonneg_left e (abs_nonneg y)]

theorem count (hw : 1 ≤ w₁) :
    (|y| * R^2 + 6) * (((w₁ + (256+κ+κ))/P.B+2)*((w₁ + (256+κ+κ))/P.B+2)) ≤
    (A + 6*((P.B:ℝ)^2)⁻¹)*w₁^2 + Cm*(1 + w₁ * Real.log (2+w₁)) := by
  have hh := h.k0
  have lw := QF.log2 hw
  have s := numSharp hw le_rfl h.b8 (by positivity) h.one
    (by positivity : 0 ≤ 256+κ+κ) (le_refl 0) (by simp) h.room
  exact s.trans (add_le_add_left (mul_le_mul_of_nonneg_right h.cnt (by positivity)) _)

theorem fl (hw : 1 ≤ w₁) {K : ℝ} (hk : K ≤ 13 * R^2 + 6)
    {m : ℝ} (hm : m = (w₁ + (256+κ))/(P.B-257)+2) :
    |y| * R^2 * (m*m) + (16+2*K) * (1+m+m) ≤
    A*w₁^2 + Cm*(1+w₁ * Real.log (2+w₁)) := by
  subst m
  have h8 := h.b8
  have hh := h.k0
  have n1 : 1 ≤ (P.B:ℝ)-257 := by linarith
  have hK : K ≤ 100 * (P.B:ℝ)^2 := by
    have l := h.low
    have m : R^2 ≤ (2*(P.B:ℝ))^2 := by gcongr <;> first | exact h.high | linarith
    nlinarith
  have lw := QF.log2 hw
  have he := numT (K:=100*(P.B:ℝ)^2) (by positivity) h.one (by positivity) hw n1
    (by positivity : 0 ≤ 256+κ)
  refine le_trans ?_ (he.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right h.fee (by positivity))))
  · have bl : 0 < (P.B:ℝ)-257 := by linarith
    gcongr
  · rw [← mul_div_assoc]
    exact mul_le_mul_of_nonneg_right h.room (sq_nonneg _)
end Rate
end FH.C8
#print axioms FH.C8.Rate.count
