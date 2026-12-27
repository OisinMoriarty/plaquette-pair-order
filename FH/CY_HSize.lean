/-
At the actual side L every stage below the top fits with one extra factor of the scale ratio.
The threshold depends only on the exponents F. Period (top stage) follows from Period (top - 1).
-/
import FH.CY_RThin
import FH.C_Fin
import FH.GR_8
import FH.U_C11
open MeasureTheory Filter Topology
noncomputable section
namespace FH.CY.GT
open FHG (Fix3 Par Thr Jd Rj)

theorem top_room (F : Fix3) (hF : F.Ok) :
    ∃ r : ℝ, ∀ (q : Par) (L : ℕ), 1 ≤ q.R₀ → r ≤ q.R₀ → 1 ≤ Jd F q L →
      200 * Rj F q (Jd F q L - 1) ≤ L → 200 * Rj F q (Jd F q L) ≤ L := by
  have hρ : 0 < F.rh := by linarith [hF.s.2.1]
  have h := (FH.C.log_small F.M (show (0:ℝ) < 1/2 by norm_num)).and
    (eventually_ge_atTop ((100*F.rh)^2))
  obtain ⟨r,hr⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop (0:ℝ)))
  refine ⟨r,fun q L h1 hq hj hL => ?_⟩
  have hR : q.R₀ ≤ Rj F q (Jd F q L - 1) := FHGR.Rj_ge hF (by linarith) _
  have hl : r ≤ L := by linarith
  obtain ⟨⟨ha,hb⟩,hc⟩ := hr L hl
  have hlt := FHGR.Rj_lt (F:=F) (q:=q) (d:=(L:ℝ)) (show Jd F q L - 1 < Jd F q L by omega)
  have hs : Rj F q (Jd F q L) = F.rh * Rj F q (Jd F q L - 1) := by
    unfold Rj
    rw [show F.rh ^ Jd F q L = F.rh ^ ((Jd F q L - 1)+1) by rw [Nat.sub_add_cancel hj],pow_succ]
    ring
  rw [← Real.sqrt_eq_rpow] at ha
  have hq0 : 100*F.rh ≤ Real.sqrt L :=
    (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr hb
  have he := Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) L)
  have hz := Real.sqrt_nonneg (L:ℝ)
  rw [hs]
  calc
    200*(F.rh*Rj F q (Jd F q L-1)) = 100*F.rh*(2*Rj F q (Jd F q L-1)) := by ring
    _ ≤ 100*F.rh*Real.sqrt L :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ Real.sqrt L*Real.sqrt L := mul_le_mul_of_nonneg_right hq0 hz
    _ = L := he

#print axioms top_room
end FH.CY.GT
