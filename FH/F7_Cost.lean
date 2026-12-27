/-
FH.F7_Cost. A uniform bound in the exact witness cost A of (F9).
-/
import FH.F7_Refund
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F7
open FH FH.U FH.BP FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal

variable {P : Params} {Q : Box} {G : Graph} {lam : Record} {Φ : MPot} {ext : ExtM}
    {rk : RankRule} {rk₀ : B.RankRule} {F : Flag} {Fl : List Flag}
    {b : Fin 3 → ℝ} {g s r₀ d : ℝ} {H : ℝ≥0∞}

open FH.T FH.F8
variable {X : FHG.Fix3} {Cs ps : ℝ} {c : Case} {w : Wit}
    {Cb B C β γ : ℝ}

def boundC (P : Params) (B C : ℝ) :=
  1 + 8*B + C*(8*(3/4:ℝ)^(-1+P.σ)) + 32*(P.K:ℝ)

theorem boundC_pos (P : Params) (hb : 0 < B) (hc : 0 < C) :
    0 < boundC P B C := by unfold boundC;positivity

theorem boundC_same {P₀ : Params} (e : SameP P₀ P) (B C : ℝ) :
    boundC P B C = boundC P₀ B C := by
  unfold boundC;rw [e.2.2.1,e.2.2.2.2.2.2.2.2.2]

theorem scale_sq (s : ℝ) (hs : 1 ≤ s) (hσ : 0 ≤ P.σ) : s^2 ≤ s^(2+P.σ) := by
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le hs (le_add_of_nonneg_right hσ)

theorem bound_refund (hB : 0 < B) (hC : 0 < C) (hg : 0 ≤ γ) (hc : w.Q.IsCube)
    (sw : w.Q.s = c.D) (hd : 512 ≤ c.D) (hσ : 0 ≤ c.P.σ) :
    w.B + γ + B*n3 w.b^2 * w.Q.vol + C * (w.Q.vol*(3/4*c.D)^(-1+c.P.σ)) +
        level c.P c.D*w.Q.vol ≤ boundC c.P B C * w.A c γ := by
  have d : 0 < c.D := by linarith
  have v := size_vol (sized hc (by rw [sw];linarith))
  rw [sw] at v
  have k := scale_sq _ (by linarith : 1 ≤ c.D) hσ
  have p : 0 ≤ n3 w.b ^ 2 * c.D ^ 3 := by positivity
  have l : 0 ≤ c.D ^ (2 + c.P.σ) := by positivity
  have e0 : w.B+γ ≤ w.A c γ := by unfold Wit.A;linarith [le_max_left w.B 0]
  have e1 : n3 w.b^2*c.D^3 ≤ w.A c γ := by unfold Wit.A;linarith [le_max_right w.B 0]
  have e2 : c.D^(2+c.P.σ) ≤ w.A c γ := by unfold Wit.A;linarith [le_max_right w.B 0]
  have a : B*n3 w.b^2*w.Q.vol ≤ 8*B*w.A c γ := by
    linarith only [mul_le_mul_of_nonneg_left v (show 0 ≤ B*n3 w.b^2 by positivity),
      mul_le_mul_of_nonneg_left e1 hB.le]
  have b : C * (w.Q.vol*(3/4*c.D)^(-1+c.P.σ)) ≤
      C*(8*(3/4:ℝ)^(-1+c.P.σ))*w.A c γ := by
    rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_left
      ((cost_window d v _).trans (mul_le_mul_of_nonneg_left e2 (by positivity))) hC.le
  have f := (cost_level d v c.P).trans
    (mul_le_mul_of_nonneg_left (k.trans e2) (by positivity))
  unfold boundC
  linarith only [a,b,f,e0]
#print axioms bound_refund
end FH.F7
