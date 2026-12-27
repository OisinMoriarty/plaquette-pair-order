/-
FH.GX8_Linear. Absorb the length of the ordered time integral in the witness cost.
-/
import FH.GX8_Jensen
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.GX8
open FH FH.U FH.BP FH.HX.Cu FH.DR
open Classical
local notation "er" => ENNReal.ofReal

open FH.HX.Sh (ms MM Sx ms_list Sx_meas ind_t ind_f)
open FH.J17 (Legal)
variable {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    {Q : Box} {P : Params} {M : List Ev} {T r : ℝ} {c : Case} {w : Wit}
    {rk : RankRule} {D C γ : ℝ} {L : List ℝ}

variable {Y : Fixd} {X : FHG.Fix3} {rk₀ : FH.B.RankRule}
   {Df0 Cb CA q Cs ps : ℝ} {ℓ : ℝ≥0∞} {md : Mode} {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}

def funds (c : Case) (w : Wit) (γ : ℝ) := c.D^(2*c.P.δ)*w.A c γ

theorem funds_lb (d : 1 ≤ c.D) (hs : 0 ≤ c.P.σ) (g : 0 ≤ γ) :
    c.D ≤ funds c w γ ∧ c.D^c.P.δ*w.A c γ ≤ funds c w γ := by
  have y : 0 ≤ c.P.δ := by unfold Params.δ;positivity
  have a : c.D ≤ w.A c γ := by
    have u : c.D ≤ c.D^(2+c.P.σ) := by
      exact (Real.rpow_one c.D).symm.le.trans (Real.rpow_le_rpow_of_exponent_le d (by linarith))
    have z : 0 ≤ n3 w.b ^ 2 * c.D ^ 3 := by positivity
    unfold Wit.A
    linarith [le_max_right w.B 0]
  have p : 0 ≤ w.A c γ := by linarith
  exact ⟨a.trans (le_mul_of_one_le_left p (Real.one_le_rpow d (by positivity : 0 ≤ 2*c.P.δ))),
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le d (by linarith)) p⟩

theorem mean_linear {f : FreeList → ℝ} {s t : ℝ}
    (a : FM8.Controlled rk c w t) (hm : U.MeasOk rk) (hp : U.PotOkM c.P.ε₀ c.Φ)
    (he : FM w.ev) (p : 0 < s) (d : 256 ≤ c.D) (hs : 0 ≤ c.P.σ) (g : 0 ≤ γ)
    (y : 0 ≤ C) (e : w.Q.len = c.D)
    (u : w.E rk c (fun fl => E (f fl/s)) ≤ E (C*c.D^c.P.δ*w.A c γ + (w.Q.len+1))) :
    w.E rk c (fun fl => er (f fl)) ≤ er ((s*(C+2))*funds c w γ) := by
  have nn : 0 ≤ w.A c γ := by unfold Wit.A;positivity
  rw [e] at u
  refine (mean a hm hp he p (by positivity) u).trans (ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨z,b⟩ := funds_lb (w:=w) (by linarith : 1 ≤ c.D) hs g
  rw [mul_assoc s]
  exact mul_le_mul_of_nonneg_left (by linarith only [z,mul_le_mul_of_nonneg_left b y,d]) p.le
#print axioms mean_linear
end FH.GX8
