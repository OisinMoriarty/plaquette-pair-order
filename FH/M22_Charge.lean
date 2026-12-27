/- A single current constant suffices in all fixed-box and variable-depth tests. -/
import FH.M22_Cost
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.M22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T V K W t u s d r i j e z α β γ σ κ δ ε : ℝ}
   {m n k : ℕ} {S : Finset Pos} {f : ι → Box}
variable {CA ξ Z : ℝ} {X : FHG.Fix3} {Cs ps : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ} {U : Ultrafilter Trial}

def price (α B C CA : ℝ) :=
  fixedA α * CA + fixedB B + α*64 + 256*C*300^2 + 2

theorem price_pos (ha : 0 < α) (hb : 0 < B) (hc : 0 < C) (hd : 0 < CA) :
    0 < price α B C CA := by unfold price fixedA fixedB; positivity

namespace Frame
variable (h : Frame c N W s t I f)
include h

theorem quota_time :
    c.T ≤ W*c.T := by
  have := h.positive
  exact le_mul_of_one_le_left (by rw [time_eq];positivity) h.quota

theorem cost (g : Market rk c w β γ α B C) (hu : Width u s c.P.σ)
    (hw : w.A c γ ≤ CA*c.T) :
    Patch.rate (fixedA α*w.A c γ) (fixedB B*c.D^3) c.P.σ s +
      (∑ i ∈ I, (α*(c.a*t)^2*(f i).vol + (256*C*s^c.P.σ)*wide (f i) u ^2)) +
      I.card + c.T ≤ (c.a*t)*(price α B C CA*(W/t)*stock c) := by
  have a := g.quad
  have b := g.skin
  have v := g.area
  have d := h.positive
  have lo : 0 < c.a := amp_pos c.P c.H d
  have tt : 0 < c.T := by rw [time_eq];positivity
  have j : 0 < CA := pos_of_mul_pos_left (one_pos.trans_le (g.one.trans hw)) tt.le
  have f₁ := mul_le_mul_of_nonneg_left
    (hw.trans (mul_le_mul_of_nonneg_left h.quota_time j.le))
    (zero_le_one.trans (fixedA_le a))
  have f₂ := mul_le_mul_of_nonneg_left (h.perimeter g.sigma.le)
    ((by norm_num : (0:ℝ) ≤ 4096).trans (fixedB_le b))
  have f₃ := mul_le_mul_of_nonneg_left h.volume a.le
  have f₄ := mul_le_mul_of_nonneg_left (h.skin hu g.sigma.le)
    (by positivity : 0 ≤ 256*C)
  have p := h.tilt
  rw [show (c.a*t)*(price α B C CA*(W/t)*stock c) = price α B C CA*(W*c.T) by
    unfold stock;rw [time_eq];field_simp,
    Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  unfold Patch.rate price
  linarith only [f₁,f₂,f₃,f₄,h.count,h.quota_time]

end Frame
#print axioms Frame.cost
end FH.M22
