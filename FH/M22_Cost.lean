/- The perimeter, entropy and area terms are all budgeted in units of W times T. -/
import FH.M22_Frame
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

namespace Frame
variable (h : Frame c N W s t I f)
include h

theorem perimeter (hs : 0 ≤ c.P.σ) :
    c.D^3 * s^(c.P.σ-1) ≤ W*c.T := by
  have d := one_pos.trans_le h.size
  refine le_trans ?_ h.surface
  rw [Real.rpow_sub_one d.ne',power h]
  calc
    _ = c.D^2 * s^c.P.σ * N := by rw [←h.div];field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow d.le h.fits hs) (sq_nonneg _))
      (zero_le_one.trans h.depth)

theorem trim (hu : Width u s c.P.σ) {i : ι} (hi : i ∈ I) :
    wide (f i) u ^ 2 ≤ (300*s)^2 := by
  have a := h.box i hi
  have b := hu.nn
  have y := (f i).hlen
  unfold wide
  exact pow_le_pow_left₀ (by positivity) (by linarith [a.1,a.2.1,a.2.2,hu.fit,h.size]) _

theorem skin (hu : Width u s c.P.σ) (hs : 0 ≤ c.P.σ) :
    s^c.P.σ * (∑ i ∈ I, wide (f i) u ^ 2) ≤ 300^2*(W*c.T) := by
  have x := one_pos.trans_le h.depth
  have y := one_pos.trans_le h.size
  have b : (∑ i ∈ I, wide (f i) u ^ 2) ≤ I.card * (300*s)^2 := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      Finset.sum_le_sum fun i hi => h.trim hu hi
  refine (mul_le_mul (Real.rpow_le_rpow y.le h.fits hs) b
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Real.rpow_nonneg h.positive.le _)).trans ?_
  apply le_of_mul_le_mul_right _ (by positivity : 0 < N^2)
  rw [show c.D^c.P.σ*(I.card*(300*s)^2)*N^2 = 300^2*(c.D^(2+c.P.σ)*I.card) by
    rw [power h,←h.div];ring,mul_assoc (300^2)]
  exact mul_le_mul_of_nonneg_left h.area (by positivity)

theorem volume :
    (c.a*t)^2 * (∑ i ∈ I, (f i).vol) ≤ 64*(W*c.T) := by
  rw [mul_pow,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h.vol (sq_nonneg _)).trans_eq (by rw [time_eq];ring)

end Frame
#print axioms Frame.skin
#print axioms Frame.perimeter
end FH.M22
