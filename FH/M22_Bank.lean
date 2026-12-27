/- The original annotated witness law pays for tests on all finite disjoint boxes. -/
import FH.M22_Charge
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

structure Bank (rk : RankRule) (c : Case) (w : Wit) (Z : ℝ) : Prop where
  sample : Sample rk c w
  pos : 0 < Z
  large : 512 ≤ c.D
  give : ∀ (N W s t : ℝ) (ι : Type) (I : Finset ι) (f : ι → Box),
    Frame c N W s t I f → ∀ o : Fin 3, Risk sample.mean
      (fun fl => amount (watch c w) o I f fl ≤ Z*(W/t)*stock c) (Real.exp (-c.T))

theorem bank (g : Market rk c w β γ α B C) (hw : w.A c γ ≤ CA*c.T) :
    Bank rk c w (price α B C CA) := by
  have d : 0 < c.D := by linarith [g.large]
  have p : 0 < c.a := amp_pos _ _ d
  have e : 0 < c.T := by rw [time_eq];positivity
  refine ⟨g.sample,price_pos g.quad g.skin g.area
    (pos_of_mul_pos_left (one_pos.trans_le (g.one.trans hw)) e.le),g.large,?_⟩
  intro N W s t ι I f h o
  obtain ⟨u,a,b⟩ := FH.QG.SH.Gauge.width (show 256 ≤ c.D/2 by linarith [g.large]) h.size
    (by linarith [h.fits] : s ≤ 8*(c.D/2)) g.sigma g.upper
  exact signs ((g.prices b a).tests o) (mul_pos p h.tilt) h.little h.sep (h.cost g b hw)

#print axioms bank
end FH.M22
