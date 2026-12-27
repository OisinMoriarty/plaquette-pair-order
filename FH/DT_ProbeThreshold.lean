/-
The required small-potential and large-side thresholds are uniform in the column height and the choice of probe times.
-/
import FH.DT_ProbeMiddle
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K


namespace Inspect
open Classical FH.F4 FH.BR Transfer Temporal Mirror
variable {m : ℕ} {Q B : Box} {P : Params} {Φ : FHG.MPot} {z : State}
variable {τ cμ cp C d e ε α t s x y : ℝ} {j : ℤ} {π : List Timed} {A B₁ : Finset ℝ}

def penal (τ cμ cp C : ℝ) := 720 + 1536*C + (cp+2*τ*cμ)*Probe.span τ
def rim (τ C : ℝ) := 3072*C + 4*Probe.speed τ * Probe.span τ

def tiny (τ cμ cp C : ℝ) := (gross τ/4)/(|penal τ cμ cp C|+1)
def wide (τ C : ℝ) := max 768 ((|rim τ C|+5)/(gross τ/4))

theorem tiny_pos (g : 0 < gross τ) : 0 < tiny τ cμ cp C := by unfold tiny; positivity

theorem profitable_of (g : 0 < gross τ) (hd : wide τ C ≤ d) (hε : 0 ≤ ε)
    (u : ε ≤ tiny τ cμ cp C) : profitable τ cμ cp C d ε := by
  have h1 := (max_le_iff.1 hd).1
  have t : 1 ≤ d := by linarith
  have t0 := zero_le_one.trans t
  have k : penal τ cμ cp C * ε ≤ gross τ/4 := by
    have a := (le_div_iff₀ (by positivity : 0 < |penal τ cμ cp C|+1)).1 u
    linarith [mul_le_mul_of_nonneg_right (le_abs_self (penal τ cμ cp C)) hε]
  have l : rim τ C * d + 5 ≤ gross τ/4*d^2 := by
    have a := (div_le_iff₀ (by positivity : 0 < gross τ/4)).1 (max_le_iff.1 hd).2
    linarith [mul_le_mul_of_nonneg_right (le_abs_self (rim τ C)) t0,
      mul_le_mul_of_nonneg_right a t0]
  have r := mul_le_mul_of_nonneg_right k (sq_nonneg d)
  unfold penal gross at r
  unfold rim gross at l
  unfold profitable expense seam envelope trial cap discount gross
  linarith only [r,l]

theorem ready {str q : ℝ} (ok : POk z.P τ cμ cp) (hs : FH.KQ.Sup z Φ)
    (ch : Chron z.Φ) (b : Bare z.P z.Φ C) (hC : 0 ≤ C)
    (h : 0 ≤ str) (he : 0 ≤ e) (hc : Partition.Cubic z m str q e)
    (hd : wide τ C ≤ d) (hε : z.P.ε₀ ≤ tiny τ cμ cp C) :
    Monitor z.P Φ m d τ cμ cp C (price z.P e d) := by
  have u := (max_le_iff.1 hd).1
  have g : 0 < gross τ := ok.tau ▸ gross_pos z.P
  exact ⟨ok,hs.2,hs.1 ▸ b,hC,u,price_nn _ he (by linarith),
    fun r p => thin_column hs hc h he ok.e0 ch hC b r p,profitable_of g hd ok.e0 hε⟩

end Inspect
end FH.DT
#print axioms FH.DT.Inspect.ready

