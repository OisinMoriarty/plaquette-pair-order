/-
FH.Ts17_Rates. Uniform large-side inequalities in the actual fixed parameters. The exponent margins are strictly inside F2.
-/
import FH.Ts17_Trace
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ts17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {lam : Record} {rk : RankRule}
  {θ η H D U : ℝ} {b : Bool} {h : MHist} {j m : ℕ} {c : Case} {w : Wit}
variable {rec : Record} {n : ℕ}
variable {L u : ℝ} {X : Fixd} {H₀ : ℝ≥0∞}

def factor (P : Params) : ℝ := 6*P.B + 4/P.h₀ * (2/tol P + 1)

structure Rates (P : Params) (D L : ℝ) : Prop where
  big : 1 < D
  hs : 0 < P.σ
  hp : 0 < P.h₀
  gr : 256 ≤ (P.B:ℝ)
  k : 0 < ratio P
  z : 0 < P.ζ
  small : P.ζ+41*P.σ ≤ 1
  room : 50*P.σ ≤ 1-2*P.γ
  eq : L = D^P.σ
  one : 1 ≤ L
  up : ratio P ≤ L
  log : Real.log D / Real.log 2 + 1 ≤ L
  half : 384/P.h₀ ≤ L
  fee : 2 * factor P ≤ L

theorem log_bound {s : ℝ} (p : 0 < s) :
    ∀ᶠ D : ℝ in atTop, Real.log D / Real.log 2 + 1 ≤ D^s := by
  have e := (isLittleO_log_rpow_atTop p).bound
    (show (0:ℝ) < Real.log 2 / 2 by have := Real.log_pos one_lt_two; positivity)
  filter_upwards [e,(tendsto_rpow_atTop p).eventually_ge_atTop 2,eventually_gt_atTop 1]
    with D h a d
  have p₂ := Real.log_pos one_lt_two
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg d.le),
    abs_of_nonneg (by positivity)] at h
  have : Real.log D / Real.log 2 ≤ D^s / 2 := by rw [div_le_iff₀ p₂];linarith
  linarith

theorem rates (hx : FixOk X) :
    ∀ᶠ D : ℝ in atTop, ∀ P, SameP X.P₀ P → Rates P D (D^P.σ) := by
  have s := hx.g11.1
  have t := tendsto_rpow_atTop s
  filter_upwards [eventually_gt_atTop 1,t.eventually_ge_atTop 1,log_bound s,
    t.eventually_ge_atTop (ratio X.P₀),t.eventually_ge_atTop (384/X.P₀.h₀),
    t.eventually_ge_atTop (2*factor X.P₀)] with D big one h k r f P same
  have e := same.2.2.1
  have a := same.2.2.2.1
  have b := same.2.2.2.2.2.2.1
  have w := same.2.2.2.2.2.2.2.2.1
  have z := ratio_same same
  rw [e]
  refine ⟨big,by rwa [e],by rw [b];exact hx.pos.1,B_ge hx same,?_,?_,?_,?_,
    by rw [e],one,by rwa [z],h,by rwa [b],?_⟩
  · rw [z];exact ratio_pos hx
  · rw [a];linarith [hx.g11.2.2.2.1]
  · rw [a,e];linarith [hx.g11.2.2.1]
  · rw [e,same.2.1];exact hx.g11.2.1.le
  · unfold factor tol;rw [w,b];exact f

#print axioms rates
end FH.Ts17
