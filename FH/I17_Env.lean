/- Additional rules for placement majorants, restricted to the actual shift cube. -/
import FH.I17_Density
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}
variable {fl : FreeList} {W : Wit} {Y : Fixd} {r' : ℝ}
open FH.QG.SH.MF.Tr
variable {σ C D α L β γ Z κ ξ u₀ : ℝ} {v z₀ : V3}
    {V : Box} {T : Tile} {P : Params}
open FH.QG.SH.Gauge
namespace Grid
variable (g : Grid) {p q : Cell} {a b : ℤ} {s₀ : ℝ}
variable {A₀ : R12.Panel} {ρ : Cnd} {ph : Phase}
variable {J κ₀ A M ε : ℝ} {j₀ : ℕ}
variable {f h : V3 → ℝ≥0∞} {b₁ b₂ : ℝ≥0∞}

theorem env_scalar (a : ℝ≥0∞) (y : R12.Env κ u f b₁) :
    R12.Env κ u (fun v => a*f v) (a*b₁) := by
  obtain ⟨z,m,k,t⟩ := y
  refine ⟨fun v => a*z v,measurable_const.mul m,?_,?_⟩
  · unfold placeE at k ⊢
    rw [lintegral_const_mul a m,mul_left_comm]
    exact mul_le_mul_left' k _
  · filter_upwards [t] with v hv
    exact mul_le_mul_left' hv _

theorem env_cube (y : R12.Env κ u f b₁) (a : ∀ v ∈ cubeS κ u, h v ≤ f v) :
    R12.Env κ u h b₁ := by
  refine y.shrink ?_
  have m : MeasurableSet (cubeS κ u) :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  filter_upwards [ae_restrict_mem m] with v hv
  exact a v hv

theorem env_const (p : 0 < κ*u) (b₁ : ℝ≥0∞) :
    R12.Env κ u (fun _ => b₁) b₁ :=
  ⟨_,measurable_const,(placeE_const p _).le,Eventually.of_forall fun _ => le_rfl⟩

theorem env_sum (I : Finset ι) (b : ι → ℝ) (m : ∀ i ∈ I, 0 ≤ b i)
    (f : ι → V3 → ℝ≥0∞) (k : ∀ i ∈ I, R12.Env κ u (f i) (er (b i))) :
    R12.Env κ u (fun v => ∑ i ∈ I, f i v) (er (∑ i ∈ I, b i)) := by
  rw [ENNReal.ofReal_sum_of_nonneg m]
  exact R12.Env.sum I k

#print axioms env_cube
#print axioms env_sum
#print axioms env_scalar
end Grid
end FH.I17
