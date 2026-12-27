/-
FH.Gc7_Tilt. A two-sided bound for the current and product of skew factors at each ordered history.
-/
import FH.Gc7_Rate
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Gc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g a t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {Φ : FHG.MPot} {G : FHG.Graph} {rk : FHG.RankRule} {H : ℝ≥0∞}
  {Fl : List FHG.Flag} {f : FreeList → ℝ≥0∞}
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par}
  {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}
variable {Ξ : History → ℝ} {B A S R r l : ℝ} {mk : FHG.Marks}
open FH.Tm7 (boosted)
def drop (y : FHG.Fld) (n : ℕ) (Q : Box) : ℝ := y.nm * (10*n + 8*Q.vol)
def tilted (P : Params) (g : ℝ) (y : FHG.Fld) (Ψ : History → ℝ)
    (Q : Box) (w v : Word) (pres : List Timed) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :=
  weight P g y.vec Ψ Q w v pres ts ev * FHG.skewF y ⟨n,ts,ev⟩


theorem tilt_alg (i z c n v : ℝ) (k x : ℝ≥0∞)
    (h : |i| ≤ c*(2*n+8*v)) (p : 0 ≤ c*n)
    (hl : E (-(8*c*n)) ≤ x) (hu : x ≤ E (4*c*n)) :
    k * E (z - c*(10*n+8*v)) ≤ k * E (i+z) * x ∧
    k * E (i+z) * x ≤ k * E (z + c*(10*n+8*v)) := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  constructor
  · refine le_trans ?_ (mul_le_mul_left' hl (k * E (i+z)))
    rw [mul_assoc,← BP.E_add]
    exact mul_le_mul_left' (E_le (by linarith)) _
  · refine (mul_le_mul_left' hu (k * E (i+z))).trans ?_
    rw [mul_assoc,← BP.E_add]
    exact mul_le_mul_left' (E_le (by linarith)) _

theorem tilt (hν : |P.ν| ≤ 6) (hy : y.nm ≤ 1/16) (g : ℝ) (Ψ : History → ℝ)
    (Q : Box) (w v : Word) (pres : List Timed) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    let z := Ψ ⟨w,allActs pres ts ev⟩
    let k := bare P g Q w v pres ts ev
    k * E (z - drop y n Q) ≤ tilted P g y Ψ Q w v pres ts ev ∧
    tilted P g y Ψ Q w v pres ts ev ≤ k * E (z + drop y n Q) := by
  intro z k
  let curr := ∑ i, y.vec i * current P Q ev (occupation Q w (allActs pres ts ev)) i
  have h : |curr| ≤ y.nm * (2*n + 8*Q.vol) := RiskT.current_err hν y Q ev w (allActs pres ts ev)
  rw [tilted,RiskT.weight_fact]
  exact tilt_alg curr z y.nm n Q.vol k (FHG.skewF y ⟨n,ts,ev⟩) h
    (mul_nonneg (RiskT.field_nn y) (by positivity))
    (RiskT.skew_lower hy ⟨n,ts,ev⟩) (RiskT.skew_upper y ⟨n,ts,ev⟩)
#print axioms tilt
end FH.Gc7
