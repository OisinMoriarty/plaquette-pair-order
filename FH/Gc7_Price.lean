/-
FH.Gc7_Price. Exact two-sided comparison after the prescribed and free pin prices are separated.
-/
import FH.Gc7_Tilt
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
/-- The part of (G15) actually read by the integrals. -/
def Change (Q : Box) (w v : Word) (pres : List Timed) (Ψ Ξ : History → ℝ) (S C : ℝ) :=
  ∀ {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent),
  ts ∈ simplex Q n → (∀ i, ∀ a ∈ pres, ts i ≠ a.t) → (∀ i, (ev i).ok Q.sites) →
  (∃ v', run (allActs pres ts ev) w = some v' ∧ ∀ x ∈ Q.sites, v' x = v x) →
  let H : History := ⟨w,allActs pres ts ev⟩
  |Ψ H - Ξ H| ≤ pins ev + S + C

theorem prices (hν : |P.ν| ≤ 6) (hy : y.nm ≤ 1/16) (h : Change Q w v pres Ψ Ξ S C)
    (a : ts ∈ simplex Q n) (b : ∀ i, ∀ j ∈ pres, ts i ≠ j.t)
    (ev : Fin n → FreeEvent) (g : ℝ) :
    let k := weight P (g*Real.exp 1) 0 Ξ Q w v pres ts ev
    let p := tilted P g y Ψ Q w v pres ts ev
    p ≤ E (C + S + drop y n Q) * k ∧
    k ≤ E (C + S + drop y n Q + 2 * pins ev) * p := by
  dsimp only
  have d := tilt hν hy g Ψ Q w v pres ts ev
  rw [reference]
  by_cases z : bare P g Q w v pres ts ev = 0
  · have hl := d.2
    rw [z,zero_mul] at hl
    simp [z,nonpos_iff_eq_zero.mp hl]
  obtain ⟨hz,hq,_⟩ := Fin.weight_ne (P:=P) (g:=g) (b:=0) (Φ:=0) z
  have l := abs_le.mp (h ts ev a b hz hq)
  constructor
  · refine d.2.trans ?_
    rw [mul_left_comm (E _) (bare _ _ _ _ _ _ _ _),← BP.E_add]
    exact mul_le_mul_left' (E_le (by linarith only [l.2])) _
  · refine le_trans ?_ (mul_le_mul_left' d.1 _)
    rw [mul_left_comm (E _) (bare _ _ _ _ _ _ _ _),← BP.E_add]
    exact mul_le_mul_left' (E_le (by linarith only [l.1])) _
#print axioms prices
end FH.Gc7
