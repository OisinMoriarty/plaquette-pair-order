/-
FH.Gc7_Selected. Control the reference pin tail using the higher admissible rate, separately for each list.
-/
import FH.Gc7_Dom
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
theorem drop_le (hy : y.nm * (10*R+8*Q.vol) ≤ 1) (hn : (n:ℝ) ≤ R) :
    drop y n Q ≤ 1 := by
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith : 10*(n:ℝ)+8*Q.vol ≤ 10*R+8*Q.vol)
    (RiskT.field_nn y)) hy

theorem pin_tail (hr : 0 ≤ r) (hp : A/64 < pins ev) (g : ℝ)
    (P : Params) (Ξ : History → ℝ) (Q : Box) (lam : Record) (ts : Fin n → ℝ) :
    fixed P g Ξ Q lam n ev ts ≤
    E (-(r * (A/64))) * fixed P (g*Real.exp r) Ξ Q lam n ev ts := by
  simp only [fixed,rate]
  rw [mul_left_comm,← BP.E_add]
  have j := E_le (show 0 ≤ -(r*(A/64))+r*pins ev by linarith [mul_le_mul_of_nonneg_left hp.le hr])
  rw [BP.E_zero] at j
  exact le_mul_of_one_le_right (zero_le _) j

theorem selected (hν : |P.ν| ≤ 6) (hy : y.nm ≤ 1/16)
    (h : Change Q lam.wlo lam.whi lam.timed Ψ Ξ 0 C) (hr : 0 ≤ r)
    (a : C + 1 ≤ A/32) (v : y.nm * (10*R + 8*Q.vol) ≤ 1) (g : ℝ) :
    mass Q (small R (fixed P (g*Real.exp 1) Ξ Q lam)) ≤
      E (A/16) * mass Q (unmarked P g y Ψ Q lam) + E (-(r*(A/64))) *
        mass Q (fixed P (g*Real.exp 1 * Real.exp r) Ξ Q lam) := by
  apply Gc7.split (pres := lam.timed)
  intro n ev
  by_cases hn : (n:ℝ) ≤ R
  swap
  · exact Or.inl fun ts _ _ => by simp [small,hn]
  by_cases hp : pins ev ≤ A/64
  · refine Or.inl fun ts hts hs => ?_
    rw [small,if_pos hn]
    exact (prices hν hy h hts hs ev g).2.trans
      (mul_le_mul_right' (E_le (by linarith only [a,hp,drop_le v hn])) _)
  · refine Or.inr fun ts _ _ => ?_
    rw [small,if_pos hn]
    exact pin_tail hr (lt_of_not_ge hp) _ _ _ _ _ _
#print axioms selected
end FH.Gc7
