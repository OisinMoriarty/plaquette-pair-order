/-
FH.Sc7_Path. Raise the Poisson rates in a pathwise majorant to cover the skew term on every legal path.
-/
import FH.Sc7_Cap
import FH.Tm7_Reverse
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g l q C A Λ r₀ ε : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {L : List ℝ} {f : FreeList → ℝ≥0∞} {Φ : MPot} {X : Fixd}
  {ext : ExtM} {rk : RankRule} {G : Graph} {H : ℝ≥0∞} {Fl : List Flag}
open FH.Tm7 (boosted boost c_boost)
theorem priced_path (p : |P.μ| ≤ 2) (d : |P.ν| ≤ 6)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hy : y.nm ≤ 1/4)
    (hh : ∀ x, |Ψ x| ≤ 3*Q.vol)
    (hz : weight P g y.vec Ψ Q w v pres ts ev ≠ 0) :
    weight P g y.vec Ψ Q w v pres ts ev * FHG.skewF y ⟨n,ts,ev⟩ ≤
    E (massC (boosted P).τ 49 * Q.vol) * rates (boosted P) y.vec Q ev := by
  let P' := { P with ε₀ := 1 }
  have ok : Window 49 P' := by
    have a : |P.ν-1| ≤ 7 := by rw [abs_le] at *;constructor <;> linarith
    exact ⟨zero_le_one,le_rfl,by dsimp [P'];linarith,
      by dsimp [P'];nlinarith [abs_nonneg (P.ν-1)]⟩
  have hΦ : ∀ x, |Ψ x| ≤ P'.ε₀ * (3 * Q.vol) := by simpa [P'] using hh
  obtain ⟨hb,hs⟩ := Tm7.fields hy
  have u : weight P g y.vec Ψ Q w v pres ts ev ≤
      E (massC P.τ 49 * Q.vol) * rates P y.vec Q ev :=
    major_bound ok hg hg1 hb hΦ w v pres ts ev
  rw [boost]
  refine (mul_le_mul' (u.trans (mul_le_mul_right' (E_le (c_boost P Q)) _))
    (cap hs (Fin.weight_ne hz).1 ts)).trans_eq ?_
  ring

#print axioms priced_path
end FH.Sc7
