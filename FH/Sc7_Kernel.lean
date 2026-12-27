/-
FH.Sc7_Kernel. The joint gap moment absorbs the tilted marker-free events at the boosted rate. Fixed events stay in the prescribed list.
-/
import FH.Sc7_Path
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
open FH.HX.Sh
open FH.Tm7 (boosted)
theorem kernel (p : |P.μ| ≤ 2) (d : |P.ν| ≤ 6)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hy : y.nm ≤ 1/4)
    (hh : ∀ x, |Ψ x| ≤ 3*Q.vol)
    (hq : 0 < q) (hl : 0 < l) (small : (2 + 4*L.length)*q*l ≤ 1)
    (large : 16 * B.totRate (boosted P) y.vec Q ≤ l)
    (hf : Dominated P Q g y.vec Ψ w v pres f q C L) :
    kernelF P g y.vec Ψ Q w v pres (fun fl => FHG.skewF y fl * f fl) ≤
    E (massC (boosted P).τ 49 * Q.vol + C + (l*Q.len+1)) := by
  rw [BP.E_add]
  refine le_trans ?_ (mul_le_mul_left' (unmarked hq hl small large) _)
  unfold kernelF
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_const_mul' _ _ (E_ne _)]
  have ct : {y | y ∈ L}.Countable := (show {y | y ∈ L}.Finite from
    L.finite_toSet).countable
  refine lintegral_mono_ae ((ae_restrict_iff' (DR.simplex_meas Q n)).2
    ((ne_ae' ct).mono fun ts hts h => ?_))
  by_cases hz : weight P g y.vec Ψ Q w v pres ts ev = 0
  · simp only [hz,zero_mul];exact zero_le _
  rw [← mul_assoc]
  refine (mul_le_mul' (priced_path p d hg hg1 hy hh hz) (hf n ts ev h hts hz)).trans ?_
  rw [BP.E_add,BP.E_add]
  exact le_of_eq (by ring)

#print axioms kernel
end FH.Sc7
