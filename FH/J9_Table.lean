/- Sum over one prescribed crossing record and then the finite good
   family. Enlarging the time domain is harmless for an upper bound. -/
import FH.J9_Test
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J9
open FH FH.HX.Sh FH.HX.Cu FH.HX.Cu.J9 FH.J8
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}
  {lam : Record} {b : V3_D} {n : ℕ}


lemma integrate (Q B : Box) (S : State) (b : V3_D)
    {T : Set (Fin d.n → ℝ)} (hm : MeasurableSet T) :
    (∑' n : ℕ, ∑' e : Fin n → FreeEvent, ∫⁻ ts in Sx Q.t0 Q.t1 n,
      er ((S.P.τ/2)^n) * table S b B d T n e ts) ≤
    ∫⁻ t in T, er ((S.P.τ/2)^d.n) * Zfree S b .open_ B (d.rcd t) := by
  classical
  rw [tsum_eq_single d.n]
  swap
  · intro n hn
    simp [table,hn]
  rw [tsum_eq_single (events d)]
  swap
  · intro e he
    simp [table,he]
  refine le_trans (setLIntegral_le_lintegral _ _) ?_
  rw [← lintegral_indicator hm]
  exact lintegral_mono fun t => by
    by_cases ht : t ∈ T <;> simp [table,ht]

lemma all_integrals (h : FH.KQ.Sup S Φ) (fam : Family B F dat G) (Q : Box) (b : V3_D) :
    (∑' n : ℕ, ∑' e : Fin n → FreeEvent, ∫⁻ ts in Sx Q.t0 Q.t1 n,
      er ((S.P.τ/2)^n) * ∑ i ∈ F, table S b B (dat i) (G i) n e ts) ≤
    mass S b B F dat G := by
  unfold mass
  refine le_trans ?_ (Finset.sum_le_sum fun i hi => integrate Q B S b (fam.meas i hi))
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun e => ?_
  rw [← lintegral_finset_sum _ (fun i hi =>
    (table_meas h b B (fam.meas i hi) n e).const_mul _)]
  simp only [Finset.mul_sum,le_refl]

end FH.J9
#print axioms FH.J9.all_integrals
