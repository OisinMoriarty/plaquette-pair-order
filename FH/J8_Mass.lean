/- The pressure cost of integrating a finite, distinct family of records
   is at most the boundary fee in addition to the unrestricted supremum. -/
import FH.J8_Count
import FH.J8_Holder
import FH.KQ_R13
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J8
open FH FH.DR
local notation "er" => ENNReal.ofReal
variable {Q : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
variable {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}

structure Family (Q : Box) (F : Finset ℕ) (dat : ℕ → CoreDatum)
    (G : ∀ i, Set (Fin (dat i).n → ℝ)) : Prop where
  inj : ∀ i ∈ F, ∀ j ∈ F, dat i = dat j → i = j
  ok : ∀ i ∈ F, (dat i).Ok Q
  times : ∀ i ∈ F, ∀ ts ∈ G i, StrictMono ts
  wf : ∀ i ∈ F, ∀ ts ∈ G i, WellFormed Q ((dat i).rcd ts)
  meas : ∀ i ∈ F, MeasurableSet (G i)

lemma one_record {b : V3_D} {U : ℝ}
    (h : openSup S 16 Q b ≤ (U : EReal)) (ok : d.Ok Q)
    {T : Set (Fin d.n → ℝ)} (ms : MeasurableSet T)
    (ht : ∀ ts ∈ T, StrictMono ts) (hw : ∀ ts ∈ T, WellFormed Q (d.rcd ts)) :
    (∫⁻ ts in T, er ((S.P.τ/2)^d.n) * Zfree S b .open_ Q (d.rcd ts)) ≤
    raw S.P Q d.n * er (Real.exp U) := by
  have hsub : T ⊆ simplex Q d.n := fun ts hts => core_times (hw ts hts) (ht ts hts)
  have hZ : ∀ ts ∈ T, Zfree S b .open_ Q (d.rcd ts) ≤ er (Real.exp U) :=
    fun ts hts => K.up_iff.1 (le_trans (le_iSup₂_of_le (d.rcd ts)
      (core_wall ok (hw ts hts) (by norm_num : (0:ℝ) ≤ 16)) le_rfl) h)
  calc _ ≤ ∫⁻ _ in T, er ((S.P.τ/2)^d.n) * er (Real.exp U) :=
        setLIntegral_mono' ms fun ts hts => mul_le_mul_left' (hZ ts hts) _
    _ ≤ _ := by
      rw [setLIntegral_const, mul_right_comm, raw]
      exact mul_le_mul_right' (mul_le_mul_left' (measure_mono hsub) _) _

lemma family_up {b : V3_D} {U : ℝ}
    (h : openSup S 16 Q b ≤ (U : EReal)) (fam : Family Q F dat G) :
    mass S b Q F dat G ≤ er (Real.exp (fee S.P Q + U)) := by
  unfold mass
  rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine le_trans ?_ (mul_le_mul_right' (finite_raw S.P fam.inj fam.ok) _)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => one_record h (fam.ok i hi) (fam.meas i hi)
    (fam.times i hi) (fam.wf i hi)

lemma fee_le {M : ℝ} (P : Params) (h1 : (Q.L1 : ℝ) ≤ M) (h2 : (Q.L2 : ℝ) ≤ M)
    (h3 : Q.len ≤ M) :
    fee P Q ≤ (16 + 1536 * P.τ) * M^2 := by
  have ht := P.hτ
  have hp := Q.hlen
  have hm := hp.trans_le h3
  have hs : (Q.sites.card : ℝ) = Q.L1 * Q.L2 := by simp [Box.sites]
  rw [fee, hs]
  calc _ ≤ 16 * (M*M) + 768 * (M + M) * P.τ * M := by gcongr
    _ = _ := by ring

end FH.J8
#print axioms FH.J8.family_up
