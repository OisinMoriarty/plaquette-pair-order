/-
FH.BP_Kernel. Kernel form of the exponential estimate. Exceptional coincidences of free times with a finite list are discarded before the comparison.
-/
import FH.BP_Fees
import FH.HX_WS
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

open FH.HX.Sh
variable {P : Params} {Q : Box} {b : Fin 3 → ℝ} {l q g M C : ℝ} {L : List ℝ}
    {Ψ : History → ℝ} {w v : Word} {pres : List Timed} {f : FreeList → ℝ≥0∞}

def Dominated (P : Params) (Q : Box) (g : ℝ) (b : Fin 3 → ℝ) (Ψ : History → ℝ)
    (w v : Word) (pres : List Timed) (f : FreeList → ℝ≥0∞) (q C : ℝ) (L : List ℝ) : Prop :=
  ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent), ts ∈ simplex Q n → (∀ i, ts i ∉ L) →
    weight P g b Ψ Q w v pres ts ev ≠ 0 → f ⟨n,ts,ev⟩ ≤ E (C + bill q Q.t0 L ts)

theorem kernel_le (hw : Window M P) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hb : n3 b ≤ 1)
    (hp : ∀ h, |Ψ h| ≤ P.ε₀ * (3 * Q.vol))
    (hq : 0 < q) (hl : 0 < l) (small : (2 + 4*L.length)*q*l ≤ 1)
    (large : 16 * B.totRate P b Q ≤ l) (hf : Dominated P Q g b Ψ w v pres f q C L) :
    kernelF P g b Ψ Q w v pres f ≤ E (massC P.τ M * Q.vol + C + (l*Q.len+1)) := by
  classical
  rw [E_add]
  refine le_trans ?_ (mul_le_mul_left' (unmarked hq hl small large) _)
  unfold kernelF
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_const_mul' _ _ (E_ne _)]
  have ct : {y | y ∈ L}.Countable := (show {y | y ∈ L}.Finite from
    L.finite_toSet).countable
  refine lintegral_mono_ae ((ae_restrict_iff' (DR.simplex_meas Q n)).2
    ((ne_ae' ct).mono fun ts hts h => ?_))
  by_cases hz : weight P g b Ψ Q w v pres ts ev = 0
  · simp only [hz,zero_mul];exact zero_le _
  refine (mul_le_mul' (major_bound hw hg hg1 hb hp w v pres ts ev) (hf n ts ev h hts hz)).trans ?_
  unfold major rates
  rw [E_add,E_add]
  exact le_of_eq (by ring)

#print axioms kernel_le
end FH.BP
