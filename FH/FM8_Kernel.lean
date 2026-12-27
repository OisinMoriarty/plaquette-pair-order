/-
FH.FM8_Kernel. Retain the activity factors of both free and prescribed pins in a joint exponential moment.
-/
import FH.FM8_Pins
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.FM8
open FH FH.U FH.BP
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {b : Fin 3 → ℝ} {l q g M C : ℝ} {L : List ℝ}
    {Ψ : History → ℝ} {w v : Word} {pres : List Timed} {f : FreeList → ℝ≥0∞}

def Budget (P : Params) (Q : Box) (g : ℝ) (b : Fin 3 → ℝ) (Ψ : History → ℝ)
    (w v : Word) (pres : List Timed) (f : FreeList → ℝ≥0∞) (d : ℕ) (q C : ℝ) (L : List ℝ) : Prop :=
  ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent), ts ∈ simplex Q n → (∀ i, ts i ∉ L) →
    weight P g b Ψ Q w v pres ts ev ≠ 0 → er (g ^ (B.nPin ev + d)) * f ⟨n,ts,ev⟩ ≤ E (C + bill q Q.t0 L ts)

theorem kernel_pin (hw : Window M P) (hg : 0 ≤ g) (hb : n3 b ≤ 1)
    (hp : ∀ h, |Ψ h| ≤ P.ε₀ * (3 * Q.vol))
    (hq : 0 < q) (hl : 0 < l) (small : (2 + 4*L.length)*q*l ≤ 1)
    (large : 16 * B.totRate P b Q ≤ l) {d : ℕ} (hf : Budget P Q g b Ψ w v pres f d q C L) :
    er (g^d) * kernelF P g b Ψ Q w v pres f ≤ E (massC P.τ M * Q.vol + C + (l*Q.len+1)) := by
  classical
  rw [BP.E_add]
  refine le_trans ?_ (mul_le_mul_left' (unmarked hq hl small large) _)
  unfold kernelF
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ (E_ne _)]
  have ct : {y | y ∈ L}.Countable := (show {y | y ∈ L}.Finite from
    L.finite_toSet).countable
  refine lintegral_mono_ae ((ae_restrict_iff' (DR.simplex_meas Q n)).2
    ((HX.Sh.ne_ae' ct).mono fun ts hts h => ?_))
  by_cases hz : weight P g b Ψ Q w v pres ts ev = 0
  · simp only [hz,zero_mul,mul_zero];exact zero_le _
  have a := hf n ts ev h hts hz
  rw [pow_add,ENNReal.ofReal_mul (by positivity)] at a
  have k := BP.weight_le hw hg hb hp w v pres ts ev
  refine (mul_le_mul_left' (mul_le_mul_right' k _) _).trans ?_
  unfold rates
  rw [BP.E_add]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_left' a
    (E (massC P.τ M * Q.vol) * er (∏ i, B.okRate P b Q (ev i)))).trans (le_of_eq ?_))
  · unfold E;ring
  rw [BP.E_add];ring
#print axioms kernel_pin
end FH.FM8
