/- If the averaged failure cost is at most one half, a draw with
   sufficiently large passing mass exists. -/
import FH.J12_Cost
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J12
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params}
  {lam : Record} {b z v : V3_D} {n k cp : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ : ℝ}

variable {ι : Type} [Fintype ι] {x y : ℝ≥0∞}
  {f g : ι → ℝ → List Ev → ℝ≥0∞}

open FH.HX.Sh (ind_t ind_f ind_meas)

def miss (P : Params) (a ω : ℝ) (v : V3_D) (V : Box) (k : ℕ) (hk : 5 ≤ k)
    (lam : Record) (ℓ : List Ev) := FH.HX.Sh.ind (¬ Pass P a ω v V k hk lam ℓ)

lemma account {m : ℝ≥0∞} (hs : FH.KQ.Sup S Φ)
    (hz : Zfree S (a • z) .open_ Q lam ≠ 0)
    (ht : Zfree S (a • z) .open_ Q lam ≠ ⊤)
    (bd : hist S (a • z) Q lam (miss S.P a ω v V k hk lam) ≤ m * Zfree S (a • z) .open_ Q lam) :
    1 ≤ m + prob S Q lam a ω z v V k hk := by
  have meas : Meas (value S.P a ω v V k hk lam) :=
    fun _ e => ind_meas (pass_meas _ _ _ _ _ _ _ _ e)
  have h : Zfree S (a • z) .open_ Q lam =
      hist S (a • z) Q lam (value S.P a ω v V k hk lam) +
      hist S (a • z) Q lam (miss S.P a ω v V k hk lam) := by
    rw [← J11.hist_add hs meas,← hist_one]
    congr 1
    funext ℓ
    unfold value miss
    by_cases hp : Pass S.P a ω v V k hk lam ℓ
    · rw [ind_t hp,ind_f (not_not.2 hp),add_zero]
    · rw [ind_f hp,ind_t hp,zero_add]
  rw [← ENNReal.div_self hz ht,ENNReal.div_le_iff hz ht]
  unfold prob
  rw [add_mul,ENNReal.div_mul_cancel hz ht,add_comm]
  exact h.le.trans (add_le_add le_rfl bd)

lemma premium {p q : ℝ → ℝ≥0∞} (m : Measurable p)
    (h : ∀ t ∈ phases, 1 ≤ p t + q t) (pay : (∫⁻ t in phases, p t) ≤ er (1/2)) :
    er (1/2) ≤ ∫⁻ t in phases, q t := by
  have a := setLIntegral_mono' (μ:=volume) mp h
  rw [lintegral_add_left m,setLIntegral_const,v1,mul_one] at a
  refine ENNReal.le_of_add_le_add_left (ENNReal.ofReal_ne_top (r := 1/2)) ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (1:ℝ)/2+1/2 = 1 by norm_num,ENNReal.ofReal_one]
  exact a.trans (add_le_add pay le_rfl)

end FH.J12
#print axioms FH.J12.account
