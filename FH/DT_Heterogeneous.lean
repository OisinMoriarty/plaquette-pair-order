/-
The zero-field periodic upper bound from the individual open pressures on an arbitrary division. Every extra cost is proportional to the surface of the torus or the sum of piece surfaces.
-/
import FH.DT_PieceCost
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Partition
open Classical
open FH.BR
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k : ℕ} {Φ : FHG.MPot} {ε₀ : ℝ} {w : Word} {lam : Record}

open FH.HX.Cu.KQ
variable {str β : ℝ} {L ℓ : List Ev} {b : Fin 3 → ℝ} {bs : ι → Fin 3 → ℝ}

variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {X : THist → ℝ≥0∞}
variable {z : State} {Φp : State → ℕ → FHG.MPot}

variable {A : Finset FreeEvent}

variable {C cμ : ℝ} {Ψ : FHG.MPot}

theorem field_pressure (hd : b₀ ∣ m) (hm : 2 ≤ m) (h0 : 0 ≤ str)
    (D : Dv I B (FHG.tbox m m) S) (hu : FH.KQ.Sup z Ψ) (pf : PrefixOn z m (Φp z m) C)
    (he : z.P.ε₀ ≤ 1) (hl : ∀ i ∈ I, 1 ≤ (B i).len)
    (p : Priced z.P m S I B bs β X) (mx : HM X) {f : ι → ℝ}
    (h : ∀ i ∈ I, openSup z str (B i) (bs i) ≤ (f i : EReal)) :
    ZperF z.P (tor Φp z) m 0 X ≤
      er (Real.exp (104*(m:ℝ)^2 + tariff z.P.τ β C * (∑ i ∈ I, surface (B i)) + ∑ i ∈ I, f i)) := by
  have u := pressure_area hd hm h0 D pf.1 p mx
  have t : (4:ℝ≥0∞)^(m^2) ≤ er (Real.exp (4 * ((m^2:ℕ):ℝ))) :=
    (pow_le_pow_left₀ (zero_le _) (show (4:ℝ≥0∞) ≤ 16 by norm_num) _).trans (pow16 _)
  have a := cap_prod hm D hu pf h
  unfold areaCeiling at u
  refine u.trans ((mul_le_mul' t (mul_le_mul' (mul_le_mul' le_rfl a) le_rfl)).trans ?_)
  rw [er_exp,er_exp,er_exp,Nat.cast_pow]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have b : seamCost m z.P.ε₀ ≤ 100*(m:ℝ)^2 := Charge.bd_le (by omega) he
  linarith only [b,cost_sum z.P β C he hl]

theorem box_volume (hm : 2 ≤ m) : (FHG.tbox m m).vol = (m:ℝ)^3 := by
  unfold Box.vol
  simp only [FHG.tbox,if_pos (show 0 < m by omega)]
  ring

theorem pressure_total (hd : b₀ ∣ m) (hm : 2 ≤ m) (h0 : 0 ≤ str)
    (D : Dv I B (FHG.tbox m m) S) (hu : FH.KQ.Sup z Ψ) (pf : PrefixOn z m (Φp z m) C)
    (he : z.P.ε₀ ≤ 1) (hl : ∀ i ∈ I, 1 ≤ (B i).len)
    (p : Priced z.P m S I B bs β X) (mx : HM X) {f : ι → ℝ}
    (h : ∀ i ∈ I, openSup z str (B i) (bs i) ≤
      ((z.P.p * (B i).vol + f i : ℝ) : EReal)) :
    ZperF z.P (tor Φp z) m 0 X ≤
      er (Real.exp (z.P.p * (m:ℝ)^3 + 104*(m:ℝ)^2 +
        ∑ i ∈ I, (tariff z.P.τ β C * surface (B i) + f i))) := by
  refine (field_pressure hd hm h0 D hu pf he hl p mx (f:=fun i => z.P.p * (B i).vol + f i) h).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,D.vol,box_volume hm,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  congr 2
  ring

end Partition
end FH.DT
#print axioms FH.DT.Partition.pressure_total

