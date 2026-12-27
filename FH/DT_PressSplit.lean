/-
Product of open-box suprema for torus probes with heterogeneous fields. One pays a boundary layer, a crossing alphabet and the number of endpoint words, all explicitly.
-/
import FH.DT_FieldSplit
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

def ceilingZ (P : Params) (Φ : FHG.MPot) (m : ℕ) (str ε₀ β : ℝ)
    (I : Finset ι) (B : ι → Box) (bs : ι → Fin 3 → ℝ) (A : Finset FreeEvent) : ℝ≥0∞ :=
  er (Real.exp (seamCost m ε₀ + pieceCost I B ε₀)) *
    (∏ i ∈ I, cap P Φ str B bs i) * er (Real.exp (rateA P β A * m))

theorem word_bound (hd : b₀ ∣ m) (hm : 2 ≤ m) (w : Word) (h0 : 0 ≤ str)
    (D : Dv I B (FHG.tbox m m) S) (a : Covered m S I B A)
    (hΦ : FHGR.U.PotOkM ε₀ (Φp z m)) (p : Priced P m S I B bs β X)
    (mx : HM X) :
    J 0 m (FH.HX.Sh.up (incoming P (tor Φp z) m X w)) ≤
    ceilingZ P (Φp z m) m str ε₀ β I B bs A := by
  have split := field_split hd hm w D a hΦ p
  have meas : ∀ n ev, Measurable fun ts => incoming P (tor Φp z) m X w n ts ev :=
    fun n ev => (wT_meas (tor_meas hΦ.toPotOkM) 0 w ev).mul (mx w n ev)
  have h := integrate D split meas (mm_loc hΦ) (local_cap D hΦ hm h0)
    (rateA_nn P β A) (toll_sum P β A).le
  rw [tlen hm,show (FHG.tbox m m).t0 = 0 by rfl,sub_zero] at h
  exact h

theorem pressure_split (hd : b₀ ∣ m) (hm : 2 ≤ m) (h0 : 0 ≤ str)
    (D : Dv I B (FHG.tbox m m) S) (a : Covered m S I B A)
    (hΦ : FHGR.U.PotOkM ε₀ (Φp z m)) (p : Priced P m S I B bs β X)
    (mx : HM X) :
    ZperF P (tor Φp z) m 0 X ≤
      4 ^ (m ^ 2) * ceilingZ P (Φp z m) m str ε₀ β I B bs A := by
  rw [zperF_eq]
  have ht : 0 < m := by omega
  have sx : ∀ n : ℕ, simplex (cubeBox (m / b₀)) n = Sx 0 (m : ℝ) n := by
    intro n
    unfold simplex Sx
    rw [(cube_len hd ht).1,(cube_len hd ht).2]
  simp only [sx]
  let U := ceilingZ P (Φp z m) m str ε₀ β I B bs A
  refine le_trans (b:=∑ _w : WW m, U) (Finset.sum_le_sum fun w _ => ?_) ?_
  · refine le_trans (le_of_eq (J_up (a:=0) (b:=m) (incoming P (tor Φp z) m X (FH.KQ.w0 m w))).symm) ?_
    exact word_bound hd hm _ h0 D a hΦ p mx
  · rw [Finset.sum_const,Finset.card_univ,cardWW hd ht,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

end Partition
end FH.DT
#print axioms FH.DT.Partition.pressure_split

