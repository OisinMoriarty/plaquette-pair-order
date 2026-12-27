/-
A generating function estimate for the torus weight with the exact real crowding charge.
-/
import FH.DT_Hot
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

namespace Charge
open Classical
variable {n : ℕ} {Q : Box} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

variable {m : ℕ} {P₀ : Params} {c : DConst} {S : State} {Φ : MPot} {C Cp : ℝ}
  {rk : RankRule} {X : Fixd} {lam : Record}

variable {I : Finset (Site × ℕ)} {w : Word} {P : Params} {Φp : State → ℕ → MPot}

def gen (P : Params) (m : ℕ) : ℝ≥0∞ := ∏ z ∈ cells m, (oneCell P m (prize P m) z + 1)
def moment (P : Params) (m : ℕ) (a : ℝ) (h : THist) : ℝ≥0∞ := er (Real.exp (total P m h / a))

theorem gen_word {U : ℝ} (hd : b₀ ∣ m) (hm : 2 ≤ m)
    (pf : FHGR.U.PotOkM S.P.ε₀ (Φp S m)) (kb : KBound S.P m (Φp S m) U)
    (w : Word) :
    (∑' n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in Sx 0 m n,
      wT S.P (tor Φp S) m 0 w ev ts * moment S.P m 4 (tH w ts ev)) ≤
      er (Real.exp (base S.P m U)) * gen S.P m := by
  let G := fun (I : Finset CellT) (M : Multiset Ev) =>
    pack m I (prize S.P m) M * FH.HX.Sh.up (W Φp S m w) M
  refine le_trans (b := J 0 m fun M => ∑ I ∈ family m, G I M) ?_ ?_
  · refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev =>
      setLIntegral_mono' (Sx_meas _ _ n) fun ts hs => ?_
    dsimp only [G]
    rw [← Finset.sum_mul,up_eq _ _ hs.1]
    change W _ _ _ _ _ _ _ * _ ≤ _
    by_cases p : W Φp S m w n ts ev = 0
    · rw [p,zero_mul]; exact zero_le _
    have v := (W_good hd (by omega) hs p).1
    rw [mul_comm,moment,total_sum S.P hd (by omega) w v]
    exact mul_le_mul_of_nonneg_right (generating _ _ _) (zero_le _)
  · rw [J_sum (G := G) _ (fun I => select_mm pf w I _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (family_sum m (oneCell S.P m (prize S.P m))) (zero_le _))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun I hI => select_J hd hm pf kb w (Finset.mem_filter.1 hI).2 _

theorem gen_Z {U : ℝ} (hd : b₀ ∣ m) (hm : 2 ≤ m)
    (pf : FHGR.U.PotOkM S.P.ε₀ (Φp S m)) (kb : KBound S.P m (Φp S m) U) :
    ZperF S.P (tor Φp S) m 0 (moment S.P m 4) ≤
      (4 : ℝ≥0∞)^(m^2) * (er (Real.exp (base S.P m U)) * gen S.P m) := by
  have hm0 : 0 < m := by omega
  have sx (n) : simplex (cubeBox (m / b₀)) n = Sx 0 m n := by
    unfold simplex Sx; rw [(cube_len hd hm0).1,(cube_len hd hm0).2]
  have c : ∑ _w : WW m, (er (Real.exp (base S.P m U)) * gen S.P m) =
      (4 : ℝ≥0∞)^(m^2) * (er (Real.exp (base S.P m U)) * gen S.P m) := by
    rw [Finset.sum_const,Finset.card_univ,cardWW hd hm0,nsmul_eq_mul]
    push_cast
    rfl
  rw [zperF_eq,← c]
  simp only [sx]
  exact Finset.sum_le_sum fun w _ => gen_word hd hm pf kb (w0 m w)
end Charge
end FH.DT
#print axioms FH.DT.Charge.gen_Z
