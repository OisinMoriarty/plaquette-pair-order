/-
CutStep for the actual prefix, and the field rules with LocalStep as the only
open input besides the inputs of the induction.
-/
import FH.P84R_CutClose
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FHG (Fix3 Par Thr Model prm Pref InI Sub)
open FHGR.U FHGR.U.W
open FH.T (pull)

section Actual
variable [Item3] {D : HI.Local} {base : PA.SBas D} {cst : PA.CstF}
local notation "M₀" => FH.P.modelP D (FH.R6.prefB D base cst)

/-- the cut statement for the actual prefix, from the inputs of the induction -/
theorem cut_step (hD : D.Good) (hp : FHGR.Pbd M₀) (hc : C10T (pull rank) M₀) (hs : PrefS M₀) :
    CutStep M₀ := by
  obtain ⟨Cp,_,prep⟩ := prepare_model hD hp hc hs
  intro F hF hτ s₀
  obtain ⟨t,h⟩ := prep F hF hτ s₀
  let t' : Thr := ⟨1024*F.X.P₀.K,fun _ _ _ _ => 1,1,one_pos⟩
  refine ⟨t.sup t',fun b hb bp q c c0 => ?_⟩
  obtain ⟨L0,h⟩ := h b bp q
  refine ⟨L0,fun ε hε μ m L J hL hA => ?_⟩
  have pr := h ε hε.left μ m c L J hL hA.pos hA.inI hA.sub hA.inp hA.f19 hA.pot
  have big : 1024*(F.X.P₀.K:ℝ) ≤ q.Df := hε.right.Df.1
  have k : 256 ≤ (F.X.P₀.K:ℝ) := by exact_mod_cast hF.ok.x.kk.2.1
  refine CutData.cuts (Cs:=2*(M₀).cμ) ⟨hF.ok,hA.even,?_,hA.pot,pref_loose F _ μ L,pr.localF,
    pr.scales _,?_,?_⟩
  · exact Nat.le_of_dvd hA.pos (dvd_trans (dvd_mul_left L 2) hA.per)
  · have hh := pr.room.high
    have ls : 0 ≤ (L:ℝ) := Nat.cast_nonneg _
    change 8*(side b L/(2*(F.X.P₀.K:ℝ))) ≤ (L:ℝ)
    rw [mul_div_assoc',div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left k ls]
  · change 1024*(F.X.P₀.K:ℝ) ≤ 3/2*q.Df
    linarith

/-- the field, with the single-slab statement as only open input -/
theorem rules_of_slabs (hD : D.Good) (hp : FHGR.Pbd M₀) (hc : C10T (pull rank) M₀)
    (hs : PrefS M₀) (loc : LocalStep M₀) :
    FH.O87.StateRules (pull (FH.W.rkF (K.rkK b₀))) M₀ :=
  rules_of_local hD hp hc hs (cut_step hD hp hc hs) loc

#print axioms cut_step
#print axioms rules_of_slabs
end Actual
end FH.P84R
