/-
FH.FM8_Mean. A first moment bound from the normalized exponential estimate using a tangent inequality.
-/
import FH.FM8_Eventual
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.FM8
open FH FH.U FH.BP
local notation "er" => ENNReal.ofReal

variable {P : Params} {Q : Box} {G : Graph} {lam : Record} {Φ : MPot} {ext : ExtM}
    {rk : RankRule} {X : Fixd} {w : Wit} {c : Case} {Cb M C : ℝ}

theorem factorE (c : Case) (w : Wit) {a : ℝ≥0∞} (ha : a ≠ ⊤) (f : FreeList → ℝ≥0∞) :
    w.E rk c (fun fl => a*f fl) = a*w.E rk c f := by
  unfold Wit.E
  rw [← mul_div_assoc]
  congr 1
  unfold Wit.mass Zw ZG
  rw [mul_left_comm a,mul_left_comm a];congr 2
  unfold kernelF
  rw [← ENNReal.tsum_mul_left];refine tsum_congr fun k => ?_
  rw [← ENNReal.tsum_mul_left];refine tsum_congr fun ev => ?_
  rw [← lintegral_const_mul' _ _ ha]
  exact lintegral_congr fun ts => by ring

theorem tangency (x y : ℝ) :
    er x ≤ er y + E (-y)*E x := by
  rw [← BP.E_add]
  exact (ENNReal.ofReal_le_ofReal
    (show x ≤ y + Real.exp (-y+x) by linarith [Real.add_one_le_exp (-y+x)])).trans
      ENNReal.ofReal_add_le

theorem Controlled.mean (a : Controlled rk c w C) (hm : U.MeasOk rk)
    (hp : U.PotOkM c.P.ε₀ c.Φ) (he : FM w.ev) (h : 0 ≤ C) (hd : 1 ≤ c.D) :
    w.E rk c (fun fl => er (score w fl)) ≤ er ((C+1)*c.D^3) := by
  let t := C*c.D^3
  have k := E_mono (rk:=rk) c w fun fl => tangency (score w fl) t
  rw [U.E_add hm c w hp he (f:=fun _ => er t) (fun _ _ => measurable_const),
    E_const c w a.pos a.fin ENNReal.ofReal_ne_top,factorE c w (E_ne _)] at k
  refine (k.trans (add_le_add le_rfl (mul_le_mul_left' a.exp _))).trans ?_
  change er t + E (-t)*E t ≤ _
  rw [← BP.E_add,neg_add_cancel,E_zero,← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by dsimp only [t];positivity) zero_le_one]
  apply ENNReal.ofReal_le_ofReal
  unfold t
  linarith only [one_le_pow₀ hd (n:=3)]
#print axioms Controlled.mean
end FH.FM8
