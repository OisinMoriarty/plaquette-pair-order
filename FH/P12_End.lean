/- The displacement charge at a data-dependent depth is paid by the positive sum over every depth. -/
import FH.P12_Mismatch
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal
variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v : ℕ}
variable {f g e : Sheet} {S : Finset Pos}
variable {F : Field} {P : Sheet}
variable {H : Observer} {o : Fin 3} {Q : Box}
variable {p q : Pos} {fl : FreeList} {R : Patch} {τ₀ : ℝ} {hb : 0 < R.b}
variable {test : Test} {d : Depth} {x : Sheet}

namespace Thin

theorem stages_sigma (R : Patch) (hs : 0 < σ) :
    (R.stages.card:ℝ) ≤ seriesC σ * R.r^σ := by
  have h := Finset.sum_le_sum (s:=R.stages) (f:=fun _ => (1:ℝ))
    (g:=fun k => ((2:ℝ)^k)^σ) (fun _ _ => Real.one_le_rpow (one_le_pow₀ (by norm_num)) hs.le)
  simpa using h.trans (R.series hs)

theorem at_depth (h : Honest μ H) (hm : Paid μ (massBound H) M)
    (R : Patch) (o : Fin 3) (hs : 0 < σ)
    (hd : ∀ fl, μ.live fl → ∀ p ∈ S, d fl p ≤ R.m) :
    Paid μ (fun fl => ∑ p ∈ S, |mismatch R H o (d fl p) fl p|)
      (R.r^2 * ((2*seriesC σ*M)*R.r^(σ-1))) := by
  have hv := Paid.sum R.stages fun k _ => mismatch_mass h hm R o k S
  refine hv.mono ?_ ?_
  · intro fl hf
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p hp => Finset.single_le_sum (f:=fun k => |mismatch R H o k fl p|)
      (fun k _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hd _ hf p hp)))
  · have h₀ := hm.nn
    have hs₀ := zero_lt_one.trans_le (series_le hs)
    have hr := R.pos
    rw [Finset.sum_const,nsmul_eq_mul,Real.rpow_sub_one hr.ne']
    refine (mul_le_mul (stages_sigma R hs) (mul_le_mul_of_nonneg_right R.left
      (add_nonneg h₀ h₀)) (by positivity) (by positivity)).trans_eq ?_
    field_simp
    ring

theorem center_eq (R : Patch) (hb : 0 < R.b) (H : Observer) (o : Fin 3)
    (d : Depth) (fl : FreeList) (p : Pos) :
    R.center (field H o) d fl p =
      mismatch R H o (d fl p) fl p + vessel H R hb o fl p (d fl p) / 2^(d fl p) := by
  rw [Patch.center,Patch.raw,mismatch,vessel_eq]
  simp only [plate,map_sub,Pi.sub_apply,rigid,mix_eval,Pi.smul_apply,smul_eq_mul,
    div_eq_inv_mul,Nat.cast_pow,Nat.cast_ofNat,sub_add_cancel]

end Thin
#print axioms Thin.at_depth
#print axioms Thin.center_eq
end FH.QG.SH.MF.Tr
