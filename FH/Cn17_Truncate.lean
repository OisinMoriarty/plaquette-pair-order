/-
FH.Cn17_Truncate. A probability estimate integrating any nonnegative cost over the actual witness law. Only the constant summand must be measurable.
-/
import FH.Cn17_Mixture
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E17
open FH FH.U FH.BP
open Classical
local notation "er" => ENNReal.ofReal

variable {c : Case} {w : Wit} {rk : RankRule} {fl : FreeList} {R : Box} {Cb : ℝ}
variable {A B C B₀ e : ℝ}

theorem truncate (hD : 1 < c.D) (hδ : 0 < c.P.δ) (rate : B9 c.P c.D c.H c.Hact)
    (hc : FM8.Controlled rk c w B₀)
    (hm : U.MeasOk rk) (hΦ : U.PotOkM c.P.ε₀ c.Φ) (hev : FM w.ev)
    (hA : 0 < A) (hC : 0 < C) (he : 0 < e)
    (pay : B ≤ e*C) (cost : FreeList → ℝ)
    (mean : w.E rk c (fun fl => er (cost fl)) ≤ er (B*A))
    (f : FreeList → ℝ≥0∞) (one : ∀ fl, f fl ≤ 1)
    (small : ∀ fl, Support c w fl → cost fl ≤ C*A → f fl ≤ er e) :
    w.E rk c f ≤ er (e+e) := by
  let z := er ((C*A)⁻¹)
  have p : 0 < C*A := by positivity
  have n : z ≠ ⊤ := ENNReal.ofReal_ne_top
  have bound : w.E rk c f ≤ w.E rk c (fun fl => er e + z*er (cost fl)) := by
    apply mono_support hD hδ rate
    intro fl h
    by_cases a : cost fl ≤ C*A
    · exact (small fl h a).trans le_self_add
    refine (one fl).trans (le_trans ?_ le_add_self)
    unfold z
    rw [← ENNReal.ofReal_mul (by positivity),inv_mul_eq_div]
    exact ENNReal.one_le_ofReal.mpr ((one_le_div p).mpr (not_le.mp a).le)
  have t : FM (fun _ => er e) := fun _ _ => measurable_const
  rw [U.E_add hm c w hΦ hev t,E_const c w hc.pos hc.fin ENNReal.ofReal_ne_top,
    FM8.factorE c w n (fun fl => er (cost fl))] at bound
  rw [ENNReal.ofReal_add he.le he.le]
  refine bound.trans (add_le_add le_rfl ((mul_le_mul_left' mean _).trans ?_))
  unfold z
  rw [← ENNReal.ofReal_mul (by positivity),inv_mul_eq_div]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ p).mpr (by rw [← mul_assoc];gcongr))

#print axioms truncate
end FH.E17
