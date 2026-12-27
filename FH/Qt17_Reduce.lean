/-
FH.Qt17_Reduce. Reduce the exact first claim of F.17 to the failure of tests 6 or 7 on regular sides. The remaining inequality has the same sequence of parameter choices.
-/
import FH.Qt17_Tests
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Qt17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal

variable {rk : RankRule} {X : Fixd} {Df0 Cb CA q c₀ κ₀ : ℝ}
    {ℓ : ℝ≥0∞} {md : Mode} {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}
variable {rk₀ : B.RankRule}

def Remaining (rk : RankRule) (X : Fixd) : Prop :=
  ∀ (Cb CA c₀ κ₀ : ℝ), 0 < c₀ → 0 < κ₀ → ∃ Df0, ∀ q, 0 < q →
  ∀ ℓ md cs ws gg, U.WSqv rk X Df0 Cb CA q ℓ md cs ws gg → ∀ e > 0, ∀ᶠ n in atTop,
  ∀ r : Cnd, r.Ok (cs n).P (cs n).D c₀ κ₀ (ws n).Q →
    (ws n).EC rk (cs n) r (last rk (cs n)) ≤ er e

theorem descend {d : ℝ} (a : d ≤ Df0) (h : U.WSqv rk X Df0 Cb CA q ℓ md cs ws gg) :
    U.WSqv rk X d Cb CA q ℓ md cs ws gg :=
  ⟨⟨h.sq.old,fun n => ⟨(h.sq.pri n).old,(h.sq.pri n).F,a.trans (h.sq.pri n).df⟩⟩,
    h.rng,h.ok,h.capb,h.evm,h.lim,h.gauge,h.small⟩

theorem reduce (hX : FixOk X) (hr : B.RankOk b₀ rk₀) (hm : K.RkM (W.rkF rk₀))
    (ha : GX8.Gaps (W.rkF rk₀) X)
    (left : Remaining (W.rkF rk₀) X) : U.F_17av (W.rkF rk₀) X := by
  apply E17.of_failures hX
  intro Cb CA c₀ κ₀ hc hk
  obtain ⟨t,y⟩ := left Cb CA c₀ κ₀ hc hk
  refine ⟨max 256 t,?_⟩
  intro q hq ℓ md cs ws gg hw e he
  have h := descend (le_max_right 256 t) hw
  filter_upwards [first_bound hX hr hm ha (le_max_left 256 t) hq hw hc hk (half_pos he),
    y q hq ℓ md cs ws gg h _ (half_pos he)] with n a b r p
  have m := K.measOk_of hm
  have hsum := U.EC_add (ψ:=last (W.rkF rk₀) (cs n)) m (cs n) (ws n)
    (hw.sq.old.pri n).c11 (hw.evm n) r (meas_first hm (cs n))
  refine le_trans (EC_mono (ψ:=fun h R => first (W.rkF rk₀) (cs n) h R + last (W.rkF rk₀) (cs n) h R)
      (cs n) (ws n) r (fun fl R => split_tests (W.rkF rk₀) (cs n) ((ws n).h fl) R)) ?_
  rw [hsum]
  exact (add_le_add (a r p) (b r p)).trans_eq
    (by rw [← ENNReal.ofReal_add (half_pos he).le (half_pos he).le,add_halves])

#print axioms reduce
end FH.Qt17
