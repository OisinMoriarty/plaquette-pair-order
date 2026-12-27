/-
FH.Sv17_Reduce. F.17 reduced to test 6 on regular placements that have already passed tests 1 through 4 and test 7. All quantifiers of the original uniform assertion are retained.
-/
import FH.Sv17_Limit
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sv17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
open FH.K
variable {rk : RankRule}
theorem meas_seven (hr : RkM rk) (c : Case) : JM (fail rk c) := by
  intro Q lam G k ev ph x
  have y := cand_QM (κ:=Fin k → ℝ) ph x
  obtain ⟨L,h⟩ := cand_RM hr y (T:=fun z : (Fin k → ℝ) × ℝ × V3 => z.1) measurable_fst Q lam G ev
  have a := (test1_ms measurable_fst y h c.H).inter
    ((test2_ms measurable_fst y h c.P (tol₀ c.P)).inter (test3_ms measurable_fst y h c.P))
  exact Measurable.ite (a.inter (test7_ms measurable_fst y h c.P (tol₀ c.P) c.H).compl)
    measurable_const measurable_const

def last (rk : RankRule) (c : Case) (h : MHist) (R : Box) : ℝ≥0∞ :=
  if ¬ Excl R ∧ FirstThree rk c h R ∧ test4 c.P (tol₀ c.P) c.H R (candRec rk h R) ∧
    ¬ Screened c.P c.H R.s ∧ test7 c.P (tol₀ c.P) c.H R (candRec rk h R) ∧
    ¬ test6 c.P (tol₀ c.P) c.H R (candRec rk h R) then 1 else 0

theorem split_tests (rk : RankRule) (c : Case) (h : MHist) (R : Box) :
    Qt17.last rk c h R ≤ fail rk c h R + last rk c h R := by
  unfold Qt17.last
  split
  · rename_i p
    obtain ⟨v,s,t,a,n⟩ := p
    by_cases b : test7 c.P (tol₀ c.P) c.H R (candRec rk h R)
    · have g : last rk c h R = 1 := if_pos ⟨v,s,t,a,b,fun y => n ⟨y,b⟩⟩
      rw [g]
      exact le_add_self
    have g : fail rk c h R = 1 := if_pos ⟨s,b⟩
    rw [g]
    exact le_self_add
  exact zero_le _

def Remaining (rk : RankRule) (X : Fixd) : Prop :=
  ∀ (Cb CA c₀ κ₀ : ℝ), 0 < c₀ → 0 < κ₀ → ∃ Df0, ∀ q, 0 < q →
  ∀ ℓ md cs ws gg, U.WSqv rk X Df0 Cb CA q ℓ md cs ws gg → ∀ e > 0, ∀ᶠ n in atTop,
  ∀ r : Cnd, r.Ok (cs n).P (cs n).D c₀ κ₀ (ws n).Q →
    (ws n).EC rk (cs n) r (last rk (cs n)) ≤ er e

theorem reduce (hX : FixOk X) (hr : B.RankOk b₀ rk₀) (hm : K.RkM (W.rkF rk₀))
    (ha : GX8.Gaps (W.rkF rk₀) X)
    (sel : Ins.Selection (W.rkF rk₀) X) (ch : F7.Charges (W.rkF rk₀) X)
    (left : Remaining (W.rkF rk₀) X) : U.F_17av (W.rkF rk₀) X := by
  apply Qt17.reduce hX hr hm ha
  intro Cb CA c₀ κ₀ hc hk
  obtain ⟨t,y⟩ := left Cb CA c₀ κ₀ hc hk
  refine ⟨max 256 t,?_⟩
  intro q hq ℓ md cs ws gg hw e he
  have h := Qt17.descend (le_max_right 256 t) hw
  filter_upwards [seven hX (W.rankOk_of hr) (measOk_of hm)
    (crowd_of hX (measOk_of hm) sel) ch (le_max_left 256 t) hq hw hc hk (half_pos he),
    y q hq ℓ md cs ws gg h _ (half_pos he)] with n a b r p
  have m := K.measOk_of hm
  have hsum := U.EC_add (ψ:=last (W.rkF rk₀) (cs n)) m (cs n) (ws n)
    (hw.sq.old.pri n).c11 (hw.evm n) r (meas_seven hm (cs n))
  refine le_trans (EC_mono (ψ:=fun h R => fail (W.rkF rk₀) (cs n) h R + last (W.rkF rk₀) (cs n) h R)
      (cs n) (ws n) r (fun fl R => split_tests (W.rkF rk₀) (cs n) ((ws n).h fl) R)) ?_
  rw [hsum]
  exact (add_le_add (a r p) (b r p)).trans_eq
    (by rw [← ENNReal.ofReal_add (half_pos he).le (half_pos he).le,add_halves])

#print axioms reduce
end FH.Sv17
