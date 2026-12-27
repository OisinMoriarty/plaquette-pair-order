/-
FH.Qt17_Tests. The first four tests in F.17. It remains to bound precisely the two regular-side tests, 6 and 7, after the first four have passed.
-/
import FH.Qt17_Measurable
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

theorem first_bound (hX : FixOk X) (hr : B.RankOk b₀ rk₀) (hm : K.RkM (W.rkF rk₀))
    (ha : GX8.Gaps (W.rkF rk₀) X) (hd : 256 ≤ Df0) (hq : 0 < q)
    (hw : U.WSqv (W.rkF rk₀) X Df0 Cb CA q ℓ md cs ws gg)
    (hc : 0 < c₀) (hk : 0 < κ₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r : Cnd, r.Ok (cs n).P (cs n).D c₀ κ₀ (ws n).Q →
      (ws n).EC (W.rkF rk₀) (cs n) r (first (W.rkF rk₀) (cs n)) ≤ er ε := by
  have m := K.measOk_of hm
  have he := half_pos hε
  filter_upwards [E17.three hX hr m (by linarith) hq hw hc hk he,
    four hX (W.rankOk_of hr) m ha hd hq hw hc hk he] with n a b r t
  unfold first
  rw [U.EC_add m _ _ (hw.sq.old.pri n).c11 (hw.evm n) r (meas_three hm (cs n))]
  exact (add_le_add (a r t) (b r t)).trans_eq
    (by rw [← ENNReal.ofReal_add he.le he.le,add_halves])

def last (rk : RankRule) (c : Case) (h : MHist) (R : Box) : ℝ≥0∞ :=
  if ¬ Excl R ∧ FirstThree rk c h R ∧ test4 c.P (tol₀ c.P) c.H R (candRec rk h R) ∧
    ¬ Screened c.P c.H R.s ∧
    ¬ (test6 c.P (tol₀ c.P) c.H R (candRec rk h R) ∧ test7 c.P (tol₀ c.P) c.H R (candRec rk h R))
  then 1 else 0

theorem split_tests (rk : RankRule) (c : Case) (h : MHist) (R : Box) :
    (if ¬ Excl R ∧ ¬ PassNo5 c.P c.H R (candRec rk h R) then 1 else 0 : ℝ≥0∞) ≤
      first rk c h R + last rk c h R := by
  split
  · rename_i f
    rcases f with ⟨ex,no⟩
    by_cases a : FirstThree rk c h R
    · by_cases b : test4 c.P (tol₀ c.P) c.H R (candRec rk h R)
      · have d : ¬ Screened c.P c.H R.s :=
          fun v => no ⟨a.1,a.2.1,a.2.2,b,fun w => (w v).elim⟩
        have t := fun v => no ⟨a.1,a.2.1,a.2.2,b,fun _ => v⟩
        exact le_trans (le_of_eq (show last rk c h R = 1 from if_pos ⟨ex,a,b,d,t⟩).symm) le_add_self
      have u : fail rk c h R = 1 := if_pos ⟨a,b⟩
      exact (le_of_eq u.symm).trans (le_add_self.trans le_self_add)
    have v : E17.fails rk c h R = 1 := if_pos ⟨ex,a⟩
    exact (le_of_eq v.symm).trans (le_self_add.trans le_self_add)
  exact zero_le _

#print axioms first_bound
#print axioms split_tests
end FH.Qt17
