/- D.17' concentration paragraph for rectangular volume currents.
   Uniform in the placement, with the order of limits j and then n. -/
import FH.J11_Positive
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J11
open FH FH.HX.Cu FH.HX.Cu.J9 FH.BR FH.QG.SH.MF Classical
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params}
  {lam : Record} {b h : V3_D} {n : ℕ}
  {ℓ L : List Ev} {u w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
open FH.DR FH.J9 FH.J8 FH.R8.Q
variable {P₀ : Params} {c : DConst} {A : PriorPreds}
    {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ} {R : Run A P₀ c}
    {z v x : V3_D} {t δ ε : ℝ}


def err (P : Params) (B : Box) (lam : Record) (a : ℝ) (v x : V3_D) (ℓ : List Ev) :=
  er |score P B lam x ℓ - a*B.vol*dot3_D x v|

lemma err_eq (P : Params) (B : Box) (lam : Record) (a : ℝ) (v x : V3_D) (ℓ : List Ev) :
    err P B lam a v x ℓ =
      one P B lam x (a*B.vol*dot3_D x v) ℓ + one P B lam (-x) (a*B.vol*dot3_D (-x) v) ℓ := by
  have h1 : score P B lam (-x) ℓ = -score P B lam x ℓ := by
    simpa using score_smul P B lam (-1) x ℓ
  have h2 : dot3_D (-x) v = -dot3_D x v := by
    simp [dot3_D,neg_mul,Finset.sum_neg_distrib]
  unfold err one
  rw [h1,h2,mul_neg]
  rcases le_total (score P B lam x ℓ) (a*B.vol*dot3_D x v) with le | le
  · rw [abs_of_nonpos (by linarith),ENNReal.ofReal_of_nonpos (sub_nonpos.mpr le),zero_add]
    congr 1; ring
  · rw [abs_of_nonneg (by linarith),ENNReal.ofReal_of_nonpos (show -score P B lam x ℓ -
      -(a*B.vol*dot3_D x v) ≤ 0 by linarith),add_zero]

def Concentration (R : Run A P₀ c) (z v : V3_D) : Prop :=
  ∀ x : V3_D, ∀ k : ℕ, ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    let S := R.S n; let D := R.D n; let Q := Qj D j; let a := aR S.P D
    ∀ lam, Best S c.str Q (a • z) lam → ∀ B : Box, FHGR.InB Q B (floorSize Q.s k) →
      hist S (a • z) Q lam (err S.P B lam a v x) ≤
      er (ε*a*Q.vol) * Zfree S (a • z) .open_ Q lam

theorem concentration (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16)
    (sup : ∀ᶠ n in atTop, ∃ Φ, FH.KQ.Sup (R.S n) Φ)
    (r : J8.Rect R q 16) (lim : Density R g q) (hg : HasGrad q z v) :
    Concentration R z v := by
  intro x k ε he
  have sm : 0 < ε/4 := by positivity
  filter_upwards [positive_moment h0 h16 sup r lim hg x k sm,
    positive_moment h0 h16 sup r lim hg (-x) k sm] with j p m
  filter_upwards [p,m,sup] with n hp hm hs
  intro S D Q a lam h B hB
  obtain ⟨Φ,hΦ⟩ := hs
  simp only [show err S.P B lam a v x = fun ℓ =>
      one S.P B lam x (a*B.vol*dot3_D x v) ℓ +
      one S.P B lam (-x) (a*B.vol*dot3_D (-x) v) ℓ
    from funext (err_eq _ _ _ _ _ _)]
  rw [hist_add hΦ (one_meas _ _ _ _ _)]
  refine (add_le_add (hp lam h B hB) (hm lam h B hB)).trans_eq ?_
  have vp : 0 < Q.vol := R8.cube_pos _
  have ap : 0 < a := a_pos (zero_lt_one.trans_le (R.one n)) _
  have e : 0 ≤ 2*(ε/4*a*Q.vol) := by positivity
  rw [← add_mul,← ENNReal.ofReal_add e e]
  exact congrArg (fun y => er y * Zfree S (a • z) .open_ Q lam)
    (show 2*(ε/4*a*Q.vol)+2*(ε/4*a*Q.vol) = ε*a*Q.vol by ring)

end FH.J11
#print axioms FH.J11.concentration
