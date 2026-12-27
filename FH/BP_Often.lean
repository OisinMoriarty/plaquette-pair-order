/-
FH.BP_Often. The deterministic admission estimate and the full B.13 bound for screened trials.
-/
import FH.BP_Uniform
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

variable {X : Fixd} {rk₀ : FH.B.RankRule}

theorem often (hX : FixOk X) (big : 8192 ≤ (X.P₀.B:ℝ))
    (hr : FH.B.RankOk b₀ rk₀) : Often (W.rkF rk₀) X := by
  intro C hC
  let k := ratio X.P₀
  have hk : 0 < k := ratio_pos hX
  have hs : 0 < X.P₀.σ := hX.g11.1
  have hm : X.P₀.σ ≤ 1 := by linarith [hX.g11.2.2.2.2.1,hX.g12.2.2,hX.g2]
  filter_upwards [price_eventually hk hs (8*24576*4*C*k^3),fine_eventually hk hs,
    eventually_ge_atTop (128*(C+300)),eventually_ge_atTop 2000,
    eventually_ge_atTop ((X.P₀.B:ℝ)*k)] with D fee fine d d0 d1
  intro P H Q G lam e fl p hc eq r sr wf nil g law deep ok cp
  subst D
  have hB : P.B = X.P₀.B := p.2.2.2.2.2.2.2.2.1
  have hσ : P.σ = X.P₀.σ := p.2.2.1
  have x : Q.s/k ≤ e.r := by rwa [ratio_same p] at r
  have br : (X.P₀.B:ℝ) ≤ e.r := ((le_div_iff₀ hk).mpr d1).trans x
  have le : 8192 ≤ e.r := big.trans br
  have rp : 0 < e.r := by linarith
  have b : b₀ ≤ P.B := by
    rw [hB,b₀]; exact_mod_cast (show (256:ℝ) ≤ X.P₀.B by linarith)
  have bp : 0 < P.B := lt_of_lt_of_le (show 0 < b₀ by decide) b
  unfold Flag.padm
  apply avg_lower rp law
  intro ph u hu
  have gr := le.trans hu.1
  have up : 0 < u := rp.trans_le hu.1
  have uma := hu.2.trans (side_le hc rp deep)
  have umin := x.trans hu.1
  have f : 8*24576*4*C*k^3 ≤ u^P.σ := by rw [hσ];exact fee u umin
  have q : qAp P u ≤ gap Q.s := by unfold qAp; rw [hσ];exact fine u umin
  have a := placed (P:=P) gr hC (by linarith : 2 ≤ Q.s) hk umin f ph e.x
    (fun _ hv => (trial_box ph le deep hu hv).2) g.toGraphOk cp bp
    (by rw [hB];exact br.trans hu.1) hc d
  refine a.success up le_rfl ?_
  intro v hv good
  obtain ⟨cube,room⟩ := trial_box ph le deep hu hv
  have size : 2 ≤ (cand ph e.x u v).s := show 2 ≤ u by linarith
  have adm := admitted_of g ok wf nil room cube size uma b hr
    (by rw [hσ];exact hs.le) (by rw [hσ];exact hm) (screen_up hX p rp hu.1 sr)
    q (sep_big d0 size uma) cp.1.1 cp.2.1 good
  rw [if_pos adm]

theorem b13 (hX : FixOk X) (big : 8192 ≤ (X.P₀.B:ℝ))
    (hr : FH.B.RankOk b₀ rk₀) (h12 : FH.U.X.Need_B_12 X) :
    FH.U.X.B13F (W.rkF rk₀) X :=
  b13_of hX (often hX big hr) (floor_of hX big (W.rankOk_of hr) h12)
#print axioms often
#print axioms b13
end FH.BP
