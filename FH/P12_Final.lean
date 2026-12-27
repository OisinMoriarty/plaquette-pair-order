/- Lemma F.12v for the physical model with its lifted rank, preserving both allowances and all quantifiers. -/
import FH.P12_Joint
import FH.SH_YMoments
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr.R12
open FH FH.T FH.QG.SH.Gauge
variable {X : FHG.Fix3} {Cs ps : ℝ} {rk₀ : FH.B.RankRule} {n : ℕ}

theorem of_moments (hr : FH.B.RankOk n rk₀) (hm : FH.U.MeasOk (FH.W.rkF rk₀))
    (hx : X.Ok) (hy : FixOk (XF X Cs ps)) (ht : Moments (FH.W.rkF rk₀) X Cs ps) :
    FH.U.F_12v (FH.W.rkF rk₀) (XF X Cs ps) := by
  obtain ⟨α,ha,B,hb,C,hc,tests⟩ := ht
  change Tested (FH.W.rkF rk₀) X Cs ps α B C at tests
  obtain ⟨ε,he⟩ := strong ha.le
  intro Cb CA ξ κ₀ hi hk
  let Y := XF X Cs ps
  let M := countPrice Y CA
  have hp := countPrice_pos hy CA
  let Cf := stageFactor Y ξ κ₀ α B C M ε
  have hCf : 0 < Cf :=
    mul_pos (mul_pos (by norm_num) (spread_pos (ratioK_pos hy) hk)) (quote_pos hy ha hb hc hp he ξ)
  refine ⟨Cf,hCf,256,?_⟩
  intro q hq ℓ
  refine ⟨Cf,hCf,?_⟩
  intro md c w gg h
  filter_upwards [tests.season hx hy hm ha hb hc le_rfl hq h,
    h.sq.old.top.eventually_ge_atTop (ratioK Y * Y.P₀.B),
    h.sq.old.top.eventually_ge_atTop (64/ξ),
    h.sq.old.top.eventually (setup hy hc he.pos)] with k h₁ h₂ h₃ h₄
  have ok : Ready Y n rk₀ (c k) (w k) ξ κ₀ (eta (c k) md q) (gg k) α B C M ε :=
    ⟨hy,hr,(h.ok k).cube,h.capb k,hp,hi,hk,he,h₂,h₃,h₄,h₁⟩
  intro ρ j ho hj
  simp only [ite_self]
  exact ok.both ho hj

theorem f12 [FHGR.U.Item3] {D : FH.HI.Local}
    (hr : FH.B.RankOk n rk₀) (hm : FH.U.MeasOk (FH.W.rkF rk₀)) (hD : D.Good)
    (pref) (hf : FHGR.U.Adm3 X) (ht : X.X.P₀.τ = D.τ) (hc : 0 < Cs) (hp : 0 < ps)
    (st : FH.T.U.StdAt (FH.P.modelP D pref) Cs ps) :
    FH.U.F_12v (FH.W.rkF rk₀) (XF X Cs ps) :=
  of_moments hr hm hf.ok (XF_ok hf.ok hc hp) (moments hm hD pref hf ht hc st)

#print axioms of_moments
#print axioms f12
end FH.QG.SH.MF.Tr.R12
