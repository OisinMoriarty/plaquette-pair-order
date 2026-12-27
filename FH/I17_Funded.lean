/- Produce the law for the actual lifted rank once the short-clock count has been paid. -/
import FH.I17_Funds
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
open FH.T
variable {Y : Fixd} {β γ L α Df0 CA q R₀ θ Z : ℝ} {W : Wit}
    {md : Mode} {ℓ : ℝ≥0∞} {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}
open FH.QG.SH.Gauge
variable {r u C L₁ L₂ : ℝ}
open FH.QG.SH.MF.Tr
variable {p M : ℝ} {fl : FreeList} {t : Boxes ι} {μ : Mean}

theorem clock_large (hY : FixOk Y) (h : FH.U.Sq rk Y cs) :
    ∀ᶠ n in atTop, 256 ≤ Short17.N (cs n) := by
  have a := (tendsto_rpow_atTop hY.g11.1).comp h.top
  filter_upwards [a.eventually_ge_atTop 256] with n hn
  rw [Short17.N,(h.pri n).same.2.2.1]
  exact Nat.le_floor (by norm_num; exact hn)

theorem funded (h : Estimate rk (XF X Cs ps)) (he : F7.Charges rk (XF X Cs ps))
    (ht : Short17.Tight rk (XF X Cs ps)) (hm : FH.U.MeasOk rk)
    (hx : X.Ok) (hc : 0 < Cs) (hp : 0 < ps)
    (m : Moments rk X Cs ps) : FundedSeq rk (XF X Cs ps) := by
  obtain ⟨a,ha,B,hB,C,hC,g⟩ := m
  change Tested rk X Cs ps a B C at g
  obtain ⟨b,hb,T,hT,S,hS,t⟩ := h
  obtain ⟨K,hK,k⟩ := he
  obtain ⟨J,hJ,j⟩ := ht
  have p := zero_lt_one.trans_le (pinPrice_one ha hB)
  refine ⟨b,hb,T,hT,S,hS,2400*(K + pinPrice a B + J),by positivity,?_⟩
  intro Df0 Cw CA q ℓ md cs ws gg df hq hw
  have d : 256 ≤ Df0 := (le_max_left ..).trans df
  have hy := XF_ok hx hc hp
  filter_upwards [g.season hx hy hm ha hB hC d hq hw,clock_large hy hw.sq.old,
    k d hq hw,j d hq hw,t df hq hw] with n g₁ hi g₂ g₃ g₄
  exact ⟨g₁.sample,hi,g₁.gauge,hp,g₄,
    paid_possible g₁ hy hi (hw.ok n) (hw.sq.old.pri n) g₂ g₃ hK.le hJ.le,
    g₁.small.trans (by norm_num),hb,hT,hS,by positivity,g₁.large⟩

theorem funded_model [FHGR.U.Item3] {D : FH.HI.Local} {rk₀ : FH.B.RankRule} (hr : BR.RankLoc rk₀)
    (hm : FH.U.MeasOk (FH.W.rkF rk₀)) (hD : D.Good) (pref) (hf : FHGR.U.Adm3 X)
    (ht : X.X.P₀.τ = D.τ) (hc : 0 < Cs) (hp : 0 < ps)
    (st : FH.T.U.StdAt (FH.P.modelP D pref) Cs ps)
    (tight : Short17.Tight (FH.W.rkF rk₀) (XF X Cs ps)) :
    FundedSeq (FH.W.rkF rk₀) (XF X Cs ps) :=
  funded (estimate_model hr hm hD pref hf ht hc hp st) (F7.item hr hm hD pref hf ht hc hp st)
    tight hm hf.ok hc hp (moments hm hD pref hf ht hc st)

#print axioms funded_model
end FH.I17
