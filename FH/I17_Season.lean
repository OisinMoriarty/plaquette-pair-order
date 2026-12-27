/- All constants in the activity law precede the sequence and its gauge. -/
import FH.I17_Law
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

def Threshold (Y : Fixd) := start Y Y.Cst Y.pst

def Estimate (rk : RankRule) (Y : Fixd) : Prop :=
  ∃ α > 0, ∃ L > 0, ∃ C > 0, ∀ {Df0 Cb CA q : ℝ} {ℓ : ℝ≥0∞} {md : Mode}
    {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ},
    Threshold Y ≤ Df0 → 0 < q → FH.U.WSqv rk Y Df0 Cb CA q ℓ md cs ws gg →
    ∀ᶠ n in atTop, Law rk Y (cs n) (ws n) (gg n) α L C

theorem estimate (ch : F7.Charges rk (XF X Cs ps))
    (pr : Window rk X Cs ps Cb C₀ K) (hC : 0 < Cb) (h0 : 0 < C₀) (hk : 1 ≤ K)
    (hx : X.Ok) (hc : 0 < Cs) (hp : 0 < ps) : Estimate rk (XF X Cs ps) := by
  obtain ⟨R,hr,k⟩ := ch
  have h₁ := quad_pos hx hC h0 hk
  have h₂ := surfaceC_pos hx h0 hk
  have h₃ := chargesC_pos hx h0 hk hc.le ps (by positivity : 0 ≤ ps/4)
  have h₄ : 0 < collar X.σ := by
    have := zero_lt_one.trans_le (series_le (show 0 < X.σ from hx.x.g11.1))
    unfold collar
    positivity
  refine ⟨2*R+1+8*(2*FH.QG.SH.MF.quad X Cb C₀ K),by positivity,
    8*(2*surfaceC X C₀ K),by positivity,chargesC X Cs ps C₀ K (ps/4) * collar X.σ,by positivity,?_⟩
  intro Df0 Cw CA q ℓ md cs ws gg df hq hw
  have d : 256 ≤ Df0 := (le_max_left ..).trans df
  have e := ready (Cs:=Cs) (ps:=ps) hx d hq hw
  filter_upwards [e,field_eventual (XF_ok hx hc hp) hw (smallField_pos hc hp),
    hw.sq.old.top.eventually_ge_atTop 512,k d hq hw] with n o hb hd hu
  intro u hm hd' ι t hz ht
  have a := hw.sq.old.pri n
  have b := hw.ok n
  have hv := cube_vol b.cube.1 (by rw [b.cube.2];linarith)
  rw [b.cube.2] at hv
  have hdelta : 0 ≤ (cs n).P.δ := by rw [same_δ a.same];exact (del hx).le
  have hv' : (ws n).Q.vol ≤ 8*(cs n).D^3 :=
    hv.2.trans (by linarith [show 0 ≤ (cs n).D^3 by positivity])
  refine (witness pr hC hx hc.le hp a (df.trans (hw.sq.pri n).df) b hd o.some hb hm hd' t hz ht).trans ?_
  exact BP.E_le (cost_bound (mul_pos zero_lt_two h₁) (mul_pos zero_lt_two h₂)
    (by linarith) ((Nat.cast_nonneg _).trans hm) (by linarith) (FH.U.gg_nn hw hq (by linarith))
    hdelta hv' hu t hz ht)

theorem estimate_model [FHGR.U.Item3] {D : FH.HI.Local} {rk₀ : FH.B.RankRule} (hr : BR.RankLoc rk₀)
    (hm : FH.U.MeasOk (FH.W.rkF rk₀)) (hD : D.Good) (pref) (hf : FHGR.U.Adm3 X)
    (ht : X.X.P₀.τ = D.τ) (hc : 0 < Cs) (hp : 0 < ps)
    (st : FH.T.U.StdAt (FH.P.modelP D pref) Cs ps) :
    Estimate (FH.W.rkF rk₀) (XF X Cs ps) := by
  obtain ⟨C,a,B,d,K,k,h⟩ := window_model hm hD pref hf ht hc st
  exact estimate (F7.item hr hm hD pref hf ht hc hp st) h a d k hf.ok hc hp

#print axioms estimate_model
end FH.I17
