/-
FH.F7_Charges. F.7 for the physical model, for every witness meeting the repaired hypotheses.
-/
import FH.F7_Cost
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F7
open FH FH.U FH.BP FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal

variable {P : Params} {Q : Box} {G : Graph} {lam : Record} {Φ : MPot} {ext : ExtM}
    {rk : RankRule} {rk₀ : B.RankRule} {F : Flag} {Fl : List Flag}
    {b : Fin 3 → ℝ} {g s r₀ d : ℝ} {H : ℝ≥0∞}

open FH.T FH.F8
variable {X : FHG.Fix3} {Cs ps : ℝ} {c : Case} {w : Wit}
    {Cb B C β γ : ℝ}

/-- F.7 in the corrected witness model. The constant also precedes the choice of
witness bounds, gauge, limiting price and sequence. -/
def Charges (rk : RankRule) (X : Fixd) : Prop :=
  ∃ C > 0, ∀ {Df0 Cb CA q : ℝ} {ℓ : ℝ≥0∞} {md : Mode}
    {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}, 256 ≤ Df0 → 0 < q →
    U.WSqv rk X Df0 Cb CA q ℓ md cs ws gg →
    ∀ᶠ n in atTop, units (ws n).Q (ws n).G (ws n).Fl ≤
      C * (cs n).D ^ (cs n).P.δ * (ws n).A (cs n) (gg n)

theorem charge_one (a : Invariant rk) (pr : OnBoxes rk X Cs ps B C)
    (hx : FixOk (XF X Cs ps)) (x : Offer rk X c w β γ)
    (r : U.SPrior rk (XF X Cs ps) c) (df : 256 ≤ c.Df)
    (h : U.WitOk rk w c Cb) (d : 512 ≤ c.D) (hb : n3 w.b ≤ 1)
    (hB : 0 < B) (hC : 0 < C) (hg : 0 ≤ γ) :
    units w.Q w.G w.Fl ≤
      (boundC (XF X Cs ps).P₀ B C / bonus (XF X Cs ps).P₀) * c.D^c.P.δ * w.A c γ := by
  have k := (refund a pr hx x r df h d hb).trans
    (bound_refund hB hC hg h.cube.1 h.cube.2 d (by rw [r.same.2.2.1];exact hx.g11.1.le))
  have e : bonus c.P = bonus (XF X Cs ps).P₀ := by unfold bonus;rw [same_δ r.same]
  have p := bonus_pos (P:=(XF X Cs ps).P₀) (by unfold Params.δ;linarith [hx.g11.1])
  have y : 0 < c.D := by linarith
  rw [diff,e,boundC_same r.same,Real.rpow_neg y.le] at k
  have f := mul_le_mul_of_nonneg_left k (show 0 ≤ c.D^c.P.δ / bonus (XF X Cs ps).P₀ by positivity)
  exact le_trans (le_of_eq (by field_simp)) (f.trans_eq (by ring))

theorem charges (a : Invariant rk) (pr : QG.SH.MF.ConstantPressure rk X Cs ps)
    (hx : X.Ok) (hc : 0 < Cs) (hp : 0 < ps) : Charges rk (XF X Cs ps) := by
  have H := XF_ok hx hc hp
  have p := bonus_pos (P:=(XF X Cs ps).P₀) (by unfold Params.δ;linarith [H.g11.1])
  obtain ⟨B,b,C,t,m⟩ := pr
  refine ⟨_,div_pos (boundC_pos (XF X Cs ps).P₀ b t) p,?_⟩
  intro Df0 Cb CA q ℓ md cs ws gg hd hq hw
  have e := QG.SH.Gauge.ready (Cs:=Cs) (ps:=ps) hx hd hq hw
  filter_upwards [e,FM8.field_small H hw,hw.sq.old.top.eventually_ge_atTop 512] with n z hb d
  exact charge_one a m H z.some (hw.sq.old.pri n) (hd.trans (hw.sq.pri n).df)
    (hw.ok n) d hb b t (U.gg_nn hw hq (by linarith))

theorem item [FHGR.U.Item3] {D : FH.HI.Local} (hr : BR.RankLoc rk₀)
    (hm : U.MeasOk (W.rkF rk₀)) (hD : D.Good) (pref) (hf : FHGR.U.Adm3 X)
    (ht : X.X.P₀.τ = D.τ) (hc : 0 < Cs) (hp : 0 < ps)
    (st : FH.T.U.StdAt (FH.P.modelP D pref) Cs ps) : Charges (W.rkF rk₀) (XF X Cs ps) :=
  charges (inv_of hr) (QG.SH.MF.pressure hm hD pref hf ht hc st) hf.ok hc hp
#print axioms charge_one
#print axioms item
end FH.F7
