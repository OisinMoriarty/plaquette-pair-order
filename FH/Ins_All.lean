/-
FH.Ins_All. The sublist bound for the actual rank rule on the repaired sequences. The constant precedes every witness parameter.
-/
import FH.Ins_Law
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ins
open FH FH.U FH.BP FH.DT.Charge
open Classical
local notation "er" => ENNReal.ofReal

variable {Q : Box} {G L : Graph} {P : Params} {rk : RankRule} {lam : Record}
  {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

open FH.T FH.F8 FH.QG.SH
variable {X : FHG.Fix3} {Cs ps B C Cb C₀ K β γ : ℝ} {c : Case} {w : Wit}

variable {R Cw Z : ℝ} {f : FreeList → ℝ≥0∞}
  {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}

variable {Y : Fixd} {rk₀ : FH.B.RankRule}
   {Df0 CA q : ℝ} {ℓ : ℝ≥0∞} {md : Mode} {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}

def Selection (rk : RankRule) (Y : Fixd) : Prop :=
  ∃ L > 0, ∀ {Df0 Cw CA q : ℝ} {ℓ : ℝ≥0∞} {md : Mode}
    {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}, 256 ≤ Df0 → 0 < q →
    U.WSqv rk Y Df0 Cw CA q ℓ md cs ws gg →
    ∀ᶠ n in atTop, Law rk (cs n) (ws n) (gg n) L

theorem selection (ch : F7.Charges rk (XF X Cs ps))
    (pr : MF.Window rk X Cs ps Cb C₀ K) (y : 0 < Cb) (z : 0 < C₀) (k : 1 ≤ K)
    (hx : X.Ok) (hc : 0 < Cs) (hp : 0 < ps) :
    Selection rk (XF X Cs ps) := by
  obtain ⟨R,hr,a⟩ := ch
  have H := XF_ok hx hc hp
  have l := F7.boundC_pos (XF X Cs ps).P₀ (MF.quad_pos hx y z k) (MF.trim_pos hx z k)
  refine ⟨billC (XF X Cs ps).P₀ X R Cb C₀ K,by unfold billC;positivity,?_⟩
  intro Df0 Cw CA q ℓ md cs ws gg hd hq hw
  have e := Gauge.ready (Cs:=Cs) (ps:=ps) hx hd hq hw
  filter_upwards [e,FM8.field_small H hw,hw.sq.old.top.eventually_ge_atTop 512,a hd hq hw]
    with n x hb d u
  exact single H hx pr y z k x.some (hw.sq.old.pri n) (hd.trans (hw.sq.pri n).df)
    (hw.ok n) d hb (U.gg_nn hw hq (by linarith)) u

theorem item [FHGR.U.Item3] {D : FH.HI.Local} (hr : BR.RankLoc rk₀)
    (hm : U.MeasOk (FH.W.rkF rk₀)) (hD : D.Good) (pref) (hf : FHGR.U.Adm3 X)
    (ht : X.X.P₀.τ = D.τ) (hc : 0 < Cs) (hp : 0 < ps)
    (st : FH.T.U.StdAt (FH.P.modelP D pref) Cs ps) : Selection (FH.W.rkF rk₀) (XF X Cs ps) := by
  obtain ⟨Cb,y,C₀,z,K,k,pr⟩ := MF.window_model hm hD pref hf ht hc st
  exact selection (F7.item hr hm hD pref hf ht hc hp st) pr y z k hf.ok hc hp
#print axioms item
end FH.Ins
