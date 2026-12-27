/-
  All market and support estimates along an arbitrary F.12 witness sequence, with the count price from F.8.
-/
import FH.SH_KRoom
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Gauge
open FH
local notation "er" => ENNReal.ofReal

open FH.T FH.F8
variable {X : FHG.Fix3} {Cs ps : ℝ} {rk : RankRule} {c : Case} {w : Wit}
variable {Q : Box} {P : Params} {G : Graph} {lam : Record} {F : Flag}
variable {H Ha H' : ℝ≥0∞} {g g' γ β d s u B C Cb : ℝ}
variable {x : Fin 3 → ℝ} {Φ : MPot} {E : ExtM} {Fl : List Flag}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {fl : FreeList}
variable {md : Mode} {q L Df0 CA : ℝ} {ℓ : ℝ≥0∞}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}
open FH.QG.SH.MF FH.QG.SH.MF.Tr
variable {α ε A M R r σ : ℝ} {ι : Type} {S : Finset Pos}

variable {Y : Fixd}

def countPrice (Y : Fixd) (CA : ℝ) := 24*(FM8.cubic Y CA + 1)
theorem countPrice_pos (hy : FixOk Y) (CA : ℝ) : 0 < countPrice Y CA := by
  have := FM8.cubic_pos hy CA
  unfold countPrice;positivity

structure Season (Y : Fixd) (rk : RankRule) (c : Case) (w : Wit) (β γ α B C M : ℝ) : Prop
    extends Market rk c w β γ α B C where
  same : SameP Y.P₀ c.P
  window : B9 c.P c.D c.H c.Hact
  money : Paid toMarket.sample.mean (massBound (watch c w)) (M*c.D^3)
  room : c.D^(4*Y.κd) ≤ β*c.a
  low : 0 < c.a
  high : c.a ≤ 1

theorem tiny (hy : FixOk Y) (h : U.WSqv rk Y Df0 Cb CA q ℓ md cs ws gg) :
    ∀ᶠ n in atTop, n3 (ws n).b ≤ 1/2 := by
  filter_upwards [h.sq.old.top.eventually_gt_atTop 0, (U.hyp_a h.sq.old hy).eventually
    (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / (2*(|Cb| + 1)) by positivity))] with n h0 a
  have p : 0 ≤ (cs n).a := (amp_pos _ _ h0).le
  replace a : dist (cs n).a 0 < 1 / (2*(|Cb| + 1)) := a
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg p,lt_div_iff₀ (by positivity)] at a
  exact (h.ok n).fld.trans (by nlinarith [le_abs_self Cb])

theorem Tested.season (h : Tested rk X Cs ps α B C)
    (hx : X.Ok) (hy : FixOk (XF X Cs ps)) (hm : U.MeasOk rk)
    (ha : 0 < α) (hb : 0 < B) (hc : 0 < C)
    (hd : 256 ≤ Df0) (hq : 0 < q)
    (hs : U.WSqv rk (XF X Cs ps) Df0 Cb CA q ℓ md cs ws gg) :
    ∀ᶠ n in atTop, Season (XF X Cs ps) rk (cs n) (ws n)
      (eta (cs n) md q) (gg n) α B C (countPrice (XF X Cs ps) CA) := by
  have hd' : 26 ≤ Df0 := by linarith
  have ht := hs.sq.old.top
  filter_upwards [ht.eventually_ge_atTop 512,ht.eventually (depth_room hy hq),ready hx hd hq hs,
    FM8.first hy hm hd' hq hs,FM8.control_ev hy hd' hq hs,U.sizes hy hs.sq.old,tiny hy hs]
    with n hn h₁ ⟨ho⟩ he ha' h₂ h₃
  have p := hs.sq.old.pri n
  have d : 0 < (cs n).D := by linarith
  have g := sample hm p.c11 (hs.evm n) ha'
  have market := h.market hx ha hb hc g p (hd.trans (hs.sq.pri n).df) (hs.ok n) hn ho
    (U.gg_nn hs hq d) h₃
  refine ⟨market,p.same,hs.sq.old.rate n,?_,h₁ _ rfl p.same (hs.rng n) md,
    amp_pos _ _ d,h₂.2.2.2.1⟩
  refine Paid.of_meas (fun _ _ => by simp only [massBound];exact measurable_const)
    (mul_nonneg (countPrice_pos hy CA).le (by positivity)) ?_
  rw [market.sample.eq]
  exact he

#print axioms Tested.season
end FH.QG.SH.Gauge
