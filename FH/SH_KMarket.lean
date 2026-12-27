/-
  A single family of disjoint exponential tests, with the whole pin weight kept in the numerator.
-/
import FH.SH_KLaw
import FH.SH_QLocal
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

def Tested (rk : RankRule) (X : FHG.Fix3) (Cs ps α B C : ℝ) : Prop :=
  ∀ c, U.SPrior rk (XF X Cs ps) c → 256 ≤ c.Df →
    ∀ u s, (mesh 0:ℝ) ≤ u → u ≤ (1-X.X.cgap)*c.D → u ≤ s → FH.F8.Price X u c.H c.Hact →
    ∀ (Q : Box), Large Q u → ∀ (G : Graph) (ι : Type) (t : Boxes ι),
      U.GraphOk Q G → (∀ e, c.Λ - s ^ (-c.P.δ) ≤ (G.edge e).charge) →
    ∀ (Fl : List Flag), FlagsOk c.P c.r₀ s Q Fl → ∀ lam E, Unrestr Q lam → U.ExtOk E Q lam →
    Zw rk c.P c.g t.b c.Φ E Q lam G c.H Fl
      (fun fl => er (Real.exp (t.reads c.P ⟨Q,lam,G,fl,false⟩))) ≤
      er (Real.exp (t.price c.P α B C u Q))

structure Market (rk : RankRule) (c : Case) (w : Wit) (β γ α B C : ℝ) : Prop where
  sample : Sample rk c w
  honest : Honest sample.mean (watch c w)
  large : 512 ≤ c.D
  volume : w.Q.vol ≤ 8*c.D^3
  small : n3 w.b ≤ 1/2
  rate : 0 ≤ β
  gauge : 0 ≤ γ
  quad : 0 < α
  skin : 0 < B
  area : 0 < C
  sigma : 0 < c.P.σ
  upper : c.P.σ ≤ 1
  tests : ∀ (u : ℝ), (mesh 0:ℝ) ≤ u → u ≤ c.D/2 →
    ∀ (ι : Type) (t : Boxes ι), t.b = w.b →
      sample.mean.E (fun fl => er (Real.exp (β * (w.h fl).M)) *
        er (Real.exp (t.reads c.P ((watch c w).hist fl)))) ≤
          er (Real.exp (t.price c.P α B C u w.Q - c.P.p*w.Q.vol + w.B + γ))

theorem Tested.market (h : Tested rk X Cs ps α B C)
    (hx : X.Ok) (ha : 0 < α) (hb : 0 < B) (hc : 0 < C)
    (hs : Sample rk c w) (hp : U.SPrior rk (XF X Cs ps) c)
    (hf : 256 ≤ c.Df) (hw : U.WitOk rk w c Cb) (hd : 512 ≤ c.D)
    (ho : Offer rk X c w β γ) (hg : 0 ≤ γ) (hm : n3 w.b ≤ 1/2) :
    Market rk c w β γ α B C := by
  have hσ : c.P.σ = X.X.P₀.σ := hp.same.2.2.1
  have hv := cube_vol hw.cube.1 (by rw [hw.cube.2];linarith)
  rw [hw.cube.2] at hv
  have h₀ : 0 < c.D := by linarith
  refine ⟨hs,hs.honest hw,hd,hv.2.trans (by linarith [show 0 ≤ c.D^3 by positivity]),
    hm,ho.rate,hg,ha,hb,hc,hσ ▸ hx.x.g11.1,?_,?_⟩
  · rw [hσ]
    linarith [hx.x.g11.2.1,show 0 < X.X.P₀.γ from hx.gpos]
  intro u hu hd' ι t ht
  have hl : Large w.Q u := by
    obtain ⟨-,he,hr,ht⟩ := hw.cube.1
    rw [hw.cube.2] at hr ht
    norm_num [b₀,abs_le] at hr
    exact ⟨by linarith,by rw [←he];linarith,by linarith⟩
  have hu' := zero_lt_one.trans_le ((mesh_one 0).trans hu)
  have hy : u ≤ (1-X.X.cgap)*c.D := by
    linarith only [hd',h₀,mul_le_mul_of_nonneg_right (hx.x.gap.2.trans (min_le_right _ _)) h₀.le]
  have hq := h _ (prior hp ho.test ho.pay) hf u c.D hu hy (by linarith)
    (ho.price.down hx hu' (by linarith)) _ hl _ ι t hw.graph hw.ch w.Fl hw.flags _ _ ho.wall ho.ext
  rw [hs.eq]
  apply ho.expect
  rw [ht] at hq
  exact hq

#print axioms Tested.market
end FH.QG.SH.Gauge
