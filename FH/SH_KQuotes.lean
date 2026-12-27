/-
  Normalized rectangular tilts in the marked law. The estimates hold throughout the dyadic range, with a common pin extraction term.
-/
import FH.SH_KWidth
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

namespace Market
variable (h : Market rk c w β γ α B C)
include h

theorem both (t : Boxes ι) (he : t.b = w.b) (hu : Width u s c.P.σ) (hl : u ≤ c.D/2) :
    h.sample.mean.E (fun fl => er (Real.exp (β * (w.h fl).M)) *
        er (Real.exp (t.reads c.P ((watch c w).hist fl)))) ≤
      er (Real.exp (Patch.rate (fixedA α*w.A c γ) (fixedB B*c.D^3) c.P.σ s +
        α*t.bulk + 256*C*s^c.P.σ*t.area u)) :=
  (h.tests u hu.min hl ι t he).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (h.reduce t he hu)))

theorem prices (hu : Width u s c.P.σ) (hl : u ≤ c.D/2) :
    (watch c w).Prices h.sample.mean α (256*C*s^c.P.σ)
      (Patch.rate (fixedA α*w.A c γ) (fixedB B*c.D^3) c.P.σ s) u := by
  refine ⟨w.b,h.small,?_⟩
  intro ι t he
  refine (h.sample.mean.mono ?_).trans (h.both t he hu hl)
  exact fun fl _ => le_mul_of_one_le_left (zero_le _)
    (ENNReal.one_le_ofReal.mpr (Real.one_le_exp (mul_nonneg h.rate (Nat.cast_nonneg _))))

theorem quotes (he : Strong α ε) (hr : r ≤ 2*c.D)
    (hs : (S.card:ℝ) ≤ 4096*c.D^3) :
    Quotes h.sample.mean (watch c w) S r α ε (256*C)
      (fixedA α*w.A c γ) (fixedB B*c.D^3) c.P.σ := by
  have hd := h.large
  have hc := h.area
  refine ⟨he,by positivity,h.sigma,h.upper,h.base,hs.trans
    (mul_le_mul_of_nonneg_right (fixedB_le h.skin) (by positivity)),?_⟩
  intro n hn hu
  obtain ⟨u,hl,hf⟩ := width (show 256 ≤ c.D/2 by linarith) (s:=n) (by exact_mod_cast hn)
    (by linarith) h.sigma h.upper
  exact ⟨u,hf.nn,hf.fit,(h.prices hf hl).tests⟩

end Market

#print axioms Market.quotes
#print axioms Market.both
end FH.QG.SH.Gauge
