/- The adaptive depth and low-flux cutoff meet the entropy threshold on the whole witness sequence. -/
import FH.P12_Collect
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Gauge
open FH FH.QG.SH.MF FH.QG.SH.MF.Tr
local notation "er" => ENNReal.ofReal
variable {Y : Fixd} {rk : RankRule} {c : Case} {w : Wit}
variable {A B C D J K L M N V U W α β γ δ ε κ r s t σ : ℝ}
variable {R : Patch} {S : Finset Pos} {o : Fin 3} {n m : ℕ}

namespace Season
variable (h : Season Y rk c w β γ α B C M)
include h

theorem fit (hy : FixOk Y) (he : 0 < ε)
    (hp : Thin.slabPrice (256*C) Y.P₀.σ * c.D^Y.P₀.σ ≤ ε/128 * c.D^(2*Y.κd))
    (hr : R.r ≤ 2*c.D) (hv : (S.card:ℝ) ≤ 4096*c.D^3) :
    1 ≤ budget β Y.κd c.D ∧ Thin.Size R S ⌈R.r⌉₊ (256*C) c.P.σ ε
      (Thin.entropy c.P.σ c.D) (budget β Y.κd c.D) (cutoff c.a Y.κd c.D) := by
  have hd : 1 ≤ c.D := by linarith [h.large]
  obtain ⟨hb,hτ⟩ := affords hd hy.g8.1 h.high h.rate h.room
  refine ⟨hb,Thin.size hd h.sigma h.upper (by linarith [h.area]) hr hv ?_⟩
  have hσ : c.P.σ = Y.P₀.σ := h.same.2.2.1
  rw [hσ]
  exact hp.trans (mul_le_mul_of_nonneg_left hτ (by positivity))

theorem scalepay (hy : FixOk Y) (hr : R.r ≤ 2*c.D) :
    budget β Y.κd c.D * (β⁻¹*(pinPrice α B*w.A c γ)) * ((R.m:ℝ)+1) ≤
      2*seriesC c.P.σ*(pinPrice α B*w.A c γ) := by
  refine pin_bill h.sigma h.upper hr ?_ (by linarith [h.large])
    (zero_lt_one.trans_le (h.beta_one hy)) h.pins.nn
  rw [show c.P.σ = Y.P₀.σ from h.same.2.2.1]
  linarith [hy.g11.1,hy.g11.2.2.2.2.2.2]

theorem coefficients (he : Strong α ε) (hk : 0 ≤ K) (hm : 0 < M) :
    Coefficients K c.P.σ α B C M ε := ⟨hk,h.sigma,h.quad,h.skin,h.area,hm,he.pos⟩

theorem rotated (he : Strong α ε) (hr : R.r ≤ 2*c.D)
    (hv : (S.card:ℝ) ≤ 4096*c.D^3) (o : Fin 3) :
    Quotes h.sample.mean (watch c w) (S.image (rot o)) R.r α ε (256*C)
      (fixedA α*w.A c γ) (fixedB B*c.D^3) c.P.σ := by
  refine h.quotes he hr ?_
  rw [Finset.card_image_of_injective _ (rot_inj o)]
  exact hv

end Season
#print axioms Season.scalepay
#print axioms Season.fit
end FH.QG.SH.Gauge
