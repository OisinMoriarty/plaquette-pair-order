/- Lattice F.12 estimate. In the top branch U need not include the enlarged term. -/
import FH.P12_Fit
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

theorem translated (hy : FixOk Y) (he : Strong α ε) (hk : 0 ≤ K) (hm : 0 < M)
    (hp : Thin.slabPrice (256*C) Y.P₀.σ * c.D^Y.P₀.σ ≤ ε/128 * c.D^(2*Y.κd))
    (hr : R.r ≤ 2*c.D) (hd : R.r ≤ K*(2:ℝ)^R.m) (hb : 0 < R.b)
    (hv : (S.card:ℝ) ≤ 4096*c.D^3) (hi : Margin w.Q S o (2^R.m) R.a R.b)
    (hu : w.A c γ ≤ U) (hl : c.D^3*R.r^(c.P.σ-1) ≤ U)
    (hx : c.H = ⊤ ∨ c.D^(-Y.κd/2)*c.T ≤ U) :
    Paid h.sample.mean (R.total (field (watch c w) o) S)
      (lattice K c.P.σ α B C M ε*U) := by
  have hc := h.coefficients he hk hm
  have hq := h.rotated he hr hv o
  rcases hx with ht|hx
  · have local_eq := h.honest.sources_zero (fun _ h₀ => h.no_pins h.window ht h₀)
      o (show Margin (watch c w).Q S o (2^R.m) R.a R.b from hi)
    refine (hq.free R h.honest.graph h.honest.moves h.money hk hd local_eq).cost ?_
    have hU := zero_le_one.trans (h.one.trans hu)
    exact (mul_le_mul_of_nonneg_left (hc.raw hu hl) (Patch.freeC_pos h.sigma hk).le).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hc.strong hU))
  · obtain ⟨hB,hs⟩ := h.fit hy he.pos hp hr hv
    have hd' : 1 ≤ c.D := by linarith [h.large]
    have ha := hq.award hs hb
    have hj := hq.inputs h.honest.graph h.honest.moves h.money
    refine (Thin.translated R hb (watch c w) o (budget β Y.κd c.D) (cutoff c.a Y.κd c.D)
      hB hk hd hj h.honest hi h.money (h.pins_paid (zero_lt_one.trans_le (h.beta_one hy))) ha).cost ?_
    rw [mul_assoc (12:ℝ)]
    exact hc.combine hu hl (h.scalepay hy hr)
      ((cut_bill hd' hy.g8.1 hv c.a).trans (mul_le_mul_of_nonneg_left hx (by norm_num)))

end Season
#print axioms Season.translated
end FH.QG.SH.Gauge
