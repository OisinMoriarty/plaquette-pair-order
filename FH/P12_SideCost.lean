/- The deterministic support costs fit inside the two terms of (F19), with no trial-size dependence. -/
import FH.P12_Panel
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr.R12
open FH
local notation "er" => ENNReal.ofReal
variable {μ : Mean} {H : Observer} {o : Fin 3} {Q V : Box} {G : Graph}
variable {A B C D M U t s r α β γ : ℝ}
variable {a b m n L : ℕ} {p q z : Pos} {S : Finset Pos}
variable {u v : Node} {T : Tile} {fl : FreeList} {rk : RankRule}
variable {f : Face} {P : Params}
open FH.HX.Cu
variable {W : FH.QG.SH.Avg.Patch} {x y : Site} {u₁ v₁ : V3}
variable {e : Fin G.E}
variable {c : Case} {w : Wit} {R : Patch} {Y₀ : Fixd} {rk₀ : FH.B.RankRule}
variable {J K ε σ ξ : ℝ}
open Gauge

variable (h : Season Y₀ rk c w β γ α B C M)
include h

theorem pin_bound (hy : FixOk Y₀) (ha : w.A c γ ≤ U) :
    Paid h.sample.mean (fun fl => (((watch c w).hist fl).M:ℝ)) (pinPrice α B*U) := by
  have hp := (zero_lt_one.trans_le (pinPrice_one h.quad h.skin)).le
  have hb := h.beta_one hy
  refine (h.pins_paid (zero_lt_one.trans_le hb)).cost ?_
  exact (mul_le_of_le_one_left (mul_nonneg hp (zero_le_one.trans h.one))
    (inv_le_one_of_one_le₀ hb)).trans (mul_le_mul_of_nonneg_left ha hp)

theorem side_variation (hy : FixOk Y₀) (hm : 0 < M) (L : ℕ) (o : Fin 3) (R : Patch)
    (ha : w.A c γ ≤ U) (hu : c.D^3 ≤ R.r*U) :
    Variation h.sample.mean (cost (watch c w) o L R.a R.b) (R.r^2*(sidePrice L α B M*U)) := by
  have he := (Layer.fringePlus_tv h.honest h.money (pin_bound h hy ha) o R).add
    (edge_variation h.money o L R)
  intro S
  refine (he S).cost ?_
  have hs := R.pos
  have hp := fee_pos L
  have hd := mul_le_mul_of_nonneg_left hu (show 0 ≤ (12+4*fee L)*R.r*M by positivity)
  unfold sidePrice
  linarith only [hd]

theorem grant_paid (hy : FixOk Y₀) (he : Strong α ε) (hk : 0 ≤ K) (hm : 0 < M)
    (hp : Thin.slabPrice (256*C) Y₀.P₀.σ * c.D^Y₀.P₀.σ ≤ ε/128 * c.D^(2*Y₀.κd))
    (hr : R.r ≤ 2*c.D) (hd : R.r ≤ K*(2:ℝ)^R.m) (hb : 0 < R.b)
    (hv : (S.card:ℝ) ≤ 4096*c.D^3) (hi : Margin w.Q S o (2^R.m) R.a R.b)
    (hu : w.A c γ ≤ U) (hl : c.D^3*R.r^(c.P.σ-1) ≤ U)
    (hx : c.H = ⊤ ∨ c.D^(-Y₀.κd/2)*c.T ≤ U) (hv' : c.D^3 ≤ R.r*U) (L : ℕ) :
    Paid h.sample.mean (fun fl => ∑ p ∈ S, grant (watch c w) o L R fl p)
      (facePrice L K c.P.σ α B C M ε*U) := by
  have hf := h.translated hy he hk hm hp hr hd hb hv hi hu hl hx
  refine (R.cover_paid hf (side_variation h hy hm L o R hu hv')).cost ?_
  unfold facePrice
  rw [←mul_assoc (32/R.r^2),div_mul_cancel₀ _ (pow_ne_zero 2 R.pos.ne')]
  exact le_of_eq (by ring)

#print axioms grant_paid
end FH.QG.SH.MF.Tr.R12
