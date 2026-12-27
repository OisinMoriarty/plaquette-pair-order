/-
FH/CY_RPrice for the restricted class of exteriors (no free pin at g = 0). The proof is that of the original.
Reducing both ambient estimates to unmarked energy agreement.
-/
import FH.RZ_RData
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RZ.GT
open FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.R6.CN
open FH.RiskH.Prim FH.RiskH.Wire FH.RiskH.Charts FH.RiskH.Part FH.RiskH.NP.Part FH.RiskH.NP.General
open FH.HI
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {k : ℕ}
  {hor : Bool} {b : FHG.Fld} {Φ : FHG.MPot} {y : Fld} {Ct ct Λ ρ₀ ρ₁ : ℝ}
attribute [local irreducible] FHG.cps

set_option maxHeartbeats 500000 in
theorem stage_price (hv : s.Valid) (hp : s.Period k d J) (hor : Bool)
    (prev : ∀ j < k, FH.RiskH.NP.General.Good s j)
    (hD : s.D.Good) (hd : 2 ≤ d)
    (hs : SmallField b) (hh : b.hor = hor)
    (hy : ‖FH.W.cx b‖ ≤ (thin s.c (s.A+1)).del s.q.R₀ k)
    (hR : 28672*s.c.C4 ≤ s.q.R₀)
    (ht : Thin d J Φ) (he : Exposed s.P s.g hor b (s.S d J hor k).1 Φ)
    (l0 : 0 ≤ Λ) (L : Λ+1 ≤ Ct) (hct : ct ≤ 1)
    (h : FHGR.U.C25 s.rk s.P (FHG.Hof s.g) s.g b Φ ρ₀ ρ₁ Λ 1 d J)
    (lo : 3000 ≤ ρ₀) (gap : 200*ρ₁ ≤ min (d:ℝ) J) :
    FH.HY.Maj (s.M d J hor) (Spn (s.initial d J hor)) s.g
      (expr s.P hor b (s.S d J hor k).1) (FHG.Zper s.P s.g b Φ d J) ρ₀ ρ₁ Ct ct ∧
    (∫⁻ ω, ‖expr s.P hor b (s.S d J hor k).1 ω ∅‖ₑ ∂muB s.P J s.g ∅)
       = FHG.Zper s.P s.g b Φ d J := by
  have hm := stage_meas hv hp hor prev hs.1 hh
  have q := stage_plan hv hp hor prev hy hR
  exact ⟨unclip (general (hv.base _ _ _ hor hp).1
    (fun _ hG => diagram_all hD (spn_univ hG))
    hd hv.hg hs hh l0 L hct h lo gap (q.price ht (exposed_clipped he)) hm),
    ambient_free hd hv.hg hs hh hm (q.no_edges ht (exposed_clipped he))⟩

theorem stage_top (hv : s.Valid) (hp : s.Period k d J) (hor : Bool)
    (prev : ∀ j < k, FH.RiskH.NP.General.Good s j)
    (hD : s.D.Good) (hd : 2 ≤ d)
    (hR : 28672*s.c.C4 ≤ s.q.R₀)
    (ht : Thin d J Φ) (he : Exposed s.P s.g hor (zeroAxis hor) (s.S d J hor k).1 Φ)
    (l0 : 0 ≤ Λ) (L : Λ+1 ≤ Ct) (hct : ct ≤ 1)
    (h : FHGR.U.C25 s.rk s.P (FHG.Hof s.g) s.g (zeroAxis hor) Φ ρ₀ ρ₁ Λ 1 d J)
    (lo : 3000 ≤ ρ₀) (gap : 200*ρ₁ ≤ min (d:ℝ) J) :
    FH.HY.TopR (s.M d J hor) (Spn (s.initial d J hor)) s.g
      (s.S d J hor k).1 ρ₀ ρ₁ Ct ct := by
  have hz : ‖FH.W.cx (zeroAxis hor)‖ ≤ (thin s.c (s.A+1)).del s.q.R₀ k := by
    rw [zero_cx]
    exact (by simpa only [FH.R6.CN.cx_zero] using
      (cx_zero_le (thin_ok hv.hc hv.hA) hv.h1 k))
  obtain ⟨a,e⟩ := stage_price hv hp hor prev hD hd (zero_small hor) rfl hz hR ht he
    l0 L hct h lo gap
  rw [← e,eq_expr,zero_cx] at a
  exact a

#print axioms stage_top
end FH.RZ.GT
