/-
  Pass from a discrete cost on integer translations to the exact joint probability bound on history and placement.
-/
import FH.SH_JDraw
import FH.SH_JCount
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Avg
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12
local notation "er" => ENNReal.ofReal
open FH.QG.SH.MF
open FH.QG.SH.MF.Tr hiding Patch
variable {B : Patch} {V Q : Box} {P P₀ : Params} {c : DConst} {S : State} {lam : Record}
variable {d r s a C t D θ ξ Cb Ca Cp : ℝ} {b : V3_D} {x y : Site}
variable {p z : Pos} {n k cp m : ℕ} {fl : FreeList} {H : Observer} {μ : Mean} {o : Fin 3}
variable {Φ : MPot}

namespace Patch

theorem transfer (h : FreeLaw S b Q lam) (hh : Room Q.s k cp) (hq : Exact Q) (hd : 0 < Q.s)
    (hs : B.Sized r) (hu : 20 ≤ ξ*Q.s) (x : Site)
    (hi : ∀ i : Draw Q.s k cp, ∀ θ ∈ phases, B.Inside (plot Q k cp x i θ) Q.s (ξ*Q.s))
    (f : Sheet) (hf : ∀ fl p, 0 ≤ f fl p)
    (he : ∀ V, B.Inside V Q.s (ξ*Q.s) → ∀ fl, h.mean.live fl →
      hfun (B.flux S.P lam V (eventsOf fl) / r^2) ≤ f fl (B.index V))
    (hp : Paid h.mean (fun fl => ∑ p ∈ B.basis Q ξ, f fl p) (C*Q.s^3)) :
    FH.J12.Cost S b Q lam (fun i θ ℓ =>
      er (hfun (B.flux S.P lam (plot Q k cp x i θ) ℓ / r^2))) (er (major k cp * C)) := by
  let L (p : Pos) := h.mean.E fun fl => er (f fl p)
  let I := B.basis Q ξ
  refine ⟨fun i θ => B.majorant I L (plot Q k cp x i θ),
    measurable B I L Q k cp x,?_,B.draw_cost hh x hd (h.bound_paid I hf hp)⟩
  intro i θ ht
  have hv := hi i θ ht
  rw [←free_eq h]
  refine mul_le_mul_right' ((h.mean.mono ?_).trans (self_le (belongs hq hu hs.1 hv) L)) _
  exact fun fl hl => ENNReal.ofReal_le_ofReal (he _ hv _ hl)
end Patch

#print axioms Patch.transfer
end FH.QG.SH.Avg
