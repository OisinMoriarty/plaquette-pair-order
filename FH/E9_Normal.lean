/-
FH.E9_Normal. A uniform growth theorem for strictly monotone fields handles all normalized convex laws.
-/
import FH.E9_Transfer
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}

theorem sub_energy (hq : E1 q 1 ω) (hp : L2v U P) (hj : L2v U J)
    (ha : ∀ᵐ y ∂volume.restrict U, Sub q (P y) (J y)) :
    en U P ≤ en U J := by
  apply integral_mono_ae hp.isq hj.isq
  filter_upwards [ha] with y hy
  have z := (sub_bounds hq hy).2.1
  rw [one_mul] at z
  rw [← nE_sq, ← nE_sq]
  exact pow_le_pow_left₀ (nE_nn _) z 2

theorem normal (h : InteriorGrowth (ω+1) K ε) (hk : 0 < K)
    (hq : E1 q 1 ω) (hr : 0 < R) (hp : W12 (Qs R x) u P)
    (hj : L2v (Qs R x) J) (hd : DivFree (Qs R x) J)
    (ha : ∀ᵐ y ∂volume.restrict (Qs R x), Sub q (P y) (J y))
    (hs : 0 < s) (hR : s ≤ R) :
    en (Qs s x) J ≤ (64*ω^2*K*(2*(ω+1))) * (s/R)^(2+ε)*en (Qs R x) J := by
  have ho := hq.Cpos
  apply sub_nonpos.mp
  apply closed_tangent (M := 8*ω*(en (Qs R x) P + en (Qs R x) J))
  intro t ht ht1
  have law := envelope hq ((one_le_inv₀ ht).mpr ht1.le) ht ht1.le
  obtain ⟨v,G,hg,b,eq⟩ := solve law hp hr
  have d := compare hq ht ht1.le hp.gr hj hg.weak.gr (eq J hj hd) b
  have l := local_gain hq ht ht1.le hp.gr hj hg.weak.gr ha (box_sub hR x)
  have e := (limits law.data hg.weak.gr).1.trans (b.trans (limits law.data hp.gr).2)
  have f : en (Qs R x) G ≤ 2*(ω+1)*en (Qs R x) J := by
    have g := mul_le_mul_of_nonneg_left (sub_energy hq hp.gr hj ha)
      (show 0 ≤ ω+1 by positivity)
    linarith only [e,g]
  have m := (h _ _ _ _ law x R hr v G hg s hs hR).trans
    (mul_le_mul_of_nonneg_left f (by positivity))
  have n := add_le_add (mul_le_mul_of_nonneg_left d (show 0 ≤ 8*ω by positivity))
    (mul_le_mul_of_nonneg_left m (show 0 ≤ 64*ω^2 by positivity))
  linarith only [l.trans n]

#print axioms normal
end FHE.Interior
