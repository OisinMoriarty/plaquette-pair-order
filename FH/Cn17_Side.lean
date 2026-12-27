/-
FH.Cn17_Side. All scale constraints needed by the placement bounds hold uniformly in the allowed sides.
-/
import FH.Cn17_Mixture
import FH.BP_Uniform
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E17
open FH FH.U FH.BP
open Classical
local notation "er" => ENNReal.ofReal

variable {D : ℝ} {P : Params} {X : Fixd}
structure Ready (P : Params) (D c₀ C e : ℝ) : Prop where
  big : 2000 ≤ D
  dep : 18 ≤ c₀*D
  k : 0 < ratio P
  base : b₀ ≤ P.B
  low : (P.B:ℝ) ≤ D/ratio P
  pos : 0 < P.σ
  top : P.σ ≤ 1
  fee : ∀ u, D/ratio P ≤ u → 24576*4*C*(ratio P)^3/e ≤ u^P.σ
  cal : 16*(C+300)/e ≤ D
  fine : ∀ u, D/ratio P ≤ u → qAp P u ≤ gap D

theorem eventually_ready (hX : FixOk X) {c₀ : ℝ} (hc : 0 < c₀) (C e : ℝ) :
    ∀ᶠ D : ℝ in atTop, ∀ P, SameP X.P₀ P → Ready P D c₀ C e := by
  let k := ratio X.P₀
  have hk : 0 < k := ratio_pos hX
  have hs : 0 < X.P₀.σ := hX.g11.1
  have hm : X.P₀.σ ≤ 1 := by linarith [hX.g11.2.2.2.2.1,hX.g12.2.2,hX.g2]
  have bb : b₀ ≤ X.P₀.B := by
    apply Nat.le_of_dvd _ hX.bb.1
    obtain ⟨n,t⟩ := hX.bb.2
    rw [t];positivity
  filter_upwards [price_eventually hk hs (24576*4*C*k^3/e),fine_eventually hk hs,
    eventually_ge_atTop (16*(C+300)/e),eventually_ge_atTop 2000,
    eventually_ge_atTop ((X.P₀.B:ℝ)*k),eventually_ge_atTop (18/c₀)]
    with D fee fine a b d dep P p
  have hB : P.B = X.P₀.B := p.2.2.2.2.2.2.2.2.1
  have hσ : P.σ = X.P₀.σ := p.2.2.1
  have rr : ratio P = k := ratio_same p
  have z := (div_le_iff₀ hc).mp dep
  rw [mul_comm] at z
  refine ⟨b,z,rr.symm ▸ hk,hB.symm ▸ bb,?_,hσ.symm ▸ hs,hσ.symm ▸ hm,?_,a,?_⟩
  · rw [hB,rr];exact (le_div_iff₀ hk).mpr d
  · rw [hσ,rr];exact fee
  · unfold qAp;rw [hσ,rr];exact fine

#print axioms eventually_ready
end FH.E17
