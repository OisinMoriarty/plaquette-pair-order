import FH.S22_Space
import FH.V16_Gain
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.S22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.R22
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Q R : Box}
    {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
    {A B C D L M N T K t s r α β γ σ κ δ ε : ℝ}
    {m n k j l d a b : ℕ} {x y z : Vec} {J : Vec → Vec} {p q : Pos} {S : Finset Pos}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
variable {ph : Phase} {X₀ v₀ : V3} {u ξ ρ η : ℝ} {W₀ : FH.QG.SH.Avg.Patch} {tile : Tile}

def Decay (J : Vec → Vec) (ξ η A : ℝ) :=
  ∀ x z, FHE.Qs (ξ/4) x ⊆ FHE.Q → 0 < z → 12*z ≤ ξ/4 →
    FHE.L2v (FHE.Qs (12*z) x) J ∧ FHE.en (FHE.Qs (12*z) x) J ≤ A * z^(2+η)

def energyCost (ω N ξ η C : ℝ) := C * (48/ξ)^(2+η) * (ω*FHE.CP^2*N^2)

theorem decay {q : Vec → ℝ} {cq Cq : ℝ} (h : FHE.V16.Current q cq Cq N J)
    (hg : FHE.Gain C η (Cq/cq)) (hc : 0 < C) (hx : 0 < ξ) :
    Decay J ξ η (energyCost (Cq/cq) N ξ η C) := by
  intro x z hi zp zl
  constructor
  · refine h.energy.mono (Set.Subset.trans ?_ hi)
    exact fun y hy i => (hy i).trans_le zl
  · refine (h.decay hg hc x hi (by positivity) zl).trans_eq ?_
    rw [show 12*z/(ξ/4) = (48/ξ)*z by ring,Real.mul_rpow (by positivity) zp.le]
    unfold energyCost;ring

theorem Decay.localize (h : Decay J ξ η A) (hc : R22.Complete c w fl J ε)
    (e : w.Q.deep X₀ (ξ*c.D)) (hu : 0 < u) (hu' : 12*(u/c.D) ≤ ξ/4) (hx : 0 < ξ) :
    let Ω := FHE.Qs (12*u/w.Q.s) (loc3 w.Q X₀)
    FHE.L2v Ω J ∧ FHE.en Ω J ≤ A * (u/c.D)^(2+η) := by
  rw [←hc.eq] at hu' e ⊢
  dsimp
  rw [mul_div_assoc]
  exact h _ _ (protected_box hc.thick e hx) (div_pos hu hc.thick.left.1) hu'

#print axioms decay
#print axioms Decay.localize
end FH.S22
