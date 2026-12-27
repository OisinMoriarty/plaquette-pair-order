import FH.S22_Center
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

def fee (c : Case) (u t : ℝ) :=
  t^c.P.σ * (u/t)^3 / TT c.P c.H u * (unit c / (u/t)^2)^2

def rate (σ t : ℝ) := t^σ * t * t⁻¹^4

theorem fee_pos (h : 0 < c.D) (p : 0 < u) (q : 0 < t) :
    0 < fee c u t := by
  have a := amp_pos c.P c.H p
  have b : 0 < c.a := amp_pos _ _ h
  unfold fee TT unit
  positivity

theorem rate_pos (σ : ℝ) (q : 0 < t) : 0 < rate σ t := by unfold rate; positivity

theorem fee_eq (h : 0 < c.D) (p : 0 < u) (q : 0 < t) :
    fee c u t = t^c.P.σ * t * (c.a / amp c.P c.H u)^2 * (u/c.D)⁻¹^4 := by
  have a := amp_pos c.P c.H p
  unfold fee TT unit
  field_simp

theorem amp_le (h : 0 < c.D) (p : 0 < u) (ha : c.a = primary c) :
    c.a / amp c.P c.H u ≤ (u/c.D)^c.P.γ := by
  have r : 0 < u^(-c.P.γ) := by positivity
  rw [ha,primary]
  refine (div_le_div_of_nonneg_left (by positivity) r (le_max_left _ _)).trans_eq ?_
  rw [Real.div_rpow p.le h.le,Real.rpow_neg p.le,Real.rpow_neg h.le,inv_div_inv]

theorem fee_bound (h : 0 < c.D) (p : 0 < u) (q : 0 < t) (ha : c.a = primary c) :
    fee c u t ≤ t^c.P.σ * t * ((u/c.D)^c.P.γ)^2 * (u/c.D)⁻¹^4 := by
  rw [fee_eq h p q]
  have a := amp_pos c.P c.H p
  have b : 0 < c.a := amp_pos _ _ h
  gcongr
  exact amp_le h p ha

#print axioms fee_bound
end FH.S22
