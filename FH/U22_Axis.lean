import FH.U22_Balance
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.U22
open FH FH.U FH.T FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.S22 FH.T22
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y₀ : Fixd} {P : Params} {c : Case} {w : Wit} {f₀ : Flag}
    {h₀ : MHist} {V Q : Box} {fl : FreeList} {μ : Mean}
    {A B C D L M N K U V₀ q₀ t r u α β γ δ σ η κ ζ ε τ ξ kmax cq Cq Df0 CA : ℝ}
    {n j k d m l a b : ℕ} {p q z : Pos} {S : Finset Pos} {o : Fin 3}
    {F : Field} {H : Observer} {e f g W : Sheet} {R : Patch} {T : Tile}
    {ph : Phase} {X₀ v₀ : V3} {W₀ : R12.Panel}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q₁ : Vec → ℝ} {md : Mode} {ℓ : ℝ≥0∞} {X₁ : FHG.Fix3} {Cs ps : ℝ}
variable {s : ℝ}
variable {Z₀ : Factors}

def axisPrice (z : Factors) (D γ σ δ : ℝ) :=
  base z * δ + sites z * D⁻¹ + moves z * D^(-(1-γ)) +
    sides z σ * D^(-(1-σ-2*γ))

theorem axis_eq (z : Factors) (h : 0 < D) (γ σ δ : ℝ) :
    balance z (D^(-γ)) D σ δ = axisPrice z D γ σ δ := by
  unfold balance axisPrice
  have a : 0 < D^γ := by positivity
  rw [Real.rpow_neg h.le,inv_inv,show -(1-γ) = γ-1 by ring,
    show -(1-σ-2*γ) = σ+(γ+γ)-1 by ring,
    Real.rpow_sub_one h.ne',Real.rpow_sub_one h.ne',
    Real.rpow_add h,Real.rpow_add h]
  simp only [div_eq_mul_inv,sq]

theorem vanishes (h : FixOk Y₀) (z : Factors) (τ δ : ℝ) :
    Tendsto (fun D : ℝ => weight Y₀ τ * axisPrice z D Y₀.P₀.γ Y₀.P₀.σ δ) atTop
      (𝓝 (weight Y₀ τ * (base z * δ))) := by
  have q : 0 < 1 - Y₀.P₀.γ := by linarith [h.g2]
  have r : 0 < 1 - Y₀.P₀.σ - 2*Y₀.P₀.γ := by linarith [h.g11.1,h.g11.2.1]
  have t := ((((tendsto_const_nhds (x:=base z * δ)).add
    ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (sites z))).add
    ((tendsto_rpow_neg_atTop q).const_mul (moves z))).add
    ((tendsto_rpow_neg_atTop r).const_mul (sides z Y₀.P₀.σ))).const_mul (weight Y₀ τ)
  simpa only [mul_zero,add_zero] using t

#print axioms vanishes
end FH.U22
