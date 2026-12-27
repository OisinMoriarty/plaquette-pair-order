/-
The ordinary marked slab estimate at the selected common origin.
Summing its logarithmic allowance counts each selected slot exactly once.
-/
import FH.P84R_Inner
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FHG.Anchor (Inner)
variable {L J ℓ b j : ℕ} {ρ δ s c C₂ μ₀ : ℝ}
    {R : List FHG.Flag} {G : FHG.Graph} {w : World} {P : Params}

namespace Pick
variable (p : Pick P L J ℓ ρ R)

def cost (C₂ c overhead : ℝ) (j : ℕ) :=
  eight P ℓ C₂ - bonus P ℓ c (p.event j) + overhead*(L:ℝ)^2

theorem price [FHGR.U.Item3] (p : Pick w.P L J (FHGR.ellOf b L) ρ R)
    (hb : 0 < b) (r : Rates w (FHGR.ellOf b L) C₂ c μ₀)
    (h : j < J/L) (a : 0 < δ) (d : δ < 1)
    (g : ∀ Q, Inner L J Q → FHGR.U.GraphOk Q G)
    (q : ∀ i, w.Λ ≤ (G.edge i).charge)
    (l : 256*(w.P.K:ℝ) ≤ ρ)
    (Fi : Index → List FHG.Flag)
    (strip : ∀ i ∈ pieces L (FHGR.ellOf b L), i ∉ solid → Fi i = [])
    (cube : ∀ i ∈ solid, FHG.FlagsOk w.P w.r₀ (side b L) ((p.board δ j).piece i) (Fi i))
    (lam : Record) (hw : FHG.Unrestr (p.board δ j).slab lam) :
    w.cell (p.board δ j).slab lam G (family L (FHGR.ellOf b L) (p.event j) Fi) ≤
      expW (p.cost C₂ c (boardCost w.P.τ μ₀ b) j) :=
  Board.price hb r (p.chart h a d g q) ⟨strip,cube,p.extra l a d j⟩ hw
end Pick

namespace Schedule
variable {p : Pick P L J ℓ ρ R} (v : Schedule p δ)

theorem bonus_sum (d : 0 < δ) (e : δ < 1) (c : ℝ) :
    ∑ j ∈ v.es.toFinset, bonus P ℓ c (p.event j) =
      c*p.indices.card*(ℓ:ℝ)^(3-2*P.γ) := by
  have z : v.es.toFinset.filter (· ∈ p.indices) = p.indices := by
    ext j
    rw [Finset.mem_filter]
    exact ⟨And.right, fun m => ⟨v.selected d e m,m⟩⟩
  simp only [p.bonus_event]
  rw [← Finset.sum_filter,z,Finset.sum_const,nsmul_eq_mul]
  ring

theorem cost_sum (d : 0 < δ) (e : δ < 1) (c C₂ overhead : ℝ) :
    ∑ j ∈ v.es.toFinset, p.cost C₂ c overhead j =
      v.es.length*eight P ℓ C₂-c*p.indices.card*(ℓ:ℝ)^(3-2*P.γ)+
        v.es.length*overhead*(L:ℝ)^2 := by
  simp only [Pick.cost,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    v.bonus_sum d e c,List.toFinset_card_of_nodup v.path.distinct,nsmul_eq_mul]
  ring

theorem price_product (d : 0 < δ) (e : δ < 1) (c C₂ overhead : ℝ) (U : ℕ → ℝ≥0∞)
    (a : ∀ j ∈ p.marks δ, U j ≤ expW (p.cost C₂ c overhead j)) :
    (∏ j ∈ v.es.toFinset, U j) ≤ expW
      (v.es.length*eight P ℓ C₂-c*p.indices.card*(ℓ:ℝ)^(3-2*P.γ)+
        v.es.length*overhead*(L:ℝ)^2) := by
  rw [← v.cost_sum d e,← expW_sum]
  exact Finset.prod_le_prod' fun i h => a i (v.marks ▸ h)

#print axioms Pick.price
#print axioms bonus_sum
#print axioms cost_sum
#print axioms price_product
end Schedule
end FH.P84R
