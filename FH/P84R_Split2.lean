/-
The one remaining inequality for a terminal state concerns the bare torus
integral: it is bounded by the product of the free slab weights and of the
largest unrestricted cell integrals of the marked slabs, with a loss
C₃ L^2 for each marked slab. All prices are settled here.
-/
import FH.P84R_Loss
import FH.P84R_Receive
import FH.P84R_Prepare
import FH.P84R_Chosen
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FHG (ZT Fld)
variable {q : World} {b : ℕ} {δ Cp C₂ C₃ c μ₀ : ℝ}

/-- The largest cell integral of marked slab j over unrestricted walls, with
the premium of its paid flags removed. -/
def Stage.block {ℓ : ℕ} (a : Stage q) (p : Pick q.P q.L q.J ℓ q.ρ a.R) (δ : ℝ)
    (G : FHG.Graph) (j : ℕ) : ℝ≥0∞ :=
  ⨆ lam : {lam : Record // FHG.Unrestr (p.board δ j).slab lam},
    expW (-(dispensed (a.packet p δ j))) *
      q.cell (p.board δ j).slab lam.1 G (a.packet p δ j)

/-- Spatial and temporal factorization at one terminal state. Neither flag
premiums nor local estimates occur in it. -/
structure Stage.Splits {ℓ : ℕ} (a : Stage q) (p : Pick q.P q.L q.J ℓ q.ρ a.R) (δ : ℝ)
    (v : Schedule p δ) (C₃ : ℝ) (G : FHG.Graph) : Prop where
  charge : ∀ i, q.Λ ≤ (G.edge i).charge
  valid : ∀ Q, FHG.Anchor.Inner q.L q.J Q → FHGR.U.GraphOk Q G
  bound : expW (-(q.Λ*a.G.E)) *
      ZT q.P 0 Fld.zero q.Φ q.L q.J a.G (P84T.probes a.A a.N q.P ⊤ (a.Fl++a.R)) ≤
    expW (C₃*v.es.length*(q.L:ℝ)^2 + (v.free.map q.free).sum) *
      ∏ j ∈ p.marks δ, a.block p δ G j

theorem Stage.raw_of_split [FHGR.U.Item3] (a : Stage q)
    {p : Pick q.P q.L q.J (FHGR.ellOf b q.L) q.ρ a.R} (v : Schedule p δ) {G : FHG.Graph}
    (t : a.state.Terminal) (hb : 0 < b) (d : 0 < δ) (e : δ < 1) (s : Scales q)
    (r : Rates q (FHGR.ellOf b q.L) C₂ c μ₀) (l : 256*(q.P.K:ℝ) ≤ q.ρ)
    (σ : 0 ≤ q.P.σ) (h₃ : 0 ≤ C₃)
    (h : a.Splits p δ v C₃ G) :
    a.amount ≤ v.upper q.free C₂ c (3*(edgeCost b+C₃+|boardCost q.P.τ μ₀ b|)) := by
  have situ := a.state.situated p t.1 δ
  have len : (p.marks δ).card = v.es.length := by
    rw [← v.marks,List.toFinset_card_of_nodup v.path.distinct]
  have lost := situ.lost_le hb s (by linarith [r.scale])
  rw [len] at lost
  have cells : ∀ j ∈ p.marks δ, expW (dispensed (a.packet p δ j)) * a.block p δ G j ≤
      expW (p.cost C₂ c (boardCost q.P.τ μ₀ b) j) := by
    intro j hj
    unfold Stage.block
    rw [ENNReal.mul_iSup]
    refine iSup_le fun lam => ?_
    rw [← mul_assoc,expW_add,add_neg_cancel,expW_zero,one_mul]
    have f := situ.families s l d e j
    exact p.price hb r (p.grid.marked_lt hj) d e h.valid h.charge l _ f.strip
      (fun i hi => f.cube i hi) lam.1 lam.2
  have prod := v.price_product d e c C₂ (boardCost q.P.τ μ₀ b)
    (fun j => expW (dispensed (a.packet p δ j)) * a.block p δ G j) cells
  rw [v.marks,Finset.prod_mul_distrib,expW_sum] at prod
  rw [a.expressed,a.price_identity p t δ]
  have split : -(q.Λ*a.G.E) + premium (p.lost δ (a.state.batch p δ)) +
      ∑ j ∈ p.marks δ, dispensed (a.packet p δ j) =
      (premium (p.lost δ (a.state.batch p δ)) + ∑ j ∈ p.marks δ, dispensed (a.packet p δ j)) +
        -(q.Λ*a.G.E) := by ring
  rw [split,← expW_add,mul_assoc]
  refine (mul_le_mul_left' h.bound _).trans ?_
  rw [← expW_add,← expW_add]
  calc
    _ = expW (premium (p.lost δ (a.state.batch p δ))) *
          expW (C₃*v.es.length*(q.L:ℝ)^2) * expW (v.free.map q.free).sum *
        (expW (∑ j ∈ p.marks δ, dispensed (a.packet p δ j)) *
          ∏ j ∈ p.marks δ, a.block p δ G j) := by ring
    _ ≤ expW (v.es.length*(edgeCost b*(q.L:ℝ)^2)) *
          expW (C₃*v.es.length*(q.L:ℝ)^2) * expW (v.free.map q.free).sum *
          expW (v.es.length*eight q.P ((FHGR.ellOf b q.L:ℕ):ℝ) C₂-
            c*p.indices.card*((FHGR.ellOf b q.L:ℕ):ℝ)^(3-2*q.P.γ)+
            v.es.length*boardCost q.P.τ μ₀ b*(q.L:ℝ)^2) :=
      mul_le_mul' (mul_le_mul_right' (mul_le_mul_right' (expW_le lost) _) _) prod
    _ ≤ _ := by
      rw [expW_add,expW_add,expW_add]
      refine expW_le ?_
      have few : (v.es.length:ℝ) ≤ 3*a.R.length := by exact_mod_cast v.few
      have L1 : 1 ≤ (q.L:ℝ) := by exact_mod_cast (by have := p.grid.Lpos;omega : 1 ≤ q.L)
      have two : (q.L:ℝ)^2 ≤ surface q.L q.P.σ := by
        unfold surface
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_le L1 (by linarith)
      have sum0 : 0 ≤ edgeCost b+C₃+|boardCost q.P.τ μ₀ b| := by
        linarith [edgeCost_nonneg b,abs_nonneg (boardCost q.P.τ μ₀ b)]
      have big : v.es.length*(edgeCost b+C₃+|boardCost q.P.τ μ₀ b|)*(q.L:ℝ)^2 ≤
          3*(edgeCost b+C₃+|boardCost q.P.τ μ₀ b|)*a.R.length*surface q.L q.P.σ := by
        calc
          _ ≤ (3*a.R.length)*(edgeCost b+C₃+|boardCost q.P.τ μ₀ b|)*surface q.L q.P.σ := by
            gcongr
          _ = _ := by ring
      have up : v.es.length*boardCost q.P.τ μ₀ b*(q.L:ℝ)^2 ≤
          v.es.length*(|boardCost q.P.τ μ₀ b|)*(q.L:ℝ)^2 := by
        gcongr
        exact le_abs_self _
      unfold gross
      linarith

#print axioms Stage.raw_of_split
end FH.P84R
