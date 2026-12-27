/-
Only ordinary mark-free cells still require identification of the phase potentials.
-/
import FH.CY_QPlan
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6
open FHG (tcells)
open FH.R4 (kap)
variable {d J : ℕ} [NeZero d] [NeZero J]
  {z x y w : Cell} {X Y : Finset Cell} {v : Pl d × Fin J} {T : Finset (Pl d × Fin J)}

variable {f : Finset (Pl d × Fin J) → ℝ} {H : FHG.THist} {Φ : FHG.MPot}

open FHG (V3)
variable {a : V3} {R S : ℝ} {C : Finset (RC d J)}

variable {P : Params} {hor : Bool} {g : ℝ} {c : Cst} {R₀ : ℝ} {i : ℕ}
  {U : Pot (pmC d J P hor)} {ω : HB d J} {G : Finset (MkB d J)} {Y₀ : Fld}

open FH.RiskH.Prim
variable {Γ : FHG.Graph}
attribute [local irreducible] FHG.cps

open FH.RiskH.Wire FH.RiskH.Charts
open FH.PD (hc)
variable {ok : Finset (RC d J) → Finset (MkB d J) → Prop} {b : FHG.Fld}

def Exposed (P : Params) (g : ℝ) (hor : Bool) (b : FHG.Fld) (U : Pot (pmC d J P hor))
    (Φ : FHG.MPot) :=
  ∀ (G : Finset (MkB d J)) (Γ : FHG.Graph), FHG.GraphOkT d J Γ → Fits G Γ →
  ∀ w n (ev : Fin n → EvT d) ts, Regular g G ev ts →
  ∀ k : Can J (hc (unB G) w ev ts), cls J (hc (unB G) w ev ts) →
  ∀ X, OpenCell d J X → Disjoint (hit (FHG.liftM d J Γ.marks)) X →
    classValue U ⟨_,k⟩ ∅ (FH.W.cx b) (projection d J X) =
      Φ X (trial d J w Γ ts ev).lift (FHG.liftM d J Γ.marks)

def Thin (d J : ℕ) (Φ : FHG.MPot) := ∀ h m, Light d J (fun X => Φ X h m)

theorem Estimate.price (h : Estimate U (FH.W.cx b) ok) (ht : Thin d J Φ)
    (he : Exposed P g hor b U Φ) : Price P g hor b U Φ ok := by
  intro G l ho hD hl w n ev ts hr k hC
  let u : HB d J := ⟨_,k⟩
  let H := trial d J w (tour l) ts ev
  have H₀ := tour_ok hD hl
  have h₁ := h.erase G ho u
  have h₂ := graph_charge (h.light u) (ht H.lift (FHG.liftM d J (tour l).marks))
    H₀.noiso (he G (tour l) H₀.toGraphOkT (tour_fits hl) w n ev ts hr k hC)
  unfold Coins at h₂
  rw [h.account.cover] at h₂
  have hc : ((tour l).E:ℝ) ≤ (heads G).card := by
    exact_mod_cast (show (tour l).E ≤ (heads G).card from hl.count)
  have hp : energy Φ H = ∑' X, kap d J (tcells d J) X *
      Φ X H.lift (FHG.liftM d J (tour l).marks) := phi_series Φ H
  rw [← hp] at h₂
  change (U.tot (FH.W.cx b) u G).re ≤ (heads G).card/2 + energy Φ H
  linarith [(abs_le.mp h₂).2]

omit [NeZero d] [NeZero J] in
theorem empty_valid (d J : ℕ) : FHG.GraphOkT d J .empty := by
  constructor <;> intro i <;> exact Fin.elim0 i

theorem Estimate.no_edges (h : Estimate U (FH.W.cx b) ok) (ht : Thin d J Φ)
    (he : Exposed P g hor b U Φ) : NoEdges P hor g b U Φ := by
  intro w n ev ts hr k hC
  let u : HB d J := ⟨_,k⟩
  let H := trial d J w .empty ts ev
  have a := he ∅ .empty (empty_valid d J) fits_empty w n ev ts hr
  simp only [unB,Finset.toList_empty,List.filterMap_nil] at a
  have hh : FHGR.U.NoIso .empty := by intro i;exact Fin.elim0 i
  have h₂ := graph_charge (h.light u) (ht H.lift (FHG.liftM d J FHG.Graph.empty.marks))
    hh (a k hC)
  unfold Coins at h₂
  rw [h.account.cover] at h₂
  have hp : energy Φ H = ∑' X, kap d J (tcells d J) X *
      Φ X H.lift (FHG.liftM d J FHG.Graph.empty.marks) := phi_series Φ H
  rw [← hp] at h₂
  have h₀ : FHG.Graph.empty.E = 0 := rfl
  rw [h₀,Nat.cast_zero,zero_div] at h₂
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h₂)

#print axioms Estimate.price
#print axioms Estimate.no_edges
end FH.CY.GT
