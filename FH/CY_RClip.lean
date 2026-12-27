/-
A zero extension off the retained clock set for the path integrals.
-/
import FH.CY_QGate
import FH.General_Prior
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

open FH.RiskH.Part FH.RiskH.General
variable {b : FHG.Fld}

def clipped (U : Pot (pmC d J P hor)) : Pot (pmC d J P hor) :=
  {U with val := fun a ω G Y => if ω ∈ chosen d J then U.val a ω G Y else 0}

theorem clip_tot (U : Pot (pmC d J P hor)) (Y : Fld) (ω : HB d J) (G : Finset (MkB d J)) :
    (clipped U).tot Y ω G = if ω ∈ chosen d J then U.tot Y ω G else 0 := by
  by_cases h : ω ∈ chosen d J <;> simp only [Pot.tot,clipped,h,↓reduceIte,tsum_zero]

theorem clip_class (U : Pot (pmC d J P hor)) (h : ω ∈ chosen d J) (Y : Fld)
    (G : Finset (MkB d J)) (T : Finset (Pl d × Fin J)) :
    classValue (clipped U) ω G Y T = classValue U ω G Y T := by
  simp only [classValue,clipped,if_pos h]

theorem Exposed.clipped (he : Exposed P g hor b U Φ) : Exposed P g hor b (clipped U) Φ := by
  intro G Γ hΓ hg w n ev ts hr k hc X hx hh
  have hw : (⟨_,k⟩ : HB d J) ∈ chosen d J :=
    p_simple (G:=G) w ev ts hr.simp.2.injective
  rw [clip_class U hw,he G Γ hΓ hg w n ev ts hr k hc X hx hh]

#print axioms Exposed.clipped
end FH.CY.GT
