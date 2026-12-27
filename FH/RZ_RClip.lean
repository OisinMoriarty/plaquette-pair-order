/-
FH/CY_RClip for the restricted class of exteriors (no free pin at g = 0). The proof is that of the original.
A zero extension off the retained clock set for the path integrals.
-/
import FH.CY_QGate
import FH.Clip_NP_Inset_Inc
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RZ.GT
open FH.CY.GT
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

open FH.RiskH.Part FH.RiskH.NP.Part FH.RiskH.NP.General
variable {b : FHG.Fld}

theorem p_fine {G : Finset (MkB d J)} (α : FH.R6.KT d) {n : ℕ} (ev : Fin n → EvT d) (ts : Fin n → ℝ)
    (h : Function.Injective ts) (hp : g = 0 → ∀ i, (ev i).1.isPin = false) :
    Fine g (FH.PD.hc (unB G) α ev ts) := by
  refine ⟨FH.RiskH.General.p_simple α ev ts h,fun h0 t a he => ?_⟩
  change (t,.inl a) ∈ acs (mkH α (skt (lf ev ts ++ unB G))) at he
  rw [acs_mkH', (skt_pm _).mem_iff, List.mem_append] at he
  obtain ⟨i,hi⟩ := mem_lf.mp (he.resolve_right FH.RiskH.General.no_unB)
  rw [← Sum.inl.inj (Prod.mk.inj hi).2]
  exact hp h0 i

def clipped (g : ℝ) (U : Pot (pmC d J P hor)) : Pot (pmC d J P hor) :=
  {U with val := fun a ω G Y => if ω ∈ chosen g d J then U.val a ω G Y else 0}

theorem clip_tot (U : Pot (pmC d J P hor)) (Y : Fld) (ω : HB d J) (G : Finset (MkB d J)) :
    (clipped g U).tot Y ω G = if ω ∈ chosen g d J then U.tot Y ω G else 0 := by
  by_cases h : ω ∈ chosen g d J <;> simp only [Pot.tot,clipped,h,↓reduceIte,tsum_zero]

theorem clip_class (U : Pot (pmC d J P hor)) (h : ω ∈ chosen g d J) (Y : Fld)
    (G : Finset (MkB d J)) (T : Finset (Pl d × Fin J)) :
    classValue (clipped g U) ω G Y T = classValue U ω G Y T := by
  simp only [classValue,clipped,if_pos h]

theorem exposed_clipped (he : Exposed P g hor b U Φ) : Exposed P g hor b (clipped g U) Φ := by
  intro G Γ hΓ hg w n ev ts hr k hc X hx hh
  have hw : (⟨_,k⟩ : HB d J) ∈ chosen g d J :=
    p_fine (G:=G) w ev ts hr.simp.2.injective hr.pins
  rw [clip_class U hw,he G Γ hΓ hg w n ev ts hr k hc X hx hh]

#print axioms exposed_clipped
end FH.RZ.GT
