/-
FH/CY_RTransfer for the restricted class of exteriors (no free pin at g = 0). The proof is that of the original.
All null-set extensions are discarded before invoking the retained-clock identities.
-/
import FH.RZ_RMeas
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

variable {A : Finset (RC d J) → chosen g d J → chosen g d J → Prop}

variable {D : FH.HI.Local} {B : SBas D} {ε κ : ℝ}

variable {mG : MeasurableSpace (Finset (MkB d J))} {K : CbB d J → chosen g d J → ℕ}
  {ok : Finset (RC d J) → Finset (MkB d J) → Prop} {C₅ : ℝ}
  {ρ₀ ρ₁ Ct ct Λ : ℝ} {rk : FHG.RankRule}


open FH.RiskH.Wire FH.RiskH.Charts
variable {Z : ℝ≥0∞}
local notation "𝓜" => pmC d J P hor

theorem clip_ae (P : Params) (hor : Bool) (g : ℝ)
    (U : Pot (pmC d J P hor)) (b : FHG.Fld) (G : Finset (MkB d J)) :
    ∀ᵐ ω ∂muB P J g G, expr P hor b U ω G = expr P hor b (clipped g U) ω G := by
  filter_upwards [(show ∀ᵐ ω ∂muB P J g G, ω ∈ chosen g d J from (cover g d J P hor).mu G)]
    with ω h
  rw [expr,expr,clip_tot,if_pos h]

theorem unclip (h : FH.HY.Maj 𝓜 ok g (expr P hor b (clipped g U)) Z ρ₀ ρ₁ Ct ct) :
    FH.HY.Maj 𝓜 ok g (expr P hor b U) Z ρ₀ ρ₁ Ct ct := by
  intro G hg n x r p d m a
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (h G hg n x r p d m a)
  filter_upwards [clip_ae P hor g U b G] with ω hw
  exact congrArg (fun z : ℂ => ‖z‖ₑ * _) hw

theorem keep_major {M : PM} {S : Set M.Hist} {E : M.Ext → Prop} (he : Cover M g S E)
    {ok : Finset M.Cell → ML M → Prop} {U : Pot M} (y : Fld)
    (h : FH.HY.Maj M ok g (fun ω G => M.w y ω * Complex.exp (U.tot y ω G)) Z ρ₀ ρ₁ Ct ct) :
    FH.HY.Maj (keep M S) ok g
      (fun ω G => (keep M S).w y ω * Complex.exp ((pot S U).tot y ω G)) Z ρ₀ ρ₁ Ct ct := by
  intro G hg n x r p hd m a
  refine le_trans ?_ (h G hg n x r p hd m a)
  exact (lint_val he.ms (he.mu G) (fun ω =>
    ‖M.w y ω * Complex.exp (U.tot y ω G)‖ₑ * ∏ i, ∫⁻ s, FHG.er (M.fail g s ω G)
      ∂M.trLaw (x i) (r i) (M.nT g (r i)))).le

theorem ambient_free (hd : 2 ≤ d) (hg : 0 ≤ g) (s : SmallField b) (hh : b.hor = hor)
    (hm : DataMeas P hor b (clipped g U)) (ho : NoEdges P hor g b (clipped g U) Φ) :
    (∫⁻ ω, ‖expr P hor b U ω ∅‖ₑ ∂muB P J g ∅) = FHG.Zper P g b Φ d J := by
  refine Eq.trans (lintegral_congr_ae ?_) (free_regular hd hg s.1 (hm ∅) (ho.bare hh s.1))
  exact (clip_ae P hor g U b ∅).mono fun _ e => congrArg ENorm.enorm e

#print axioms unclip
#print axioms keep_major
#print axioms ambient_free
end FH.RZ.GT
