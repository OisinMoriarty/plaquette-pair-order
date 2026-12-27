/-
Assembling the path-side through-cell and marker controls from C17 and the primitive mark count.
-/
import FH.CY_QDiff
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

variable {ok : Finset (RC d J) → Finset (MkB d J) → Prop}

structure Estimate (U : Pot (pmC d J P hor)) (Y : Fld)
    (ok : Finset (RC d J) → Finset (MkB d J) → Prop) : Prop where
  account : Accounting U Y
  light : ∀ ω, Light d J (fun X => classValue U ω ∅ Y (projection d J X))
  erase : ∀ G, (∃ X, ok X G) → ∀ ω,
    (U.tot Y ω G).re ≤ (U.tot Y ω ∅).re + (heads G).card/4

variable {D : FH.HI.Local} {b : SBas D} {ε κ : ℝ}

theorem spn_univ {M : PM} {g : ℝ} {F : Fam M g} {G : ML M}
    (h : ∃ X, Spn F X G) : Spn F Finset.univ G := by
  obtain ⟨_,I,hp,hd,he⟩ := h
  exact ⟨I,fun p h => ⟨Finset.subset_univ _,(hp p h).2⟩,hd,he⟩

theorem tor_estimate (hc : c.Ok) (h1 : 1 ≤ R₀) (hU : FH.C.C17 c R₀ i U)
    (hp : PotOkC agB c R₀ i U) (hy : ‖Y₀‖ ≤ c.del R₀ i)
    (hne : ∀ a, (U.sup a).Nonempty) (ha : Accounting U Y₀)
    (hR : 28672*c.C4 ≤ R₀) (b : SBas D) (ε κ g : ℝ) :
    Estimate U Y₀ (Spn (famC (F0B b ε P hor d J κ g))) := by
  refine ⟨ha,fun ω => source_through hc h1 hU hp hy hR ω ∅,?_⟩
  intro G hG ω
  have h4 : 1 ≤ c.C4 := hc.pos.2.2.2.2
  have hs := erase_cost hc h1 hU hp (by linarith) Finset.univ hy ω G
    (spn_univ hG) (fun _ _ => Finset.mem_univ _)
  rw [← FH.PF.CN.tot_on hne,← FH.PF.CN.tot_on hne] at hs
  have h := (Complex.re_le_norm _).trans hs
  rw [Complex.sub_re] at h
  exact (sub_le_iff_le_add'.mp h)

#print axioms tor_estimate
end FH.CY.GT
