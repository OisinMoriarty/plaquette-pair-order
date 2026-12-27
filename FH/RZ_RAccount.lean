/-
FH/CY_RAccount for the restricted class of exteriors (no free pin at g = 0). The proof is that of the original.
Regrouping and seven-cell bounds under the retained-clock estimates.
-/
import FH.RZ_RClip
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

theorem clip_account
    (hc : c.Ok) (h1 : 1 ≤ R₀) (hU : FH.C.C17 c R₀ i (pot (chosen g d J) U))
    (hp : PotOkC A c R₀ i (pot (chosen g d J) U)) (hy : ‖Y₀‖ ≤ c.del R₀ i)
    (hne : ∀ a, (U.sup a).Nonempty)
    (hs : ∀ a, Tight d J (hul (d:=d) (J:=J) (U.sup a))) :
    Accounting (clipped g U) Y₀ := by
  refine ⟨hs,?_⟩
  intro ω G
  by_cases h : ω ∈ chosen g d J
  · simp only [clipped,if_pos h]
    exact FH.PF.CN.val_sum hc h1 hU hp hne hy ⟨ω,h⟩ G
  simp only [clipped,if_neg h,norm_zero,summable_zero]

theorem clip_guard
    (hc : c.Ok) (h1 : 1 ≤ R₀) (hU : FH.C.C17 c R₀ i (pot (chosen g d J) U))
    (hp : PotOkC A c R₀ i (pot (chosen g d J) U)) (hy : ‖Y₀‖ ≤ c.del R₀ i)
    (v : Pl d × Fin J) (ω : HB d J) (G : Finset (MkB d J)) :
    ∃ b : (clipped g U).ι → ℝ, (∀ a, 0 ≤ b a) ∧ Summable b ∧
      (∀ a, v ∈ hul (d:=d) (J:=J) ((clipped g U).sup a) → ‖(clipped g U).val a ω G Y₀‖ ≤ b a) ∧
      ∑' a, b a ≤ 7 * (c.C4 / R₀ * 2) := by
  obtain ⟨b,b0,b1,b2,b3⟩ := FH.R6.maj hc h1 hU (fun a => (hp a).1) (starCells v)
    (fun _ => 1) (fun _ => zero_le_one)
  refine ⟨b,b0,b2,?_,b3.trans ?_⟩
  · intro a ha
    by_cases h : ω ∈ chosen g d J
    · obtain ⟨h₃,h₄⟩ := b1 a (meet_star ha)
      rw [h₄,one_mul]
      simp only [clipped,if_pos h]
      exact FH.R6.toR h₃ (hy.trans (FH.R6.del_mon hc h1 (hp a).1)) ⟨ω,h⟩ G
    simp only [clipped,if_neg h,norm_zero]
    exact b0 a
  simp only [one_mul]
  refine (mul_le_mul_of_nonneg_left (FH.R6.CN.Sj_small hc h1 i) (Nat.cast_nonneg _)).trans ?_
  have h4 : 1 ≤ c.C4 := hc.pos.2.2.2.2
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast star_size v) (by positivity)

#print axioms clip_guard
end FH.RZ.GT
