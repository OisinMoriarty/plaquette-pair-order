/-
FH/CY_RThrough for the restricted class of exteriors (no free pin at g = 0). The proof is that of the original.
Clipped through-cell estimate and exact marker charge.
-/
import FH.RZ_RAccount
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

theorem clip_through
    (hc : c.Ok) (h1 : 1 ≤ R₀) (hU : FH.C.C17 c R₀ i (pot (chosen g d J) U))
    (hp : PotOkC A c R₀ i (pot (chosen g d J) U)) (hy : ‖Y₀‖ ≤ c.del R₀ i)
    (hR : 28672*c.C4 ≤ R₀) (ω : HB d J) (G : Finset (MkB d J))
    (z : Cell) (D : Finset (Finset Cell)) (hz : ∀ X ∈ D, z ∈ X)
    (ho : ∀ X ∈ D, OpenCell d J X) :
    ∑ X ∈ D, |classValue (clipped g U) ω G Y₀ (projection d J X)| ≤ 1/2048 := by
  obtain ⟨b,hb,hs,he,hb'⟩ := clip_guard hc h1 hU hp hy (reduceCell d J z) ω G
  have hD : ∀ T ∈ D.image (projection d J), reduceCell d J z ∈ T := by
    intro T ht
    obtain ⟨X,hx,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image_of_mem _ (hz _ hx)
  have ht := class_sum_bound _ hD b hb hs he
  rw [Finset.sum_image] at ht
  · refine ht.trans (hb'.trans ?_)
    have r : 0 < R₀ := by linarith
    field_simp
    linarith
  exact fun X hX Y hY e => (ho X hX).tiny.unique (ho Y hY).tiny (hz _ hX) (hz _ hY) e


open FH.R6.CN
variable {D : FH.HI.Local} {B : SBas D} {ε κ : ℝ}

theorem clip_cost
    (hc : c.Ok) (h1 : 1 ≤ R₀) (hU : FH.C.C17 c R₀ i (pot (chosen g d J) U))
    (hp : PotOkC A c R₀ i (pot (chosen g d J) U)) (hy : ‖Y₀‖ ≤ c.del R₀ i)
    (refl : ∀ X w, A X w w)
    (hne : ∀ a, (U.sup a).Nonempty) (h4 : 160 * c.C4 ≤ R₀)
    (G : Finset (MkB d J))
    (hs : Spn (famC (F0B B ε P hor d J κ g)) Finset.univ G)
    (ω : HB d J) :
    ‖(clipped g U).tot Y₀ ω G - (clipped g U).tot Y₀ ω ∅‖ ≤ (pmC d J P hor).kE G / (4:ℝ) := by
  rw [clip_tot,clip_tot]
  by_cases h : ω ∈ chosen g d J
  case neg => rw [if_neg h,if_neg h,sub_zero,norm_zero];positivity
  rw [if_pos h,if_pos h]
  let ν : chosen g d J := ⟨ω,h⟩
  letI : DecidableEq (model g d J P hor).Cell := inferInstanceAs (DecidableEq (RC d J))
  let U₀ := pot (M:=pmC d J P hor) (chosen g d J) U
  change ‖U₀.tot Y₀ ν G - U₀.tot Y₀ ν ∅‖ ≤ _
  have ne : ∀ a, (U₀.sup a).Nonempty := hne
  rw [FH.PF.CN.tot_on ne,FH.PF.CN.tot_on ne,on_erase hc h1 hU hp refl _ hy ν G
    (fun _ _ => Finset.mem_univ _),sub_right_comm,sub_self,zero_sub,norm_neg]
  have hh : ((G.image MkB.cell).card : ℝ) ≤ 20 * (pmC d J P hor).kE G := by
    exact_mod_cast spn_card hs
  have r : 0 < R₀ := by linarith
  have h4' : 1 ≤ c.C4 := hc.pos.2.2.2.2
  have ha : 20 * (c.C4 / R₀ * 2) ≤ 1 / (4:ℝ) := by field_simp; linarith
  let Z : Finset (RC d J) := G.image MkB.cell
  refine (on_small hc h1 hU hp Z hy ν ∅).trans ?_
  calc
    _ ≤ 20 * (pmC d J P hor).kE G * (c.C4 / R₀ * 2) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = ((pmC d J P hor).kE G : ℝ) * (20 * (c.C4 / R₀ * 2)) := by ring
    _ ≤ ((pmC d J P hor).kE G : ℝ) * (1 / 4) := by gcongr
    _ = _ := by ring


#print axioms clip_cost
end FH.RZ.GT
