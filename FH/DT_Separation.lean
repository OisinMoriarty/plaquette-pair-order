/-
The lattice classes are separated across both seams. Explicit counts for all side lengths.
-/
import FH.DT_Color
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Net
open Classical
open Mesh
variable {m L : ℕ} [NeZero m] [NeZero L] {t u : ℝ} {P : Params} {h : THist} {i k s : ℕ}

variable {j a b : ℕ} {o x : ℤ} {z : Site} {hm : 0 < m} {f : Face}

variable {N : ℕ} {y : Site} {U : ℕ → ℝ}

open Squares
variable {Φ : ℕ → History → ℝ} {w : V3_D} {A' C V C₃ : ℝ}

variable {α β : Type} {C' D E : ℝ}

def apart (i : ℕ) (x y : ZMod m) : Prop :=
  (x.val + 4*2^i < y.val ∧ y.val + 4*2^i < x.val+m) ∨
  (y.val + 4*2^i < x.val ∧ x.val + 4*2^i < y.val+m)
theorem ink_apart {x y : ZMod m} (c : ink i x = ink i y) : x = y ∨ apart i x y := by
  rcases lt_trichotomy x.val y.val with h|h|h
  · exact Or.inr (Or.inl (ink_gap c h))
  · exact Or.inl (ZMod.val_injective m h)
  · exact Or.inr (Or.inr (ink_gap c.symm h))

abbrev boxRoots (m L i : ℕ) [NeZero m] [NeZero L] (c : Colors i) : Finset (Grid m L) :=
  segment (color i) c
abbrev flatRoots (m L i : ℕ) [NeZero m] [NeZero L] (c : Hues i) : Finset (Grid m L) :=
  segment (hue i) c

theorem separated {c : Colors i} {x y : Grid m L} (hx : x ∈ boxRoots m L i c)
    (hy : y ∈ boxRoots m L i c) (ne : x ≠ y) :
    apart i x.1.1 y.1.1 ∨ apart i x.1.2 y.1.2 ∨ apart i x.2 y.2 := by
  have e := (Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm
  simp only [color,Prod.mk.injEq] at e
  rcases ink_apart e.1.1 with a|a
  · rcases ink_apart e.1.2 with b|b
    · exact Or.inr (Or.inr ((ink_apart e.2).resolve_left fun h => ne (Prod.ext (Prod.ext a b) h)))
    · exact Or.inr (Or.inl b)
  · exact Or.inl a

theorem separated2 {c : Hues i} {x y : Grid m L} (hx : x ∈ flatRoots m L i c)
    (hy : y ∈ flatRoots m L i c) (he : x.2 = y.2) (ne : x ≠ y) :
    apart i x.1.1 y.1.1 ∨ apart i x.1.2 y.1.2 := by
  have e := (Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm
  simp only [hue,Prod.mk.injEq] at e
  rcases ink_apart e.1 with a|a
  · exact Or.inr ((ink_apart e.2).resolve_left fun h => ne (Prod.ext (Prod.ext a h) he))
  · exact Or.inl a

theorem count_roots (c : Colors i) :
    (boxRoots m L i c).card ≤ (m/2^i+1)^2 * (L/2^i+1) := by
  let f := fun z : Grid m L => ((number i z.1.1,number i z.1.2),number i z.2)
  have h : Set.InjOn f (boxRoots m L i c) := by
    intro x hx y hy eq
    have e := (Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm
    simp only [color,f,Prod.mk.injEq] at e eq
    exact Prod.ext (Prod.ext (ink_inj e.1.1 eq.1.1) (ink_inj e.1.2 eq.1.2)) (ink_inj e.2 eq.2)
  rw [← Finset.card_image_of_injOn h]
  refine (Finset.card_le_univ _).trans_eq ?_
  simp [sq]

theorem count_flats (c : Hues i) :
    (flatRoots m L i c).card ≤ (m/2^i+1)^2 * L := by
  let f := fun z : Grid m L => ((number i z.1.1,number i z.1.2),z.2)
  have h : Set.InjOn f (flatRoots m L i c) := by
    intro x hx y hy eq
    have e := (Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm
    simp only [hue,f,Prod.mk.injEq] at e eq
    exact Prod.ext (Prod.ext (ink_inj e.1 eq.1.1) (ink_inj e.2 eq.1.2)) eq.2
  rw [← Finset.card_image_of_injOn h]
  refine (Finset.card_le_univ _).trans_eq ?_
  simp [sq,ZMod.card]
end Net
end FH.DT
#print axioms FH.DT.Net.separated
#print axioms FH.DT.Net.count_roots
#print axioms FH.DT.Net.count_flats

