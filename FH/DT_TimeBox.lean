/-
A temporal cut of an arbitrary box. The two subboxes keep the same word space and lateral rim, with an explicit boundary cost valid down to zero duration.
-/
import FH.DT_TimedSplit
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

namespace Temporal
open Classical FH.F4 FH.BR Transfer
variable {Q : Box} {a b c s t r : ℝ} {G H : Integrand} {P : Params} {Φ : FHG.MPot}
variable {L L₁ L₂ : List Ev} {u v w : Word} {π l l' : List Timed}


def slab (Q : Box) (a b : ℝ) (h : a < b) : Box :=
  {Q with t0 := a, len := b-a, hlen := sub_pos.2 h}

@[simp] theorem slab_end (Q : Box) (a b : ℝ) (h : a < b) : (slab Q a b h).t1 = b := by
  simp [slab,Box.t1]

abbrev Interior (Q : Box) (s : ℝ) := Q.t0 < s ∧ s < Q.t1
def first (Q : Box) (hs : Interior Q s) := slab Q Q.t0 s hs.1
def last (Q : Box) (hs : Interior Q s) := slab Q s Q.t1 hs.2

@[simp] theorem first_end (hs : Interior Q s) : (first Q hs).t1 = s := slab_end ..
@[simp] theorem last_end (hs : Interior Q s) : (last Q hs).t1 = Q.t1 := slab_end ..

def pieces (hs : Interior Q s) (k : Bool) := if k then first Q hs else last Q hs

theorem divide (hs : Interior Q s) : Dv Finset.univ (pieces hs) Q {s} := by
  have h0 := hs.1
  have h1 := hs.2
  constructor
  · intro k _
    cases k
    · exact ⟨Finset.Subset.refl _,h0.le,(last_end hs).le⟩
    · exact ⟨Finset.Subset.refl _,le_rfl,(first_end hs).trans_le h1.le⟩
  · intro x hx t ht hu ha
    rcases lt_or_gt_of_ne (show t ≠ s from ha) with h|h
    · exact ⟨true,Finset.mem_univ _,hx,ht,h.trans_eq (first_end hs).symm⟩
    · exact ⟨false,Finset.mem_univ _,hx,h,hu.trans_eq (last_end hs).symm⟩
  · intro k _ j _ x t _ p _ q
    cases k <;> cases j
    · rfl
    · exact False.elim ((show s < t from p.1).not_ge (q.2.le.trans (first_end hs).le))
    · exact False.elim ((show s < t from q.1).not_ge (p.2.le.trans (first_end hs).le))
    · rfl
  · rw [Fintype.sum_bool]
    simp [pieces,Box.vol,first,last,slab,Box.t1]
    ring
  · exact Set.finite_singleton _

def cost (hs : Interior Q s) (ε : ℝ) : ℝ :=
  2 * (((bdC (first Q hs)).card : ℝ) + (bdC (last Q hs)).card) * ε

theorem area {d : ℝ} (h : 1 ≤ d) (a : (Q.L1:ℝ) ≤ d) (b : (Q.L2:ℝ) ≤ d) (c : Q.len ≤ d) :
    ((bdC Q).card:ℝ) ≤ 15*d^2 := by
  have h1 := Finset.card_union_le (ring Q ×ˢ Finset.Icc ⌊Q.t0⌋ ⌊Q.t1⌋)
    (Q.sites ×ˢ ({⌊Q.t0⌋, ⌊Q.t1⌋, ⌈Q.t1⌉ - 1} : Finset ℤ))
  rw [Finset.card_product, Finset.card_product, Int.card_Icc] at h1
  have h2 : ({⌊Q.t0⌋, ⌊Q.t1⌋, ⌈Q.t1⌉ - 1} : Finset ℤ).card ≤ 3 := Finset.card_le_three
  have h3 : (Q.sites.card : ℝ) ≤ d*d := by simp only [show (Q.sites.card:ℝ) = Q.L1 * Q.L2 by simp [Box.sites]]; gcongr
  have h4 : ((ring Q).card:ℝ) ≤ 4*d := by
    have x : ((ring Q).card:ℝ) ≤ 2 * ((Q.L1:ℝ) + Q.L2) := by exact_mod_cast ring_card Q
    linarith
  have h5 : ((⌊Q.t1⌋ + 1 - ⌊Q.t0⌋).toNat:ℝ) ≤ 3*d := by
    rw [← Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg]
    · push_cast
      have e := Int.floor_le Q.t1
      have f := Int.lt_floor_add_one Q.t0
      unfold Box.t1 at e ⊢
      linarith
    · have := Int.floor_mono (show Q.t0 ≤ Q.t1 from le_add_of_nonneg_right Q.hlen.le)
      omega
  have h6 : (({⌊Q.t0⌋, ⌊Q.t1⌋, ⌈Q.t1⌉ - 1} : Finset ℤ).card : ℝ) ≤ 3 := by exact_mod_cast h2
  have h7 : ((bdC Q).card:ℝ) ≤ _ := Nat.cast_le.2 h1
  push_cast at h7
  have p : 0 ≤ d := by linarith
  refine h7.trans (le_trans (b:=4*d*(3*d)+d*d*3) ?_ ?_)
  · gcongr
  · exact le_of_eq (by ring)

theorem cost_le (hs : Interior Q s) {ε d : ℝ} (hε : 0 ≤ ε)
    (h : 1 ≤ d) (a : (Q.L1:ℝ) ≤ d) (b : (Q.L2:ℝ) ≤ d) (c : Q.len ≤ d) :
    cost hs ε ≤ 60 * d^2 * ε := by
  have g := hs.1
  have k := hs.2
  unfold Box.t1 at k
  have x := area (Q:=first Q hs) h a b (by change s-Q.t0 ≤ d; linarith)
  have y := area (Q:=last Q hs) h a b (by change Q.t0+Q.len-s ≤ d; linarith)
  exact mul_le_mul_of_nonneg_right (by linarith) hε

end Temporal
end FH.DT
#print axioms FH.DT.Temporal.divide
#print axioms FH.DT.Temporal.cost_le

