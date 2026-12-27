/-
For a separated color class the three coordinate families of end planes leave only O(m³·w/s) sites at risk of a cut at side w. This is uniform in the common prism dimensions and phase.
-/
import FH.DT_Avoid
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

namespace Oct
open Classical
open Partition
variable {m i j k n a : ℕ} {u v : Spot} {p r : Pad} {G : Pad → Prop} {σ C : ℝ}

open Net
variable {M L : ℕ} [NeZero M] [NeZero L] {w x y : ZMod M} {r d : ℕ}
variable {l : ℤ} {s t f : ℝ}

variable [NeZero m] {q : Prism i} {c : Colors i}

theorem count_bad {E F H : Finset ℝ} (e : (m:ℝ) ∈ E) (f : (m:ℝ) ∈ F) (h : (m:ℝ) ∈ H) (j : ℕ) :
    (bad m j (clean E F H)).card ≤
      (E.card+F.card+H.card) * (3*2^j) * m^2 := by
  let U := Finset.range m
  let X := near m (2^j) E
  let Y := near m (2^j) F
  let T := near m (2^j) H
  have sub : bad m j (clean E F H) ⊆
      (X ×ˢ (U ×ˢ U)) ∪ (U ×ˢ (Y ×ˢ U)) ∪ (U ×ˢ (U ×ˢ T)) := by
    intro u hu
    have a : u ∈ U ×ˢ (U ×ˢ U) := (Finset.mem_filter.1 hu).1
    simp only [Finset.mem_union,Finset.mem_product] at a ⊢
    rcases bad_near e f h hu with b|b|b
    · exact Or.inl (Or.inl ⟨b,a.2⟩)
    · exact Or.inl (Or.inr ⟨a.1,b,a.2.2⟩)
    · exact Or.inr ⟨a.1,a.2.1,b⟩
  refine le_trans (Finset.card_le_card sub) ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_))
  simp only [Finset.card_product,U,Finset.card_range]
  have w : 1 ≤ 2^j := Nat.one_le_pow _ _ (by decide)
  have a := near_bound m E w
  have b := near_bound m F w
  have d := near_bound m H w
  unfold X Y T
  refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ a)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ b))) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ d))) ?_
  exact le_of_eq (by ring)

theorem sparse_of_planes {E F H : Finset ℝ} (e : (m:ℝ) ∈ E) (f : (m:ℝ) ∈ F)
    (h : (m:ℝ) ∈ H) (u : E.card*2^i ≤ 25*m) (v : F.card*2^i ≤ 25*m)
    (w : H.card*2^i ≤ 25*m) : Sparse m i (clean E F H) 225 := by
  intro j _ _
  have p : ((E.card:ℝ)+F.card+H.card) * 2^i ≤ 75*m := by
    have : (E.card + F.card + H.card) * 2^i ≤ 75*m := by rw [add_mul,add_mul]; omega
    exact_mod_cast this
  have a := count_bad e f h j
  refine le_trans (b:=((E.card:ℝ)+F.card+H.card) * (3*2^j) * (m:ℝ)^2) (by exact_mod_cast a) ?_
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have t := mul_le_mul_of_nonneg_right p (show 0 ≤ (3*2^j:ℝ) * (m:ℝ)^2 by positivity)
  linarith only [t]

def widthX (q : Prism i) := q.1.1.2.val
def widthY (q : Prism i) := q.1.2.2.val
def widthT (q : Prism i) := q.2.val
theorem dimX (q : Prism i) : widthX q ≤ 4*2^i := Nat.le_of_lt_succ q.1.1.2.isLt
theorem dimY (q : Prism i) : widthY q ≤ 4*2^i := Nat.le_of_lt_succ q.1.2.2.isLt
theorem dimT (q : Prism i) : widthT q ≤ 4*2^i := Nat.le_of_lt_succ q.2.isLt

def stable (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (q : Prism i) (c : Colors i) :=
  clean (planes m m i 0 1 (widthX q) c.1.1) (planes m m i 0 1 (widthY q) c.1.2)
    (planes m L i t (dt m L) (widthT q) c.2)

theorem stable_sparse (hi : i ≤ Nat.log 2 m) (u : Frame m L i t (dt m L)) (q : Prism i) (c : Colors i) :
    Sparse m i (stable m L t q c) 225 := by
  have a := spatial_frame hi
  exact sparse_of_planes (Finset.mem_insert_self ..) (Finset.mem_insert_self ..)
    (Finset.mem_insert_self ..) (planes_card a _ _) (planes_card a _ _) (planes_card u _ _)

end Oct
end FH.DT
#print axioms FH.DT.Oct.stable_sparse

