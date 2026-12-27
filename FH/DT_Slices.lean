/-
One-dimensional estimates for the number of samples and cutting planes. All constants are uniform down to the last scale.
-/
import FH.DT_Window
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

variable {c : Ink i} {H : Finset ℝ} {A W : ℕ} {z : ℝ}

def portion (m : ℕ) (s : ℝ) (r : ℕ) :=
  (Finset.range m).filter fun j : ℕ => s ≤ j ∧ (j:ℝ) < s+r

theorem portion_card (m : ℕ) (s : ℝ) (r : ℕ) : (portion m s r).card ≤ r+1 := by
  have p : portion m s r ⊆ Finset.Icc ⌊s⌋₊ (⌊s⌋₊+r) := by
    intro j hj
    obtain ⟨a,b⟩ := (Finset.mem_filter.1 hj).2
    refine Finset.mem_Icc.2 ⟨by simpa using Nat.floor_mono a,?_⟩
    have v : (j:ℝ) < ⌊s⌋₊ + (r:ℝ) + 1 := by linarith [Nat.lt_floor_add_one s]
    have : j < ⌊s⌋₊ + r + 1 := by exact_mod_cast v
    omega
  refine le_trans (Finset.card_le_card p) ?_
  rw [Nat.card_Icc]
  omega

def points (m : ℕ) (t f : ℝ) (x : ZMod M) (r : ℕ) :=
  (Finset.range m).filter fun j : ℕ => hits x (indexA M t f j) r ≠ 0

theorem points_card (u : Frame m M i t f) (hr : r ≤ 4*2^i) (x : ZMod M) :
    (points m t f x r).card ≤ 54*2^i := by
  let A := fun k => portion m (edge m t f k x.val) (8*2^i)
  have sub : points m t f x r ⊆ (Finset.range 6).biUnion A := by
    intro j hj
    obtain ⟨a,b⟩ := Finset.mem_filter.1 hj
    have d : (j:ℝ) ∈ Set.Ico 0 (m:ℝ) := ⟨by positivity,by exact_mod_cast Finset.mem_range.1 a⟩
    obtain ⟨k,hk,v,w⟩ := win_pos u d hr b
    refine Finset.mem_biUnion.2 ⟨k,Finset.mem_range.2 hk,Finset.mem_filter.2 ⟨a,v,w.trans_le ?_⟩⟩
    unfold edge
    push_cast
    have kr : (r:ℝ) ≤ 4*2^i := by exact_mod_cast hr
    linarith [mul_le_mul_of_nonneg_left u.two (Nat.cast_nonneg r)]
  refine le_trans (Finset.card_le_card sub) (Finset.card_biUnion_le.trans ?_)
  refine le_trans (Finset.sum_le_sum (fun k _ => portion_card m (edge m t f k x.val) (8*2^i))) ?_
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul]
  have : 0 < 2^i := by positivity
  omega

def planes (m M i : ℕ) [NeZero M] (t f : ℝ) (r : ℕ) (c : Ink i) : Finset ℝ :=
  insert (m:ℝ) ((segment (ink i (m:=M)) c).biUnion fun x =>
    (Finset.range 6).biUnion fun k => {edge m t f k x.val,edge m t f k (x.val+r)})

theorem anchors (M i : ℕ) [NeZero M] (c : Ink i) :
    (segment (ink i (m:=M)) c).card ≤ M/2^i+1 := by
  have inj : Set.InjOn (number (m:=M) i) ↑(segment (ink i (m:=M)) c) :=
    fun _ hx _ hy e => ink_inj ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm) e
  rw [← Finset.card_image_of_injOn inj]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem planes_card (u : Frame m M i t f) (r : ℕ) (c : Ink i) :
    (planes m M i t f r c).card * 2^i ≤ 25*m := by
  have h : (planes m M i t f r c).card ≤ 12 * (M/2^i+1) + 1 := by
    unfold planes
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum (g:=fun _ => 12) (fun x hx => ?_)).trans ?_
    · have z : ∀ k : ℕ, ({edge m t f k x.val,edge m t f k (x.val+r)}:Finset ℝ).card ≤ 2 :=
        fun k => (Finset.card_insert_le _ _).trans_eq (by simp)
      exact Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum (s:=Finset.range 6) (fun k _ => z k)).trans_eq (by simp))
    · rw [Finset.sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ (anchors _ _ _)
  refine le_trans (Nat.mul_le_mul_right _ h) ?_
  have a := Nat.div_mul_le_self M (2^i)
  have h1 := u.size
  have h2 := u.length
  rw [add_mul,mul_assoc,add_mul,one_mul]
  omega

theorem edge_planes (h : ink i x = c) (a : k < 6) (m r : ℕ) (t f : ℝ) :
    edge m t f k x.val ∈ planes m M i t f r c ∧
    edge m t f k (x.val+r) ∈ planes m M i t f r c := by
  constructor <;> refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨x,
    Finset.mem_filter.2 ⟨Finset.mem_univ _,h⟩,Finset.mem_biUnion.2
      ⟨k,Finset.mem_range.2 a,by simp⟩⟩)

end Oct
end FH.DT
#print axioms FH.DT.Oct.points_card
#print axioms FH.DT.Oct.planes_card

