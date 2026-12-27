/- Charge normal events to abnormal seeds through a tube of controlled volume. -/
import FH.I17_Spread
import FH.I17_Hot
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}
variable {fl : FreeList} {W : Wit} {Y : Fixd} {r' : ℝ}

def cloud (n : ℕ) (fl : FreeList) (z : Mark) :=
  Finset.univ.filter fun i => normal n fl i ∧ surrounds n z (center fl i)

def bad (n : ℕ) (fl : FreeList) := Finset.univ.filter fun i => ¬ normal n fl i

theorem bad_le (n : ℕ) (fl : FreeList) :
    (bad n fl).card ≤ nPins fl + (extras n fl).card := by
  refine le_trans ?_ (Finset.card_union_le (Finset.univ.filter fun i => (fl.2.2 i).isPin = true)
    (extras n fl))
  refine Finset.card_le_card fun i hi => ?_
  by_cases h : (fl.2.2 i).isPin = true
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
  have hf := Bool.eq_false_iff.mpr h
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hf,
    lt_of_not_ge fun k => (Finset.mem_filter.mp hi).2 ⟨hf,k⟩⟩)

theorem key_eq {i j : Fin fl.1} (h : cellID n fl i = cellID n fl j) :
    key n fl i = key n fl j := by
  unfold key Short17.block
  exact Prod.ext (by rw [show anchor (fl.2.2 i) = anchor (fl.2.2 j) from congrArg Prod.fst h])
    (Prod.mk.inj h).2

theorem cloud_card (hn : 0 < n) (fl : FreeList) (z : Mark) :
    (cloud n fl z).card ≤ 1183*n^15 := by
  let U (a : Cell) := (cloud n fl z).filter fun i => cellID n fl i = a
  have hU : cloud n fl z ⊆ (spread n z).biUnion U := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨_,spread_mem (Finset.mem_filter.mp hi).2.2,
      Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  refine (Finset.card_le_card hU).trans ((Finset.card_biUnion_le_card_mul _ _ n ?_).trans ?_)
  · intro a _
    by_cases ha : (U a).Nonempty
    · obtain ⟨i,hi⟩ := ha
      obtain ⟨his,rfl⟩ := Finset.mem_filter.mp hi
      have j := (Finset.mem_filter.mp his).2.1
      refine le_trans ?_ (j.2.trans (Nat.div_le_self _ _))
      refine Finset.card_le_card fun k hk => ?_
      obtain ⟨hk,he⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.1.1,key_eq he⟩
    simp [Finset.not_nonempty_iff_eq_empty.mp ha]
  exact (Nat.mul_le_mul_right _ (spread_card hn z)).trans_eq (by ring)

#print axioms cloud_card
#print axioms bad_le
end FH.I17
