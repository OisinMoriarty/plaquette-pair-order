/-
A shell cell confronting the core has exactly one raw wall. Its opposite patch is uniquely specified in the core grid.
-/
import FH.C8_Sums
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
open Classical
variable {f : Face} {w r : Record} {W : Box} {a ω : ℝ} {v : V3_D} {T : Tile} {j : ℕ} {hk : 5 ≤ k}
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile)
variable {y : N3}
variable {f' : Face}

def Touch (k : ℕ) (u : N3) (f : Face) : Prop :=
  u (axis f) = (if pos f then 1 else 2^k-2) ∧
    ∀ i ≠ axis f, 2 ≤ u i ∧ u i < 2^k-2
def mate (k : ℕ) (u : N3) (f : Face) : N3 :=
  fun i => if i = axis f then (if pos f then 2 else 2^k-3) else u i
def flip (T : Tile) : Tile := ⟨T.f.opp,T.j,T.k1,T.k2⟩
def pair (V : Box) (k : ℕ) (u : N3) (T : Tile) :=
  (sub V k (mate k u T.f), flip T)

@[simp] theorem opp_invol (f : Face) : f.opp.opp = f := by cases f <;> rfl
@[simp] theorem flip_flip (T : Tile) : flip (flip T) = T := by simp [flip]
theorem flip_inj : Function.Injective flip := Function.LeftInverse.injective flip_flip
theorem flip_mem (ht : T ∈ tilesAt j) : flip T ∈ tilesAt j := by rw [mem_tilesAt_D] at ht ⊢;exact ht
theorem flip_width (V : Box) (k : ℕ) (u : N3) (T : Tile) :
    (pair V k u T).2.width (pair V k u T).1 = T.width (sub V k u) := rfl

namespace Touch
variable (ht : Touch k u f)
include ht
theorem mid (hn : 5 ≤ 2^k) : Mid k u := by
  intro i
  by_cases hi : i = axis f
  · rw [hi,ht.1];split <;> omega
  · have := ht.2 i hi;omega

theorem inner (hn : 5 ≤ 2^k) : mate k u f ∈ C8.inner (2^k) := by
  apply mem_inner.mpr
  intro i
  unfold mate
  split
  · split <;> omega
  · exact ht.2 _ ‹_›

theorem mate_mid (hn : 5 ≤ 2^k) : Mid k (mate k u f) := by
  intro i
  have := mem_inner.mp (ht.inner hn) i
  omega

theorem unique (hn : 5 ≤ 2^k) (hg : Touch k u f') : f' = f := by
  have ea : axis f' = axis f := by
    by_contra h
    have p := ht.2 _ h
    have q := hg.1
    split at q <;> omega
  have ep : pos f' = pos f := by
    have h := ht.1
    have h' := hg.1
    rw [ea] at h'
    split_ifs at h h' <;> first | omega | simp_all
  exact (QG.SH.B.fac_of _).symm.trans (by rw [ea,ep,QG.SH.B.fac_of])

theorem mate_inj (hy : Touch k y f) (he : mate k u f = mate k y f) : u = y := by
  funext i
  by_cases hi : i = axis f
  · rw [hi,ht.1,hy.1]
  · simpa [mate,hi] using congrFun he i

theorem patch (hn : 5 ≤ 2^k) :
    (mate k u f 0,mate k u f 1,mate k u f 2,f.opp) ∈ patches k := by
  have m := mem_inner.mp (ht.inner hn)
  have h i : mate k u f i < 2^k := by have := m i;omega
  refine mem_filter.mpr ⟨by simp [h],?_,?_⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;> exact m _
  · cases f <;> simp [Face.opp,mate,axis,QG.SH.B.pos]

theorem core (hn : 5 ≤ 2^k) (hT : T ∈ allTiles P.B (sub V k u)) (hf : T.f = f) :
    pair V k u T ∈ coreTiles P V k := by
  subst f
  have h := ht.patch hn
  refine core_mem.mpr ⟨_,h,rfl,?_,rfl⟩
  obtain ⟨hj,hm⟩ := mem_allTiles hT
  exact all_at (flip_mem hm) hj

end Touch
end FH.C8
#print axioms FH.C8.Touch.core
