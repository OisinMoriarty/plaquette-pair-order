import FH.R22_Guard
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R W : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K Z t s d r α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i : Ix} {x y z u v a b : Vec} {J f : Vec → Vec}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
    {τ : Type} {E : ℕ → Finset τ} {g : ℕ → τ → Box}
def struck (Q R : Box) (j : ℕ) := (boardN j).filter fun i => Hit (blocks Q j i) R
def part (Q R : Box) (j : ℕ) (i : Ix) := clip (blocks Q j i) R

theorem hit_iff :
    i ∈ struck Q R j ↔ i ∈ boardN j ∧ Hit (blocks Q j i) R := Finset.mem_filter

theorem clipped (m : i ∈ struck Q R j) :
    region (part Q R j i) = region (blocks Q j i) ∩ region R :=
  (hit_iff.mp m).2.region

theorem strike (h : panel Q j) (e : Nested Q R) :
    Cut (struck Q R j) (part Q R j) R := by
  refine ⟨?_,?_,?_⟩
  · intro i hi k hk ne
    change Disjoint (region (part Q R j i)) (region (part Q R j k))
    rw [clipped hi,clipped hk]
    exact (h.cut.sep (hit_iff.mp hi).1 (hit_iff.mp hk).1 ne).mono
      Set.inter_subset_left Set.inter_subset_left
  · intro i hi
    rw [clipped hi]
    exact Set.inter_subset_right
  · intro x hx
    obtain ⟨i,m,z⟩ := h.cut.cov x (e.sub hx)
    have p := hit_iff.mpr ⟨m,show Hit (blocks Q j i) R from ⟨x,z,hx⟩⟩
    exact ⟨i,p,by rw [clipped p];exact ⟨z,hx⟩⟩

theorem site_hit (u : Hit Q R) :
    ∃ s t, point s t ∈ region Q ∧ point s t ∈ region R := by
  obtain ⟨x,a,b⟩ := u
  exact ⟨project x,x.2.2,(point_in _ _).mpr (region_iff.mp a),
    (point_in _ _).mpr (region_iff.mp b)⟩

#print axioms strike
end FH.R22
