import FH.G22_Add
import FH.G22_Pairs
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.G22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.M22
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K W t u s d r e z α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i p : Ix} {x : V3} {S : Finset Pos} {f : ι → Box}
variable {CA ξ Z : ℝ} {X : FHG.Fix3} {Cs ps : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ} {U : Ultrafilter Trial}
variable {τ : Type} {J : Finset τ} {g : τ → Box}

theorem fibers {p : τ → ι} (h : Cut I f Q) (u : Cut J g Q)
    (a : ∀ j ∈ J, p j ∈ I) (b : ∀ j ∈ J, region (g j) ⊆ region (f (p j))) (i : ι) (hi : i ∈ I) :
    Cut (J.filter (fun j => p j = i)) g (f i) := by
  refine ⟨(fun _ hj _ hk => u.sep (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1),?_,?_⟩
  · intro j hj
    obtain ⟨hj,e⟩ := Finset.mem_filter.mp hj
    exact e ▸ b _ hj
  · intro x hx
    obtain ⟨j,hj,z⟩ := u.cov _ (h.sub i hi hx)
    have w := b j hj z
    exact ⟨j,Finset.mem_filter.mpr ⟨hj,by
      by_contra hn
      exact Set.disjoint_left.mp (h.sep (a j hj) hi hn) w hx⟩,z⟩

theorem refineSum {p : τ → ι} (h : Cut I f Q) (u : Cut J g Q)
    (a : ∀ j ∈ J, p j ∈ I) (b : ∀ j ∈ J, region (g j) ⊆ region (f (p j)))
    (H : Observer) (o : Fin 3) (fl : FreeList) (v : ι → ℝ) :
    (∑ i ∈ I, v i * H.J o (f i) fl) = ∑ j ∈ J, v (p j) * H.J o (g j) fl := by
  rw [←Finset.sum_fiberwise_of_maps_to a]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [←(fibers h u a b i hi).add H o fl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]

theorem overlay (h : Cut I f Q) (u : Cut J g Q) :
    Cut (pairs I f J g) (cuts f g) Q := by
  refine ⟨pairs_sep h.sep u.sep,?_,?_⟩
  · intro z hz
    rw [pairs_region hz]
    exact Set.inter_subset_left.trans (h.sub _ (pairs_mem.mp hz).1.1)
  · intro x hx
    obtain ⟨i,hi,v⟩ := h.cov _ hx
    obtain ⟨j,hj,w⟩ := u.cov _ hx
    have a : (i,j) ∈ pairs I f J g := pairs_mem.mpr ⟨⟨hi,hj⟩,x,v,w⟩
    exact ⟨_,a,by rw [pairs_region a]; exact ⟨v,w⟩⟩

#print axioms overlay
#print axioms refineSum
end FH.G22
