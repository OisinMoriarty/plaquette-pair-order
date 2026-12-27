import FH.G22_Intersect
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

def pairs (I : Finset ι) (f : ι → Box) (J : Finset τ) (g : τ → Box) :=
  (I ×ˢ J).filter (fun a => Hit (f a.1) (g a.2))

def cuts (f : ι → Box) (g : τ → Box) (z : ι × τ) := clip (f z.1) (g z.2)

theorem pairs_mem {z : ι × τ} :
    z ∈ pairs I f J g ↔ (z.1 ∈ I ∧ z.2 ∈ J) ∧ Hit (f z.1) (g z.2) := by
  simp only [pairs, Finset.mem_filter,Finset.mem_product]

theorem pairs_region {z : ι × τ} (h : z ∈ pairs I f J g) :
    region (cuts f g z) = region (f z.1) ∩ region (g z.2) :=
  (pairs_mem.mp h).2.region

theorem pairs_sep (h : (I : Set ι).PairwiseDisjoint (fun i => region (f i)))
    (u : (J : Set τ).PairwiseDisjoint (fun i => region (g i))) :
    (pairs I f J g : Set (ι × τ)).PairwiseDisjoint (fun i => region (cuts f g i)) := by
  intro i hi j hj hn
  change Disjoint (region (cuts f g i)) (region (cuts f g j))
  rw [pairs_region hi,pairs_region hj]
  obtain ⟨⟨hi₁,hi₂⟩,_⟩ := pairs_mem.mp hi
  obtain ⟨⟨hj₁,hj₂⟩,_⟩ := pairs_mem.mp hj
  by_cases e : i.1 = j.1
  · exact (u hi₂ hj₂ (fun a => hn (Prod.ext e a))).mono Set.inter_subset_right Set.inter_subset_right
  · exact (h hi₁ hj₁ e).mono Set.inter_subset_left Set.inter_subset_left

#print axioms pairs_sep
end FH.G22
