import FH.M22_Depths
import FH.SH_QUnits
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

structure Cut (I : Finset ι) (f : ι → Box) (Q : Box) : Prop where
  sep : (I : Set ι).PairwiseDisjoint (fun i => region (f i))
  sub : ∀ i ∈ I, region (f i) ⊆ region Q
  cov : ∀ x ∈ region Q, ∃ i ∈ I, x ∈ region (f i)

theorem cutting {S : Set ℝ} (h : HX.Cu.Dv I f Q S) : Cut I f Q := by
  refine ⟨I17.pieces h,fun i hi => region_sub (h.sub i hi),?_⟩
  intro x hx
  obtain ⟨a,b,d⟩ := region_iff.mp hx
  have p : ∀ᶠ t in 𝓝 x.2.2, ∀ i ∈ I, (f i).t0 < t → (f i).t0 ≤ x.2.2 := by
    rw [eventually_all_finset]
    intro i _
    rcases le_or_gt (f i).t0 x.2.2 with e|e
    · exact Eventually.of_forall fun _ _ => e
    · filter_upwards [gt_mem_nhds e] with t ht h'
      exact (ht.not_ge h'.le).elim
  obtain ⟨l,u,ht,hw⟩ := mem_nhds_iff_exists_Ioo_subset.mp (show _ ∈ 𝓝 _ from p)
  obtain ⟨r,hl,hu,hr⟩ := HX.Cu.off h.cnt (lt_min d ht.2)
  obtain ⟨i,hi,hx,h₁,h₂⟩ := h.cov _ a r (b.trans_lt hl) (lt_min_iff.mp hu).1 hr
  exact ⟨i,hi,region_iff.mpr ⟨hx,hw ⟨ht.1.trans hl,(lt_min_iff.mp hu).2⟩ i hi h₁,hl.trans h₂⟩⟩

theorem cutting_cells (h : Fits Q d n) : Cut (cells n) (cell Q d n) Q :=
  cutting h.division.some.dv

#print axioms cutting_cells
end FH.G22
