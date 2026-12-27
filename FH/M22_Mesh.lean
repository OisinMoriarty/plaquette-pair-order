/- Down to mesh width D/N, N at most (4a²)⁻¹, the normalized variation costs O(√N). -/
import FH.M22_Entropy
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.M22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T V K W t u s d r i j e z α β γ σ κ δ ε : ℝ}
   {m n k : ℕ} {S : Finset Pos} {f : ι → Box}
variable {CA ξ Z : ℝ} {X : FHG.Fix3} {Cs ps : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ} {U : Ultrafilter Trial}

structure Mesh (c : Case) (N : ℝ) (I : Finset ι) (f : ι → Box) : Prop where
  depth : 1 ≤ N
  fit : N ≤ c.D
  fine : c.a * Real.sqrt N ≤ 1/2
  card : (I.card:ℝ) ≤ N^3
  sep : (I:Set ι).PairwiseDisjoint (fun i => region (f i))
  box : ∀ i ∈ I, Small (f i) (c.D/N)
  vol : (∑ i ∈ I, (f i).vol) ≤ 64*c.D^3

theorem Mesh.frame (h : Mesh c N I f) (p : c.D^2 ≤ c.T) (d : c.D^(2+c.P.σ) ≤ c.T) :
    Frame c N N (c.D/N) (Real.sqrt N) I f := by
  have a := zero_lt_one.trans_le h.depth
  have u := a.trans_le h.fit
  refine ⟨mul_div_cancel₀ _ a.ne',(one_le_div a).mpr h.fit,h.depth,h.depth,?_,?_,?_,
    h.sep,h.box,?_,by positivity,h.fine⟩
  · refine h.card.trans ?_
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ a.le h.fit 2).trans p) a.le
  · exact (mul_le_mul_of_nonneg_right d a.le).trans_eq (mul_comm ..)
  · exact (mul_le_mul d h.card (Nat.cast_nonneg _) (by linarith [sq_nonneg c.D])).trans_eq
      (by ring)
  · rw [Real.sq_sqrt a.le]
    exact (mul_le_mul_of_nonneg_left h.vol a.le).trans_eq (by ring)

#print axioms Mesh.frame
end FH.M22
