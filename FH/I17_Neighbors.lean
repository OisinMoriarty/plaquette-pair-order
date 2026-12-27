/- The events touching a radius n ball during one tick come from at most 25 n-by-n blocks. -/
import FH.I17_Chain
import FH.Short17_Stmt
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

def clock (n : ℕ) (t : ℝ) := ⌊t * (n:ℝ)^2⌋

def nbrs (n : ℕ) (x : Site) (j : ℤ) : Finset Cell :=
  (Finset.Icc (x.1/n-2) (x.1/n+2) ×ˢ Finset.Icc (x.2/n-2) (x.2/n+2)) ×ˢ {j}

theorem nbrs_card (n : ℕ) (x : Site) (j : ℤ) : (nbrs n x j).card = 25 := by
  simp only [nbrs,Finset.card_product,Finset.card_singleton,Int.card_Icc]
  have h (i : ℤ) : i + 2 + 1 - (i - 2) = 5 := by omega
  simp [h]

theorem block_span (hn : 0 < n) (h : (i-j).natAbs ≤ n+1) :
    j/n ∈ Finset.Icc (i/n-2) (i/n+2) := by
  have t : (0:ℤ) < n := by exact_mod_cast hn
  have lo (i : ℤ) : i/(n:ℤ)*n ≤ i := (Int.le_ediv_iff_mul_le t).mp le_rfl
  have hi (i : ℤ) : i < (i/n+1)*(n:ℤ) := (Int.ediv_lt_iff_lt_mul t).mp (by omega)
  rw [Finset.mem_Icc]
  have e : i-((n:ℤ)+1) ≤ j ∧ j ≤ i+((n:ℤ)+1) := by omega
  constructor
  · rw [Int.le_ediv_iff_mul_le t]
    linarith [lo i]
  rw [← Int.lt_add_one_iff,Int.ediv_lt_iff_lt_mul t]
  linarith [hi i]

theorem block_mem (hn : 0 < n) (h : Near x y (n+1)) (ht : clock n t = j) :
    Short17.block n y t ∈ nbrs n x j := by
  rw [nbrs,Short17.block,Finset.mem_product,Finset.mem_product,Finset.mem_singleton]
  exact ⟨⟨block_span hn h.1,block_span hn h.2⟩,ht⟩

theorem block_count {fl : FreeList} {s : Finset (Fin fl.1)} (hn : 0 < n)
    (h : ∀ i ∈ s,
      (fl.2.2 i).isPin = false ∧ Near x (anchor (fl.2.2 i)) (n+1) ∧ clock n (fl.2.1 i) = j ∧
      Short17.count n fl (Short17.block n (anchor (fl.2.2 i)) (fl.2.1 i)) ≤ n/64) :
    s.card ≤ n := by
  let U (z : Cell) := s.filter fun i => Short17.block n (anchor (fl.2.2 i)) (fl.2.1 i) = z
  have hU : s ⊆ (nbrs n x j).biUnion U := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨_,block_mem hn (h i hi).2.1 (h i hi).2.2.1,
      Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  refine (Finset.card_le_card hU).trans ((Finset.card_biUnion_le_card_mul _ _ (n/64) ?_).trans ?_)
  · intro z _
    by_cases hz : (U z).Nonempty
    · obtain ⟨i,hi⟩ := hz
      obtain ⟨his,rfl⟩ := Finset.mem_filter.mp hi
      refine le_trans ?_ (h i his).2.2.2
      refine Finset.card_le_card fun k hk => ?_
      obtain ⟨hk,he⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h k hk).1,he⟩
    simp [Finset.not_nonempty_iff_eq_empty.mp hz]
  rw [nbrs_card]
  omega

#print axioms block_count
end FH.I17
