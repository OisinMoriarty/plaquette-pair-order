/-
FH.Ts17_Split. Test 6. Enumerate each of the two temporal rows of children explicitly. Each child is counted once in the next level.
-/
import FH.Sv17_Item
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ts17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {lam : Record} {rk : RankRule}
  {θ η H D U : ℝ} {b : Bool} {h : MHist} {j m : ℕ} {c : Case} {w : Wit}

def subT (T : Tile) (i : Fin 4) : Tile :=
  ⟨T.f,T.j+1,2*T.k1 + i.val / 2,2*T.k2 + i.val % 2⟩

theorem width (Q : Box) (T : Tile) (i : Fin 4) :
    (subT T i).width Q = T.width Q / 2 := by
  simp only [Tile.width,subT,pow_succ,div_div]

theorem member (ht : T ∈ tilesAt j) (i : Fin 4) : subT T i ∈ tilesAt (j+1) := by
  obtain ⟨e,u,v⟩ := mem_tilesAt.mp ht
  apply mem_tilesAt.mpr
  have h := i.isLt
  simp [subT,e,pow_succ]
  omega

theorem sum_real (j : ℕ) (y : Tile → ℝ) : ∑ T ∈ tilesAt (j + 1), y T = ∑ T ∈ tilesAt j, ((kids T).map y).sum := by
  have ex : ∀ i (z : Tile → ℝ), ∑ T ∈ tilesAt i, z T = ∑ f : Face, ∑ a ∈ Finset.range (2 ^ i), ∑ b ∈ Finset.range (2 ^ i), z ⟨f, i, a, b⟩ := by
    intro i z
    unfold tilesAt
    rw [Finset.sum_image]
    · simp [Finset.sum_product]
    · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h; simpa using h
  have two : ∀ (m : ℕ) (z : ℕ → ℝ), ∑ a ∈ Finset.range (2 * m), z a = ∑ a ∈ Finset.range m, (z (2 * a) + z (2 * a + 1)) := by
    intro m z
    induction m with
    | zero => simp
    | succ m ih => rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
  rw [ex, ex]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [pow_succ, mul_comm, two]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [two, two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [kids, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring


theorem sum_subT (j : ℕ) (z : Tile → ℝ) :
    ∑ T ∈ tilesAt j, ∑ i, z (subT T i) = ∑ T ∈ tilesAt (j+1), z T := by
  rw [sum_real]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Fin.sum_univ_four]
  simp [subT,kids]
  ring

#print axioms sum_subT
end FH.Ts17
