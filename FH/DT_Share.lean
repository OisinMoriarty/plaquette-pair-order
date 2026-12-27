/-
FH.DT_Share. A per-cell comparison turns into a bound on the sum of the
potentials. The sign condition is only imposed for supports outside the
fundamental domain and for the empty support.
-/
import FH.DT_Domain
import FH.KG_Shift
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal

def share (z : Cell) (X : Finset Cell) : ℝ := if z ∈ X then 1 / (X.card : ℝ) else 0

theorem share_nn (z : Cell) (X : Finset Cell) : 0 ≤ share z X := by
  unfold share; split <;> positivity

theorem sum_share (T X : Finset Cell) : ∑ z ∈ T, share z X = ((X ∩ T).card : ℝ) / X.card := by
  unfold share
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have eq : T.filter (fun z => z ∈ X) = X ∩ T := by ext; simp [and_comm]
  rw [eq]; ring

theorem share_one {T X : Finset Cell} (hx : X.Nonempty) (ht : X ⊆ T) :
    ∑ z ∈ T, share z X = 1 := by
  have h : (0 : ℝ) < X.card := by exact_mod_cast Finset.card_pos.2 hx
  rw [sum_share,Finset.inter_eq_left.2 ht,div_self h.ne']

theorem share_le (T X : Finset Cell) : ∑ z ∈ T, share z X ≤ 1 := by
  rw [sum_share]
  exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) (by positivity)

theorem share_sum {U : Finset Cell → ℝ} (s : Summable U) (z : Cell) :
    Summable fun X => share z X * U X := by
  refine Summable.of_norm_bounded s.norm fun X => ?_
  rw [norm_mul,Real.norm_of_nonneg (share_nn z X)]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  simpa using share_le {z} X

theorem sums_le {T : Finset Cell} {U : Finset Cell → ℝ} (s : Summable U)
    (u : ∀ X, U X < 0 → X.Nonempty ∧ X ⊆ T) :
    ∑ z ∈ T, ∑' X, share z X * U X ≤ ∑' X, U X := by
  rw [← Summable.tsum_finsetSum (fun z _ => share_sum s z)]
  refine (summable_sum (fun z _ => share_sum s z)).tsum_le_tsum (fun X => ?_) s
  rw [← Finset.sum_mul]
  rcases lt_or_ge (U X) 0 with h|h
  · obtain ⟨hx,ht⟩ := u X h
    rw [share_one hx ht,one_mul]
  · exact mul_le_of_le_one_left h (share_le T X)

theorem kap_single (m : ℕ) (z : Cell) (X : Finset Cell) :
    kap m m {z} X = if 4 * cdiam X < m then share z X else 0 := by
  by_cases h : z ∈ X
  · have eq : X ∩ {z} = {z} := Finset.inter_eq_right.2 (Finset.singleton_subset_iff.2 h)
    have hx : X.Nonempty := ⟨z,h⟩
    simp [kap,eq,share,h,hx]
  · have eq : X ∩ {z} = ∅ := Finset.eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨hy,hz⟩ := Finset.mem_inter.1 hy
      exact h ((Finset.mem_singleton.1 hz) ▸ hy)
    simp [kap,eq,share,h]

theorem tt_le {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHG.PotOkM ε₀ Φ) {U : Finset Cell → ℝ} (s : Summable U)
    {m : ℕ} {z : Cell} {a : Site} {j : ℤ} (hc : shC a j z = redC m z) (L : History)
    (hard : ∀ X : Finset Cell, z ∈ X → (if 4 * cdiam X < m then Φ (shiftCells a j X) L [] else 0) ≤ U X) :
    FH.R4.TT Φ m m {redC m z} L ≤ ∑' X, share z X * U X := by
  let f := fun X => kap m m {redC m z} X * Φ X L []
  have sf : Summable f := FH.P.sum_ok hΦ {redC m z} L [] _ (kap_le m m _) fun X _ h0 => (kap_mem h0).2
  change ∑' X, f X ≤ _
  rw [← (FH.KG.shX a j).tsum_eq]
  refine (sf.comp_injective (FH.KG.shX a j).injective).tsum_le_tsum (fun X => ?_) (share_sum s z)
  change kap m m {redC m z} (shiftCells a j X) * Φ (shiftCells a j X) L [] ≤ _
  rw [← hc,kap_sh,kap_single]
  by_cases h : z ∈ X
  · have b := mul_le_mul_of_nonneg_left (hard X h) (share_nn z X)
    split_ifs at b ⊢ with c
    · exact b
    · simpa only [zero_mul,mul_zero] using b
  · simp [share,h]

theorem unshift (a : Site) (j : ℤ) (L : History) :
    (L.shift (-a.1,-a.2) (-j)).shift a j = L := by
  cases L with
  | mk w acts =>
    unfold History.shift
    congr 1
    · funext x
      simp
    · rw [List.map_map]
      exact (List.map_congr_left (g := id) (fun b _ => by
        simp only [Function.comp_apply,Int.cast_neg, neg_add_cancel, add_assoc, add_zero]
        congr 1
        rw [List.map_map]
        exact (List.map_congr_left (g := id) (fun u _ => by simp [Unit1.shift,add_assoc])).trans (List.map_id ..))).trans (List.map_id ..)
end FH.DT
#print axioms FH.DT.tt_le
