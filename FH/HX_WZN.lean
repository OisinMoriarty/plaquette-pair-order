/-
FH.HX_WZN: **`CutN M` for every model `M`** (Lemma B.7(2) for a division into boxes); of the prefix only (A1) (`PotOkM`) is used. No axioms, no `sorry`.
-/
import FH.HX_WZ
import FH.U_G18
import FH.P_G1
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.HX.Cu
open FH FH.HX.Sh FH.R4 FH.BR
/-- consecutive integer intervals -/
theorem axZ_of (n : ℕ) (a : ℕ → ℕ) (x : ℤ) : AxZ (Finset.range n) (fun i => x + ((∑ r ∈ Finset.range i, a r : ℕ) : ℤ)) a x (∑ r ∈ Finset.range n, a r) where
  sub := fun i hi => by
    have h : ∑ r ∈ Finset.range (i + 1), a r ≤ ∑ r ∈ Finset.range n, a r := Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Finset.mem_range.1 hi))
    rw [Finset.sum_range_succ] at h
    constructor <;> dsimp only <;> omega
  cov := fun z h1 h2 => by
    induction n with
    | zero => simp at h2; omega
    | succ n ih =>
      by_cases h : z < x + ((∑ r ∈ Finset.range n, a r : ℕ) : ℤ)
      · obtain ⟨i, hi, h3⟩ := ih h; exact ⟨i, Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega), h3⟩
      · rw [Finset.sum_range_succ] at h2
        exact ⟨n, Finset.mem_range.2 (by omega), by omega, by push_cast at h2 ⊢; omega⟩
  dis := fun i _ j _ z h1 h2 h3 h4 => by
    have key : ∀ i j : ℕ, i < j → ∑ r ∈ Finset.range i, a r + a i ≤ ∑ r ∈ Finset.range j, a r := fun i j h => by
      rw [← Finset.sum_range_succ]; exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)
    rcases lt_trichotomy i j with h | h | h
    · have := key i j h; omega
    · exact h
    · have := key j i h; omega
  sum := rfl
/-- consecutive time intervals -/
theorem axR_of (n : ℕ) (a : ℕ → ℝ) (ha : ∀ i < n, 1 ≤ a i) (x : ℝ) :
    AxR (Finset.range n) (fun i => x + ∑ r ∈ Finset.range i, a r) a x (∑ r ∈ Finset.range n, a r) (((Finset.range (n + 1)).image fun i => x + ∑ r ∈ Finset.range i, a r : Finset ℝ) : Set ℝ) where
  sub := fun i hi => by
    have hi' := Finset.mem_range.1 hi
    have h : ∑ r ∈ Finset.range (i + 1), a r ≤ ∑ r ∈ Finset.range n, a r := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hi') fun j hj _ => by linarith [ha j (Finset.mem_range.1 hj)]
    have h0 : 0 ≤ ∑ r ∈ Finset.range i, a r := Finset.sum_nonneg fun j hj => by have := Finset.mem_range.1 hj; linarith [ha j (by omega)]
    rw [Finset.sum_range_succ] at h
    constructor <;> dsimp only <;> linarith
  cov := fun z h1 h2 hS => by
    have hS' : ∀ i ≤ n, z ≠ x + ∑ r ∈ Finset.range i, a r := fun i hi h => hS (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), h.symm⟩))
    clear ha hS
    induction n with
    | zero => simp at h2; linarith
    | succ n ih =>
      by_cases h : z < x + ∑ r ∈ Finset.range n, a r
      · obtain ⟨i, hi, h3⟩ := ih h fun i hi => hS' i (by omega); exact ⟨i, Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega), h3⟩
      · rw [Finset.sum_range_succ] at h2
        exact ⟨n, Finset.mem_range.2 (by omega), lt_of_le_of_ne (not_lt.1 h) (hS' n (by omega)).symm, by linarith⟩
  dis := fun i hi j hj z h1 h2 h3 h4 => by
    have key : ∀ i j : ℕ, i < j → j < n → ∑ r ∈ Finset.range i, a r + a i ≤ ∑ r ∈ Finset.range j, a r := fun i j h hj => by
      rw [← Finset.sum_range_succ]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) fun k hk _ => by have := Finset.mem_range.1 hk; linarith [ha k (by omega)]
    rcases lt_trichotomy i j with h | h | h
    · have := key i j h (Finset.mem_range.1 hj); linarith
    · exact h
    · have := key j i h (Finset.mem_range.1 hi); linarith
  sum := rfl
  cnt := Finset.finite_toSet _
  one := fun i hi => ha i (Finset.mem_range.1 hi)
end FH.HX.Cu
namespace FH.HX.Cu
open FHG FHGR FH.HX.Sh
variable [FHGR.U.Item3]
/-- **`CutN` for every model** -/
theorem cutN_all (M : FHG.Model) : FHGR.U.CutN M := by
  intro F hF hτ
  refine ⟨⟨0, fun _ _ _ _ => 0, 1, one_pos⟩, 16 + 2112 * F.X.P₀.τ, by have := F.X.P₀.hτ; positivity, ?_⟩
  intro q hq μ m D z0 b Q lam ext n a1 a2 a3 hD hI hΦ hb z00 z01 hW d1 d2 d3 hd
  have h1 := axZ_of n.1 a1 Q.x1
  have h2 := axZ_of n.2.1 a2 Q.x2
  have h3 := axR_of n.2.2 a3 hd.p3 Q.t0
  rw [hd.s1] at h1; rw [hd.s2] at h2; rw [hd.s3] at h3
  have hB : IsP (gbox Q a1 a2 a3) (Finset.range n.1) (Finset.range n.2.1) (Finset.range n.2.2) (fun i => Q.x1 + ((∑ r ∈ Finset.range i, a1 r : ℕ) : ℤ)) a1 (fun i => Q.x2 + ((∑ r ∈ Finset.range i, a2 r : ℕ) : ℤ)) a2 (fun i => Q.t0 + ∑ r ∈ Finset.range i, a3 r) a3 := fun i hi => ⟨rfl, rfl, rfl, rfl, rfl, gbox_len hd hi⟩
  have ne : (Finset.range n.1 ×ˢ (Finset.range n.2.1 ×ˢ Finset.range n.2.2)).Nonempty := ⟨(0, 0, 0), by simpa using hd.n0⟩
  have H := cut_prod h1 h2 h3 hB ne (P := prm M F q μ m) z00 z01 hb hΦ hW.1 hW.2 d1 d2 d3
  refine H.trans (le_of_eq ?_)
  simp only [Finset.card_range]
  rw [show (prm M F q μ m).τ = F.X.P₀.τ from rfl, ← mul_assoc (16 + _)]; rfl
end FH.HX.Cu
#print axioms FH.HX.Cu.cutN_all
