/-
The present TopR, TopBr and Maj ask (C25) only for separated marks. A flag crossed by a vertical
line of edges (the counterexample of FH.RC_Top on an older version) violates this hypothesis.
-/
import FH.CN_Flag
import FH.HY_H1
open MeasureTheory FH.C FH.PA FH.PB
noncomputable section
namespace FH.CY.GT
open FH.R6 FH.R6.CN
variable {d J : ℕ} [NeZero d] [NeZero J]

theorem tall_far {a t p r : ℝ} (hp : 200*r ≤ p) (hr : 3000 ≤ r)
    (h₁ : a + r ≤ t) (h₂ : t ≤ a + 2*r) : r/20 + 1/2 < |cdf p (t-a)| := by
  rw [FH.CN.cdf_eq (by linarith) (by rw [abs_lt]; constructor <;> linarith),
    abs_of_nonneg (by linarith)]
  linarith

/-- One edge of the line lies in the reserved ball and outside the inner ball. -/
theorem no_column (P : Params) (hor : Bool) {G : Finset (MkB d J)} {n : ℕ}
    {a : Fin n → ℝ × ℝ × ℝ} {r : Fin n → ℝ} {i : Fin n} {x : Pl d}
    (h3 : 3000 ≤ r i) (hJ : 200 * r i ≤ J)
    (hs : MSep (pmC d J P hor) G a r) : ¬ FH.CN.Col G (a i) (r i) x := by
  intro hc
  obtain ⟨k,h₁,h₂⟩ : ∃ k : ℤ, (a i).2.2 + r i ≤ (k:ℝ)+1/2 ∧ (k:ℝ)+1/2 ≤ (a i).2.2+2*r i := by
    refine ⟨⌈(a i).2.2 + r i⌉,?_,?_⟩
    · linarith [Int.le_ceil ((a i).2.2 + r i)]
    · linarith [Int.ceil_lt_add_one ((a i).2.2 + r i)]
  obtain ⟨nm,hd,hm⟩ := hc.2.2 k (by linarith) h₂
  have hj : (0:ℝ) < J := dpos
  have ht : cdf J ((pos (((x,tj J k),none) : RC d J)).2.2 - (a i).2.2) =
      cdf J ((k:ℝ)+1/2-(a i).2.2) := by
    have hz : (J:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne J
    have e : (((tj J k : Fin J) : ℕ) : ℤ) = k - J*(k/(J:ℤ)) := by
      change ((k % J).toNat : ℤ) = _
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hz),Int.emod_def]
    have e' : (((tj J k : Fin J) : ℕ) : ℝ) = k - J*((k/(J:ℤ):ℤ):ℝ) := by exact_mod_cast e
    simp only [pos,reduceCtorEq,if_false,add_zero,e']
    unfold cdf
    rw [show ((k:ℝ)-J*((k/(J:ℤ):ℤ):ℝ)+1/2-(a i).2.2)/J =
      ((k:ℝ)+1/2-(a i).2.2)/J - ((k/(J:ℤ):ℤ):ℝ) by field_simp; ring,round_sub_intCast]
    push_cast
    ring
  have hx : ∀ y b : ℝ, |y-b| ≤ r i/20 → |cdf d (y-b)| ≤ r i/20 :=
    fun y b h => (cdf_le dpos _).trans h
  have hout : (MkB.ed ((x,tj J k),none) nm hd : MkB d J).cell ∉ Bl (a i) (r i/20) := by
    intro hin
    have q := (Finset.mem_filter.mp hin).2
    have q' := ((le_max_right _ _).trans (le_max_right _ _)).trans q
    change |cdf J ((pos (((x,tj J k),none) : RC d J)).2.2 - (a i).2.2)| ≤ _ at q'
    rw [ht] at q'
    exact (tall_far hJ h3 h₁ h₂).not_ge q'
  refine hout (hs i _ hm ?_)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  refine max_le ?_ (max_le ?_ ?_)
  · have h := hx _ _ hc.1
    have e : (pos (((x,tj J k),none) : RC d J)).1 = (x.1:ℕ) := by simp [pos]
    change |cdf d ((pos (((x,tj J k),none) : RC d J)).1 - (a i).1)| ≤ _
    rw [e]
    linarith
  · have h := hx _ _ hc.2.1
    have e : (pos (((x,tj J k),none) : RC d J)).2.1 = (x.2:ℕ) := by simp [pos]
    change |cdf d ((pos (((x,tj J k),none) : RC d J)).2.1 - (a i).2.1)| ≤ _
    rw [e]
    linarith
  · change |cdf J ((pos (((x,tj J k),none) : RC d J)).2.2 - (a i).2.2)| ≤ _
    rw [ht]
    refine (cdf_le hj _).trans ?_
    rw [abs_le]
    constructor <;> linarith

#print axioms no_column
end FH.CY.GT
