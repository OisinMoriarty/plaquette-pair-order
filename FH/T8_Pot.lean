/-
Uniform potential bound in the open and conditional conventions. The empty-support condition is used explicitly for the open sum.
-/
import FH.T8_Final
import FH.BR_Dom
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T8
open FH FH.R7
local notation "er" => ENNReal.ofReal
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {P : Params} {Q : Box} {lam : Record} {R : Finset Site} {D : ℕ}

-- The incidence estimate of U_C11 is independent of the mark model and Item3.
open Classical in
theorem inc_sum {β v : Finset Cell → ℝ} {B : ℝ} (h1 : ∀ X, |v X| ≤ β X)
    (h2 : ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) → ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ B)
    (T : Finset Cell) (p : Finset Cell → Prop) (hp : ∀ X, p X → v X ≠ 0 → ∃ z ∈ T, z ∈ X) :
    Summable (fun X => if p X then v X else 0) ∧ |∑' X, if p X then v X else 0| ≤ B * T.card := by
  have β0 : ∀ X, 0 ≤ β X := fun X => (abs_nonneg _).trans (h1 X)
  have fin : ∀ S : Finset (Finset Cell), ∑ X ∈ S, |if p X then v X else 0| ≤ B * T.card := by
    intro S
    calc ∑ X ∈ S, |if p X then v X else 0| ≤ ∑ X ∈ S, ∑ z ∈ T, if z ∈ X then β X else 0 := by
          refine Finset.sum_le_sum fun X _ => ?_
          have nn : 0 ≤ ∑ z ∈ T, if z ∈ X then β X else 0 := Finset.sum_nonneg fun z _ => by split <;> simp [β0]
          by_cases hX : p X
          · rw [if_pos hX]
            by_cases h0 : v X = 0
            · rw [h0, abs_zero]; exact nn
            obtain ⟨z, hz, hzX⟩ := hp X hX h0
            refine (h1 X).trans ?_
            have := Finset.single_le_sum (f := fun z => if z ∈ X then β X else 0) (fun z _ => by dsimp only; split; exacts [β0 X, le_rfl]) hz
            simpa [hzX] using this
          · rw [if_neg hX, abs_zero]; exact nn
      _ = ∑ z ∈ T, ∑ X ∈ S.filter (fun X => z ∈ X), β X := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z _ => (Finset.sum_filter _ _).symm
      _ ≤ ∑ _z ∈ T, B := by
          refine Finset.sum_le_sum fun z _ => le_trans (Finset.sum_le_sum fun X _ => ?_) (h2 z (S.filter fun X => z ∈ X) fun X hX => (Finset.mem_filter.1 hX).2)
          have : (1 : ℝ) ≤ (1 + (cdiam X : ℝ)) ^ 6 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (cdiam X)])
          nlinarith [β0 X]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have sm : Summable fun X => |if p X then v X else 0| := summable_of_sum_le (fun _ => abs_nonneg _) fin
  refine ⟨sm.of_abs, le_trans ?_ (Summable.tsum_le_of_sum_le sm fin)⟩
  have := norm_tsum_le_tsum_norm (f := fun X => if p X then v X else 0) (by simpa [Real.norm_eq_abs] using sm)
  simpa [Real.norm_eq_abs] using this

theorem potential {Φ : Potential} (hP : PotOk P Φ) (supp : Supp Φ) (ht : 1 ≤ Q.len)
    (ext : Ext) (h : History) : -(3 * Q.vol) ≤ PhiOn Φ Q ext h := by
  classical
  have e0 : 0 ≤ P.ε₀ := by
    obtain ⟨_,_,b⟩ := hP.norm
    simpa using b (0,0) ∅ (by simp)
  have v0 : 0 ≤ Q.vol := by unfold Box.vol; have := Q.hlen; positivity
  refine (abs_le.mp (show |PhiOn Φ Q ext h| ≤ 3 * Q.vol from ?_)).1
  refine le_trans ?_ (show P.ε₀ * (3 * Q.vol) ≤ 3 * Q.vol from
    mul_le_of_le_one_left (by positivity) hP.small)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (BR.cells_card ht) e0)
  obtain ⟨β,n1,n2⟩ := hP.norm
  cases ext with
  | open_ =>
    exact (inc_sum (v := fun X => Φ X h) (fun X => n1 X h) n2 (BR.cellsOf Q) Q.inside
      fun X hX h0 => BR.inside_cell hX fun hh => h0 (by rw [hh]; exact supp.1 _)).2
  | cond h₀ =>
    exact (inc_sum (v := fun X => Φ X (merge h₀ h)) (fun X => n1 X _) n2
      (BR.cellsOf Q) Q.meets fun X hX _ => BR.meets_cell hX).2

theorem terminal {S : State} {P₀ : Params} {c : DConst} {K n : ℕ}
    {G : List (List Action)} {δ : ℝ}
    (hs : StateOk P₀ c S) (ht : 1 ≤ Q.len) (ext : Ext)
    (h : R7.Rect Q.sites D) (hm : 16 ≤ Q.sites.card) (hk : moves Q.sites.card D ≤ K)
    (hn : G.length ≤ n) (hd : 0 < δ) (hg : Grouped Q lam G δ) :
    lower (-(charge P₀.τ δ K n + (2 * P₀.τ * |c.cμ| + 3) * Q.vol)) (Zfree S 0 ext Q lam) := by
  have v0 : 0 ≤ Q.vol := by unfold Box.vol; have := Q.hlen; positivity
  have m : |S.P.μ| ≤ |c.cμ| :=
    hs.mu.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hs.eps).trans
      (mul_le_of_le_one_right (abs_nonneg _) hs.pot.small))
  refine le_trans ?_ (grouped (P := S.P) h hm hk hn hd hg (potential hs.pot hs.supp ht ext))
  rw [EReal.coe_le_coe_iff,hs.same.τ]
  have hτ := P₀.hτ
  linarith [mul_le_mul_of_nonneg_left m (show 0 ≤ 2 * P₀.τ * Q.vol by positivity)]

end FH.T8
#print axioms FH.T8.terminal
