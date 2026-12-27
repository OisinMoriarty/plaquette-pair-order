/-
  Direct estimate for Operation A. Only the number of inherited raw
  faces enters the coefficient. At most three survive the first split.
  Every raw face passes to four children, so the sum of the corresponding
  area weights is exactly conserved.
-/
import FH.SH_AData
noncomputable section
namespace FH.QG.SH.A
open FH FH.Fin FH.QG.SH.B Finset
variable {I J : Finset Face} {f g : Face} {v : V8} {a x y : ℝ} {u : Face → ℝ}

def junior (I : Finset Face) (v : V8) := I ∩ IF v
theorem mem_junior : f ∈ junior I v ↔ f ∈ I ∧ tch v f := by simp [junior, mem_IF]
theorem junior_sub (I : Finset Face) (v : V8) : junior I v ⊆ I := inter_subset_left
theorem lit (h : junior I v = I) (hf : f ∈ I) : tch v f := (mem_junior.1 (h.symm ▸ hf)).2
theorem opp_dark (hf : tch v f) : ¬tch v f.opp := by revert f v; decide
theorem opp_of_axis (hf : ¬tch v f) (hg : tch v g) (he : axis f = axis g) :
    f.opp = g := by revert f g v; decide

theorem four (f : Face) : ((univ : Finset V8).filter fun v => tch v f).card = 4 := by
  revert f
  decide

theorem four_sum (I : Finset Face) : ∑ v, (junior I v).card = I.card * 4 := by
  have e (v : V8) : junior I v = I.filter (tch v) := by ext f; simp [mem_junior]
  simp only [e, card_filter]
  rw [sum_comm]
  have ee (f : Face) : ∑ v : V8, (if tch v f then 1 else 0 : ℕ) = 4 := by
    rw [← card_filter, four]
  simp [ee]

def θ (I : Finset Face) : ℝ := 1024 ^ (6 - I.card)
def large : ℝ := 1024 ^ 7
theorem θ_one (I : Finset Face) : 1 ≤ θ I := one_le_pow₀ (by norm_num)
theorem θ_large (I : Finset Face) : 1024 * θ I ≤ large := by
  unfold θ large
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by omega)
theorem large_one : 1 ≤ large := one_le_pow₀ (by norm_num)
theorem θ_shift (h : J ⊆ I) (hne : J ≠ I) : 1024 * θ I ≤ θ J := by
  have hc := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨h,hne⟩)
  have hI : I.card ≤ 6 := (card_le_univ I).trans (by decide)
  unfold θ
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def rate (a x : ℝ) := a + 1 / √x
theorem rate_nn (ha : 0 ≤ a) (x : ℝ) : 0 ≤ rate a x := by unfold rate; positivity
theorem rate_mono (hx : 0 < x) (h : x ≤ y) (a : ℝ) : rate a y ≤ rate a x :=
  add_le_add_left (one_div_le_one_div_of_le (Real.sqrt_pos.2 hx) (Real.sqrt_le_sqrt h)) _
theorem area_one (ha : 0 ≤ a) (hx : 1 ≤ x) : 1 ≤ rate a x * x^2 := by
  have hx0 : 0 < x := by linarith
  have hs : √x ≤ x := Real.sqrt_le_iff.2 ⟨hx0.le, by nlinarith⟩
  calc 1 ≤ x := hx
    _ = 1/x * x^2 := by field_simp
    _ ≤ rate a x * x^2 := mul_le_mul_of_nonneg_right
      ((one_div_le_one_div_of_le (Real.sqrt_pos.2 hx0) hs).trans (le_add_of_nonneg_left ha)) (sq_nonneg _)

structure Anchors (I : Finset Face) (u : Face → ℝ) (x : ℝ) : Prop where
  bound : ∀ f ∉ I, |u f| ≤ 16 * θ I * x
  along : ∀ f ∉ I, f.opp ∉ I → |u f| ≤ θ I * x

theorem Anchors.whole (h : Anchors I u x) (hx : 0 ≤ x) (hf : f ∉ I) :
    |u f| ≤ large * x := by
  refine (h.bound f hf).trans (mul_le_mul_of_nonneg_right ?_ hx)
  linarith only [θ_large I, θ_one I]
theorem Anchors.root (u : Face → ℝ) (x : ℝ) : Anchors univ u x :=
  ⟨fun f hf => (hf (mem_univ f)).elim, fun f hf => (hf (mem_univ f)).elim⟩

#print axioms four_sum
#print axioms Anchors.whole
end FH.QG.SH.A
