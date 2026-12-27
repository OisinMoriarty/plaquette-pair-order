/-
FH.N8_Gauge. Lower the pin price in an unmarked box, keeping the
deterministic wall charge. B.5 counts the free pins on each path.
-/
import FH.N8_Conv
import FH.Fin_Count
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.N8
open FH FH.K
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : FHG.MPot} {Q : Box} {lam : Record} {e : FHG.ExtM}
  {ε g g' d : ℝ} {x y : Fin 3 → ℝ}

theorem amp_pull {n : ℕ} (ev : Fin n → FreeEvent)
    (hg : 0 ≤ g) (h : g ≤ Real.exp (-d) * g') :
    ∏ i, amplitude P g (ev i) ≤
      Real.exp (-d * (Finset.univ.filter fun i => (ev i).isPin = true).card) *
        ∏ i, amplitude P g' (ev i) := by
  have ht := P.hτ
  have f : ∀ z : FreeEvent, amplitude P g z ≤
      (if z.isPin then Real.exp (-d) else 1) * amplitude P g' z := by
    intro z
    cases z
    · simp [amplitude, FreeEvent.isPin]
    · simp only [amplitude, FreeEvent.isPin, if_true]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) ht.le).trans_eq (by ring)
  calc
    _ ≤ ∏ i, ((if (ev i).isPin then Real.exp (-d) else 1) * amplitude P g' (ev i)) :=
      Finset.prod_le_prod (fun _ _ => amp_nn P hg _) (fun i _ => f _)
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const, ← Real.exp_nat_mul]
      rw [mul_comm (-d)]

theorem wt_pull (hg : 0 ≤ g) (hd : 0 ≤ d) (h : g ≤ Real.exp (-d) * g')
    (hs : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites) (φ : History → ℝ)
    {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    weight P g x φ Q lam.wlo lam.whi lam.timed ts ev ≤
      er (Real.exp (-d * |(netCount Q lam : ℝ)|)) *
        weight P g' x φ Q lam.wlo lam.whi lam.timed ts ev := by
  by_cases w : weight P g x φ Q lam.wlo lam.whi lam.timed ts ev = 0
  · rw [w]; exact zero_le _
  have count : |(netCount Q lam : ℝ)| ≤
      ((Finset.univ.filter fun i => (ev i).isPin = true).card : ℝ) := by
    exact_mod_cast (FH.Fin.B_5_1 hs w).2.1
  have h' : 0 ≤ g' := nonneg_of_mul_nonneg_right (hg.trans h) (Real.exp_pos _)
  have v := amp_pull (P := P) ev hg h
  have f := v.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left count (neg_nonpos.mpr hd)))
    (Finset.prod_nonneg fun _ _ => amp_nn P h' _))
  unfold weight
  dsimp only
  split_ifs
  · rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right f (Real.exp_pos _).le)
  · exact zero_le _

theorem pull (hg : 0 ≤ g) (hd : 0 ≤ d) (h : g ≤ Real.exp (-d) * g')
    (hs : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites) {B : ℝ}
    (hi : logZ (FHG.Zo P g' x Φ e Q lam) ≤ (B : EReal)) :
    logZ (FHG.Zo P g x Φ e Q lam) ≤ ((B - d * |(netCount Q lam : ℝ)| : ℝ) : EReal) := by
  rw [up_iff] at hi ⊢
  have a : FHG.Zo P g x Φ e Q lam ≤
      er (Real.exp (-d * |(netCount Q lam : ℝ)|)) * FHG.Zo P g' x Φ e Q lam := by
    unfold FHG.Zo FHG.ZoF FHG.kernelF
    simp only [mul_one]
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun ev => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun ts => wt_pull hg hd h hs _ ts ev
  refine (a.trans (mul_le_mul_left' hi _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
  ring_nf

#print axioms pull
end FH.N8
