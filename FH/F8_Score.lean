/-
Only a direction with a residual strip carries a boundary cost.
At the next dyadic scale the total charged area does not increase.
-/
import FH.F8_Integer
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F8
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR
local notation "er" => ENNReal.ofReal

def score (Q : Box) (u : ℝ) : ℝ := cost Q (miss Q.L1 u) (miss Q.L2 u) (miss Q.len u)

def Large (Q : Box) (u : ℝ) : Prop := u ≤ Q.L1 ∧ u ≤ Q.L2 ∧ u ≤ Q.len

structure Block (Q : Box) (u : ℝ) : Prop where
  lg : Large Q u
  up : (Q.L1:ℝ) < 2*u ∧ (Q.L2:ℝ) < 2*u ∧ Q.len < 2*u
  origin : Q.ph.o = (Q.x1, Q.x2)
  side : Q.s = u

theorem cost_mono (Q : Box) {a b c x y z : ℝ} (h1 : a ≤ x) (h2 : b ≤ y) (h3 : c ≤ z) :
    cost Q a b c ≤ cost Q x y z := by
  have l0 := Q.hlen
  unfold cost;gcongr

theorem score_nn (Q : Box) (u : ℝ) : 0 ≤ score Q u := by
  have := cost_mono Q (miss_nn Q.L1 u) (miss_nn Q.L2 u) (miss_nn Q.len u)
  simpa [cost,score] using this

theorem volume_nn (Q : Box) : 0 ≤ Q.vol := by have := Q.hlen;unfold Box.vol;positivity

theorem score_le {Q : Box} {u : ℝ} (p : 0 < u) (h : Large Q u) :
    score Q (2*u) ≤ 3 * (Q.vol/u) := by
  refine (cost_mono Q (miss_le _ _) (miss_le _ _) (miss_le _ _)).trans ?_
  exact cost_le Q p (by simpa using h.1) (by simpa using h.2.1) (by simpa using h.2.2)

theorem score_alt {Q : Box} {u : ℕ} (ud : b₀ ∣ u) (p : (0:ℝ) < u) (h : Block Q u) :
    (Q.IsCube ∧ Q.L1 = u ∧ Q.L2 = u ∧ Q.len = u) ∨ Q.vol/u ≤ 2 * score Q u := by
  have l0 := Q.hlen
  have a1 : 0 ≤ (Q.L1:ℝ) := Nat.cast_nonneg _
  have a2 : 0 ≤ (Q.L2:ℝ) := Nat.cast_nonneg _
  have l1 := h.up.1
  have l2 := h.up.2.1
  have l3 := h.up.2.2
  by_cases x : (Q.L1:ℝ) = u
  case neg =>
    right; rw [div_le_iff₀ p]
    have t := cost_mono Q (le_refl (miss Q.L1 u)) (miss_nn Q.L2 u) (miss_nn Q.len u)
    unfold Box.vol
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t zero_le_two) p.le)
    simp only [cost,miss,if_neg x]
    linarith [mul_le_mul_of_nonneg_right l1.le (show 0 ≤ (Q.L2:ℝ) * Q.len by positivity)]
  by_cases y : (Q.L2:ℝ) = u
  case neg =>
    right; rw [div_le_iff₀ p]
    have t := cost_mono Q (miss_nn Q.L1 u) (le_refl (miss Q.L2 u)) (miss_nn Q.len u)
    unfold Box.vol
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t zero_le_two) p.le)
    simp only [cost,miss,if_neg y]
    linarith [mul_le_mul_of_nonneg_right l2.le (show 0 ≤ (Q.L1:ℝ) * Q.len by positivity)]
  by_cases z : Q.len = u
  case neg =>
    right; rw [div_le_iff₀ p]
    have t := cost_mono Q (miss_nn Q.L1 u) (miss_nn Q.L2 u) (le_refl (miss Q.len u))
    unfold Box.vol
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t zero_le_two) p.le)
    simp only [cost,miss,if_neg z]
    linarith [mul_le_mul_of_nonneg_right l3.le (show 0 ≤ (Q.L1:ℝ) * Q.L2 by positivity)]
  have ex : Q.L1 = u := by exact_mod_cast x
  have ey : Q.L2 = u := by exact_mod_cast y
  left
  refine ⟨⟨⟨?_,?_,ex.symm ▸ ud,ey.symm ▸ ud⟩,ex.trans ey.symm,?_,z.trans h.side.symm⟩,ex,ey,z⟩
  · simp [h.origin]
  · simp [h.origin]
  · simp [h.side,ex];positivity

variable {I J K : Finset ℕ} {x y : ℕ → ℤ} {a b : ℕ → ℕ} {t c : ℕ → ℝ} {S : Set ℝ}
    {Q : Box} {u : ℝ} {V : ℕ × ℕ × ℕ → Box}

set_option maxHeartbeats 900000 in
theorem score_sum (h1 : AxZ I x a Q.x1 Q.L1) (h2 : AxZ J y b Q.x2 Q.L2)
    (h3 : AxR K t c Q.t0 Q.len S) (hV : IsP V I J K x a y b t c)
    (e1 : Good I (fun i => (a i:ℝ)) Q.L1 u) (e2 : Good J (fun j => (b j:ℝ)) Q.L2 u)
    (e3 : Good K c Q.len u) : ∑ i ∈ I ×ˢ (J ×ˢ K), score (V i) u ≤ score Q (2*u) := by
  let a' := fun i => (a i:ℝ)
  let b' := fun j => (b j:ℝ)
  let A := fun i => miss (a' i) u
  let B := fun j => miss (b' j) u
  let C := fun k => miss (c k) u
  have ha : ∑ i ∈ I, a' i = (Q.L1:ℝ) := by unfold a';rw [← Nat.cast_sum,h1.sum]
  have hb : ∑ i ∈ J, b' i = (Q.L2:ℝ) := by unfold b';rw [← Nat.cast_sum,h2.sum]
  have e : ∀ i ∈ I ×ˢ (J ×ˢ K), score (V i) u =
      A i.1 * b' i.2.1 * c i.2.2 + a' i.1 * B i.2.1 * c i.2.2 + a' i.1 * b' i.2.1 * C i.2.2 := by
    intro i hi
    obtain ⟨_,aa,_,bb,_,cc⟩ := hV i hi
    unfold score cost; rw [aa,bb,cc]
  rw [Finset.sum_congr rfl e,Finset.sum_add_distrib,Finset.sum_add_distrib,
      sum3' I J K A b' c,sum3' I J K a' B c,sum3' I J K a' b' C,ha,hb,h3.sum]
  exact cost_mono Q e1.num e2.num e3.num

end FH.F8
#print axioms FH.F8.score_sum
#print axioms FH.F8.score_alt
