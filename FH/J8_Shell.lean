/- Surface losses for the aligned interior. -/
import FH.J8_Frame
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J8
open FH FH.DR FH.R8 FH.R8.Q
variable {Q B : Box} {M L D : ℝ} {u w : ℕ} {n : ℕ × ℕ × ℕ}

lemma vol_up (h1 : (Q.L1 : ℝ) ≤ M) (h2 : (Q.L2 : ℝ) ≤ M) (h3 : Q.len ≤ M) :
    Q.vol ≤ M ^ 3 := by
  rw [Box.vol, pow_succ, sq]
  have ht := Q.hlen
  have hm := ht.trans_le h3
  gcongr

lemma thin_vol {u : ℝ} (hu : 0 ≤ u) (h2 : (Q.L2 : ℝ) ≤ M)
    (h3 : Q.len ≤ M) (d1 : (B.L1 : ℝ) ≤ M) (d2 : (B.L2 : ℝ) ≤ M)
    (l1 : (Q.L1 : ℝ) - B.L1 ≤ 3 * u) (l2 : (Q.L2 : ℝ) - B.L2 ≤ 3 * u)
    (l3 : Q.len - B.len ≤ 3 * u) :
    Q.vol - B.vol ≤ 9 * u * M^2 := by
  have hm := Q.hlen.trans_le h3
  have ht := Q.hlen
  have h : ∀ x y z : ℝ, x ≤ 3 * u → 0 ≤ y → y ≤ M → 0 ≤ z → z ≤ M →
      x * (y * z) ≤ 3 * u * M^2 := by
    intro x y z hx hy hy' hz hz'
    rw [sq]
    gcongr
  unfold Box.vol
  linarith only [h _ _ _ l1 (by positivity) h2 ht.le h3,
    h _ _ _ l2 (by positivity) d1 ht.le h3, h _ _ _ l3 (by positivity) d1 (by positivity) d2]

lemma Axis.le {u l : ℝ} {k : ℕ} (h : Axis l u k) (hu : 0 ≤ u) (hl : l ≤ M) :
    k*u ≤ M := by linarith [h.fit]

lemma Axis.card {u l N : ℝ} {k : ℕ} (h : Axis l u k)
    (hu : 0 < u) (hl : l ≤ M) (hN : M ≤ N * u) : (k : ℝ) ≤ N :=
  le_of_mul_le_mul_right ((h.le hu.le hl).trans hN) hu

lemma align_bounds {N : ℝ} (hu : 0 < (u : ℝ)) (hN : M ≤ N*u) (sp : Span Q L M)
    (h1 : Axis Q.L1 u n.1) (h2 : Axis Q.L2 u n.2.1) (h3 : Axis Q.len u n.2.2)
    (h : Align B u n) :
    (B.L1 : ℝ) ≤ M ∧ (B.L2 : ℝ) ≤ M ∧ B.len ≤ M ∧ Q.vol - B.vol ≤ 9 * u * M^2 ∧
    (n.1 + n.2.1 + n.2.2 : ℝ) ≤ 3 * N := by
  have d1 : (B.L1 : ℝ) ≤ M := by rw [h.d1, Nat.cast_mul]; exact h1.le hu.le sp.hi1
  have d2 : (B.L2 : ℝ) ≤ M := by rw [h.d2, Nat.cast_mul]; exact h2.le hu.le sp.hi2
  have d3 : B.len ≤ M := by rw [h.d3]; exact h3.le hu.le sp.hi3
  refine ⟨d1,d2,d3, thin_vol hu.le sp.hi2 sp.hi3 d1 d2 ?_ ?_ ?_, ?_⟩
  · rw [h.d1,Nat.cast_mul]; exact h1.loss
  · rw [h.d2,Nat.cast_mul]; exact h2.loss
  · rw [h.d3]; exact h3.loss
  · linarith only [h1.card hu sp.hi1 hN, h2.card hu sp.hi2 hN, h3.card hu sp.hi3 hN]

end FH.J8
#print axioms FH.J8.align_bounds
