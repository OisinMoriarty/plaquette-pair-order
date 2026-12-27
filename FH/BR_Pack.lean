/-
FH.BR_Pack: packing. `pack`: disjoint balls and a weight that dominates; (B16) PROVED with constants depending on τ, C_μ only. 
-/
import FH.BR_Dom
import FH.DR_Upper
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.BR
open FH FH.B FH.Fin Classical

theorem ball_eq (z : V3) (a : ℝ) : ball z a = Set.Icc (z.1 - a) (z.1 + a) ×ˢ (Set.Icc (z.2.1 - a) (z.2.1 + a) ×ˢ Set.Icc (z.2.2 - a) (z.2.2 + a)) := by
  ext y
  simp only [ball, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc, abs_le]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
theorem ball_meas (z : V3) (a : ℝ) : MeasurableSet (ball z a) := by
  rw [ball_eq]; exact measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
theorem vol3 (A B C : Set ℝ) : (volume : Measure V3) (A ×ˢ (B ×ˢ C)) = volume A * (volume B * volume C) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
theorem ball_vol (z : V3) {a : ℝ} (ha : 0 ≤ a) : volume (ball z a) = er ((2 * a) ^ 3) := by
  rw [ball_eq, vol3, Real.volume_Icc, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

/-- **Packing.** Disjoint balls in `U`, on each of which `φ ≥ c_i`: `∑ c_i (2a_i)³ ≤ ∫_U φ`. -/
theorem pack {ι : Type*} (s : Finset ι) (x : ι → V3) (a : ι → ℝ) (c : ι → ℝ≥0∞) (U : Set V3) (φ : V3 → ℝ≥0∞) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (ball (x i) (a i)) (ball (x j) (a j))) (hU : ∀ i ∈ s, ball (x i) (a i) ⊆ U)
    (hφ : ∀ i ∈ s, ∀ y ∈ ball (x i) (a i), c i ≤ φ y) : ∑ i ∈ s, c i * er ((2 * a i) ^ 3) ≤ ∫⁻ y in U, φ y := by
  calc ∑ i ∈ s, c i * er ((2 * a i) ^ 3) ≤ ∑ i ∈ s, ∫⁻ y in ball (x i) (a i), φ y := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← ball_vol (x i) (ha i hi), ← setLIntegral_const]
        exact setLIntegral_mono' (ball_meas _ _) fun y hy => hφ i hi y hy
    _ = ∫⁻ y in ⋃ i ∈ s, ball (x i) (a i), φ y := by
        rw [lintegral_biUnion_finset (fun i hi j hj hne => hd i hi j hj hne) fun i _ => ball_meas _ _]
    _ ≤ _ := lintegral_mono_set (Set.iUnion₂_subset hU)

theorem boxSet_eq (Q : Box) : boxSet Q = Set.Icc ((Q.x1 : ℝ) - 1 / 2) (Q.x1 + Q.L1 - 1 / 2) ×ˢ
    (Set.Icc ((Q.x2 : ℝ) - 1 / 2) (Q.x2 + Q.L2 - 1 / 2) ×ˢ Set.Icc Q.t0 Q.t1) := by
  ext y; simp only [boxSet, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc]; tauto
theorem boxSet_vol (Q : Box) : volume (boxSet Q) = er Q.vol := by
  have := Q.hlen
  rw [boxSet_eq, vol3, Real.volume_Icc, Real.volume_Icc, Real.volume_Icc]
  have a : (Q.x1 : ℝ) + Q.L1 - 1 / 2 - (Q.x1 - 1 / 2) = Q.L1 := by ring
  have b : (Q.x2 : ℝ) + Q.L2 - 1 / 2 - (Q.x2 - 1 / 2) = Q.L2 := by ring
  have c : Q.t1 - Q.t0 = Q.len := by unfold Box.t1; ring
  rw [a, b, c, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  unfold Box.vol; congr 1; ring

/-- from a list with `Pairwise` to an index set -/
theorem list_sum_fin {α : Type*} (l : List α) (f : α → ℝ) : (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  rw [← List.sum_ofFn]; congr 1
  conv_lhs => rw [← List.ofFn_get l]
  rw [List.map_ofFn]; rfl
theorem list_disj {l : List Flag} (h : l.Pairwise fun F F' => Disjoint (ball F.x (16 * F.r)) (ball F'.x (16 * F'.r))) (i j : Fin l.length)
    (hne : i ≠ j) : Disjoint (ball (l.get i).x (16 * (l.get i).r)) (ball (l.get j).x (16 * (l.get j).r)) := by
  rw [List.pairwise_iff_get] at h
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact h i j h'
  · exact (h j i h').symm

/-- `x^{3/2} ≤ x^3` for `x ≥ 1` -/
theorem r32_le {x : ℝ} (h : 1 ≤ x) : x ^ (3 / 2 : ℝ) ≤ x ^ 3 := by
  calc x ^ (3 / 2 : ℝ) ≤ x ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by norm_num)
    _ = x ^ 3 := by norm_cast

/-- rewards of a family with reserved balls in `Q` add up to at most `|Q|` (end of the proof of B.8) -/
theorem reward_le {Q : Box} {Fl : List Flag} (h1 : ∀ F ∈ Fl, 1 ≤ F.r ∧ F.rho ≤ 2) (h2 : ∀ F ∈ Fl, ball F.x (16 * F.r) ⊆ boxSet Q)
    (h3 : Fl.Pairwise fun F F' => Disjoint (ball F.x (16 * F.r)) (ball F'.x (16 * F'.r))) :
    (Fl.map fun F => F.rho * F.r ^ (3 / 2 : ℝ)).sum ≤ Q.vol := by
  have v0 : 0 ≤ Q.vol := by unfold Box.vol; have := Q.hlen; positivity
  have h := pack (Finset.univ : Finset (Fin Fl.length)) (fun i => (Fl.get i).x) (fun i => 16 * (Fl.get i).r) (fun _ => 1) (boxSet Q) (fun _ => 1)
    (fun i _ => by have := (h1 _ (Fl.get_mem i)).1; linarith) (fun i _ j _ hne => list_disj h3 i j hne) (fun i _ => h2 _ (Fl.get_mem i)) (fun _ _ _ _ => le_rfl)
  simp only [one_mul, lintegral_one, Measure.restrict_apply_univ, boxSet_vol] at h
  have e : ∑ i : Fin Fl.length, er ((2 * (16 * (Fl.get i).r)) ^ 3) = er (∑ i : Fin Fl.length, (2 * (16 * (Fl.get i).r)) ^ 3) := by
    rw [er, ENNReal.ofReal_sum_of_nonneg]
    intro i _; have := (h1 _ (Fl.get_mem i)).1; positivity
  rw [e] at h
  rw [list_sum_fin]
  refine (Finset.sum_le_sum fun i _ => ?_).trans ((ENNReal.ofReal_le_ofReal_iff v0).1 h)
  obtain ⟨a, b⟩ := h1 _ (Fl.get_mem i)
  have := r32_le a
  have p : 0 ≤ (Fl.get i).r ^ (3 / 2 : ℝ) := by positivity
  have q : 0 < (Fl.get i).r ^ 3 := by positivity
  calc _ ≤ 2 * (Fl.get i).r ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right b p
    _ ≤ (2 * (16 * (Fl.get i).r)) ^ 3 := by nlinarith

#print axioms reward_le
end FH.BR
