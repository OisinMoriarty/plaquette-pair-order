/-
  The port totals of Operation B. A constant target is prescribed on the
  faces of the repeated block. Only the inherited faces can have initial
  error. Its propagation to the free faces costs at most 36 n² times the
  error per face plus one unit of integer rounding.
-/
import FH.SH_Balance
noncomputable section
namespace FH.QG.SH.B
open FH FH.Fin FH.QF Finset
variable {n : ℕ} {u : N3} {G : Type*} [AddCommGroup G]

theorem outer_fixed {d : Fin 3} (h : u d = 0 ∨ u d = n) : ¬ free n d u := by
  intro hf
  obtain ⟨hp, -, hs⟩ := (free_iff n d u).1 hf
  have := (mem_skin.1 hs).1 d
  omega

theorem interior_not_free {d : Fin 3} (h : u ∈ inner n) : ¬ free n d u ∧ ¬ free n d (nx d u) :=
  ⟨fun hf => (mem_sdiff.1 ((free_iff n d u).1 hf).2.2).2 h,
   fun hf => (mem_sdiff.1 (mem_seams.1 ((free_nx n d u).1 hf)).1).2 h⟩

/-- Leave both the given outer table and the constant block table as
constraints. The extension can vary exactly the free faces. -/
def Matches (n : ℕ) (B : Fin 3 → N3 → G) (J : Fin 3 → G) (F : Fin 3 → N3 → G) : Prop :=
  (∀ d u, u d = 0 ∨ u d = n → F d u = B d u) ∧
  (∀ d u, u ∈ inner n → F d u = J d ∧ F d (nx d u) = J d) ∧
  ∀ u ∈ skin n, ofl F u = 0

omit [AddCommGroup G] in
theorem ext_inner (B : Fin 3 → N3 → G) (J : Fin 3 → G) (hu : u ∈ inner n) (d : Fin 3) :
    ext3 n B (fun e => J e.1) d u = J d ∧ ext3 n B (fun e => J e.1) d (nx d u) = J d := by
  have := mem_inner.1 hu d
  unfold ext3
  rw [nx_s, if_neg (show ¬ (u d = 0 ∨ u d = n) by omega), if_neg (show ¬ (u d + 1 = 0 ∨ u d + 1 = n) by omega)]
  exact ⟨rfl, rfl⟩

theorem table_sum (hn : 0 < n) (B : Fin 3 → N3 → G) (J : Fin 3 → G)
    (hB : ∑ u ∈ cel n, obd n B u = 0) : ∑ u ∈ skin n, ofl (ext3 n B (fun e => J e.1)) u = 0 := by
  refine skin_sum _ ?_ ?_
  · rw [sum_congr rfl (fun u hu => ofl_ext B (fun e => J e.1) hu), sum_add_distrib, hB,
      sum_dv (conn3 hn).hs (conn3 hn).ht, add_zero]
  · exact sum_eq_zero fun u hu => sum_eq_zero fun d _ => by
      rw [(ext_inner B J hu d).1, (ext_inner B J hu d).2, sub_self]

theorem matches_of (B : Fin 3 → N3 → G) (J : Fin 3 → G) {F : Fin 3 → N3 → G}
    (h : ∀ d u, ¬ free n d u → F d u = ext3 n B (fun e => J e.1) d u)
    (h0 : ∀ u ∈ skin n, ofl F u = 0) : Matches n B J F := by
  refine ⟨fun d u hu => (h _ _ (outer_fixed hu)).trans (if_pos hu), fun d u hu => ?_, h0⟩
  rw [h _ _ (interior_not_free hu).1, h _ _ (interior_not_free hu).2]
  exact ext_inner B J hu d

theorem table_par (hn : 0 < n) (B : Fin 3 → N3 → ZMod 2) (J : Fin 3 → ZMod 2)
    (hB : ∑ u ∈ cel n, obd n B u = 0) : ∃ F, Matches n B J F := by
  obtain ⟨F, hf, hb⟩ := skin_par hn _ (table_sum hn B J hB)
  exact ⟨F, matches_of B J hf hb⟩

theorem table_int (hn : 2 ≤ n) (B : Fin 3 → N3 → ℤ) (J : Fin 3 → ℤ)
    (hB : ∑ u ∈ cel n, obd n B u = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hfix : ∀ d u, (∀ j ≠ d, u j < n) → u d = 0 ∨ u d = n → |(B d u : ℝ) - J d| ≤ δ) :
    ∃ F, Matches n B J F ∧
      ∀ d u, incident n d u → |(F d u : ℝ) - J d| ≤ 1 + 36 * n ^ 2 * δ := by
  let A : Fin 3 → N3 → ℝ := fun d _ => J d
  have hA : ∀ u ∈ skin n, ofl A u = 0 := fun u _ => by simp [ofl, A]
  have h0 : 0 < n := by omega
  have h : ∀ d u, incident n d u → ¬ free n d u →
      |((ext3 n B (fun e => J e.1) d u : ℤ) : ℝ) - A d u| ≤ δ := by
    intro d u hu _
    unfold ext3 A
    split_ifs with h
    · refine hfix d u ?_ h
      intro j hj
      rcases hu with h | ⟨v, hv, rfl⟩
      · exact (mem_skin.1 h).1 j
      · rw [nx_n hj]; exact (mem_skin.1 hv).1 j
    · simpa using hδ
  obtain ⟨F, hf, hb, herr⟩ := skin_int hn A hA _ (table_sum h0 B J hB) hδ h
  exact ⟨F, matches_of B J hf hb, herr⟩

#print axioms table_int
#print axioms table_par
end FH.QG.SH.B
