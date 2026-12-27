/-
FH.SH_Sum: sums over the tiles below a fixed level `e`: a function of the ancestor of level `e` (`sum_anc`), and the two geometric sums of the "added squared trace cost" of Lemma D.20 (l. 3509 of v27). No axioms, no `sorry`.
-/
import FH.D_Cite
import FH.SH_Iter
open Filter Topology
noncomputable section
namespace FH.QG.SH
open FH
/-- the ancestor of level `e` -/
def anc (e : ℕ) (T : Tile) : Tile := ⟨T.f, e, T.k1 / 2 ^ (T.j - e), T.k2 / 2 ^ (T.j - e)⟩
theorem sum_anc (e i : ℕ) {g : Tile → ℝ} (hg : ∀ T, 0 ≤ g T) : ∑ T ∈ tilesAt (e + i), g (anc e T) ≤ 4 ^ i * ∑ A ∈ tilesAt e, g A := by
  classical
  have mp : ∀ T ∈ tilesAt (e + i), anc e T ∈ tilesAt e := fun T hT => by
    obtain ⟨h0, h1, h2⟩ := mem_tilesAt_D.1 hT
    exact anc_mem (j₀ := e) (T := T) ⟨by rw [h0]; exact h1, by rw [h0]; exact h2⟩ (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to mp, Finset.mul_sum]
  refine Finset.sum_le_sum fun A hA => ?_
  have h1 : ∑ T ∈ (tilesAt (e + i)).filter (fun T => anc e T = A), g (anc e T) = ∑ T ∈ (tilesAt (e + i)).filter (fun T => anc e T = A), g A :=
    Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.1 hT).2]
  rw [h1, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hg A)
  have hc : ((tilesAt (e + i)).filter (fun T => anc e T = A)).card ≤ (Finset.range (2 ^ i) ×ˢ Finset.range (2 ^ i)).card := by
    refine Finset.card_le_card_of_injOn (fun T => (T.k1 % 2 ^ i, T.k2 % 2 ^ i)) (fun T _ => ?_) fun T hT T' hT' h => ?_
    · simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]; exact ⟨Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity)⟩
    · obtain ⟨a1, a2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hT); obtain ⟨b1, b2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hT')
      have a0 := (mem_tilesAt_D.1 a1).1; have b0 := (mem_tilesAt_D.1 b1).1
      have he := a2.trans b2.symm
      obtain ⟨f, j, k, l⟩ := T; obtain ⟨f', j', k', l'⟩ := T'
      simp only at a0 b0 h; subst a0; subst b0
      simp only [anc, Tile.mk.injEq, true_and, Nat.add_sub_cancel_left] at he
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, e1, e2⟩ := he
      have m1 := Nat.div_add_mod k (2 ^ i); have m2 := Nat.div_add_mod k' (2 ^ i); have m3 := Nat.div_add_mod l (2 ^ i); have m4 := Nat.div_add_mod l' (2 ^ i)
      rw [e1, h.1] at m1; rw [e2, h.2] at m3
      rw [← m1, ← m3, m2, m4]
  rw [Finset.card_product, Finset.card_range] at hc
  have : (4 : ℝ) ^ i = ((2 ^ i * 2 ^ i : ℕ) : ℝ) := by push_cast; rw [← mul_pow]; norm_num
  rw [this]; exact_mod_cast hc
theorem geom2 (n : ℕ) : ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ i ≤ 2 := by
  have : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ i = 2 - 2 * (1 / 2) ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [this]; have : (0:ℝ) < (1 / 2) ^ n := by positivity
  linarith
theorem allT_sub {B : ℕ} {Q : Box} {e : ℕ} : (allTiles B Q).filter (fun T => e ≤ T.j) ⊆ (Finset.range (lastLevel B Q.s + 1)).biUnion fun i => tilesAt (e + i) := fun T hT => by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
  obtain ⟨h3, h4⟩ := mem_allTiles h1
  exact Finset.mem_biUnion.2 ⟨T.j - e, Finset.mem_range.2 (by omega), by rwa [Nat.add_sub_cancel' h2]⟩
/-- the added squared trace cost of the equal splits -/
theorem split_cost {B : ℕ} {Q : Box} {e : ℕ} {F : Tile → ℝ} (h0 : 0 < Q.s) : ∑ T ∈ (allTiles B Q).filter (fun T => e ≤ T.j), F (anc e T) ^ 2 / 16 ^ (T.j - e) / T.width Q ≤ 2 * ∑ A ∈ tilesAt e, F A ^ 2 / A.width Q := by
  classical
  have nn : ∀ T : Tile, 0 ≤ F (anc e T) ^ 2 / 16 ^ (T.j - e) / T.width Q := fun T => by unfold Tile.width; positivity
  refine (Finset.sum_le_sum_of_subset_of_nonneg allT_sub fun T _ _ => nn T).trans ?_
  rw [Finset.sum_biUnion fun a _ b _ hab => Finset.disjoint_left.2 fun T h1 h2 => hab (by have := (mem_tilesAt_D.1 h1).1; have := (mem_tilesAt_D.1 h2).1; omega)]
  have key : ∀ i, ∑ T ∈ tilesAt (e + i), F (anc e T) ^ 2 / 16 ^ (T.j - e) / T.width Q ≤ (1 / 2) ^ i * ∑ A ∈ tilesAt e, F A ^ 2 / A.width Q := fun i => by
    have h1 : ∀ T ∈ tilesAt (e + i), F (anc e T) ^ 2 / 16 ^ (T.j - e) / T.width Q = (1 / 8) ^ i * (F (anc e T) ^ 2 / (anc e T).width Q) := fun T hT => by
      have hj := (mem_tilesAt_D.1 hT).1
      unfold Tile.width; rw [hj, show (anc e T).j = e from rfl, Nat.add_sub_cancel_left, pow_add]
      have : (16 : ℝ) ^ i = 8 ^ i * 2 ^ i := by rw [← mul_pow]; norm_num
      rw [this, one_div, inv_pow]; field_simp
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have h2 := sum_anc e i (g := fun A => F A ^ 2 / A.width Q) fun A => by unfold Tile.width; positivity
    calc _ ≤ (1 / 8 : ℝ) ^ i * (4 ^ i * ∑ A ∈ tilesAt e, F A ^ 2 / A.width Q) := by gcongr
      _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
  refine (Finset.sum_le_sum fun i _ => key i).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (geom2 _) (Finset.sum_nonneg fun A _ => by unfold Tile.width; positivity)
/-- one unit on every tile costs `O(D²)` -/
theorem unit_cost {B : ℕ} {Q : Box} (hB : 1 ≤ B) (hs : (B : ℝ) ≤ Q.s) : ∑ T ∈ allTiles B Q, 1 / T.width Q ≤ 12 * Q.s ^ 2 := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h0 : 0 < Q.s := by linarith
  have key := sum_allTiles_le (B := B) (Q := Q) (fun j => 1 / (Q.s / 2 ^ j)) fun j => by positivity
  refine key.trans ?_
  have : ∀ j ∈ Finset.range (lastLevel B Q.s + 1), 6 * (4 : ℝ) ^ j * (1 / (Q.s / 2 ^ j)) = 6 / Q.s * 8 ^ j := fun j _ => by
    have : (8 : ℝ) ^ j = 4 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
    rw [this]; field_simp
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  have h1 := two_pow_lastLevel_le (Q := Q) (by omega : 0 < B) hs
  have h2 : (2 : ℝ) ^ lastLevel B Q.s ≤ Q.s := h1.trans (div_le_self h0.le hB1)
  have h3 : (8 : ℝ) ^ lastLevel B Q.s = (2 ^ lastLevel B Q.s) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc _ ≤ 6 / Q.s * (2 * 8 ^ lastLevel B Q.s) := by gcongr; exact geom8 _
    _ ≤ 6 / Q.s * (2 * Q.s ^ 3) := by rw [h3]; gcongr
    _ = _ := by field_simp; ring
end FH.QG.SH
