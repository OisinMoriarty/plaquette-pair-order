/-
FH.KG_Phi: B.7(1) for a division WITHOUT connected supports: only `Φ_∅ = 0` is used (`NoE`). A support that is not strictly inside one piece has diameter at least the depth of each of its cells, so the factor
`(1 + diam X)^6` of (A1) pays for the sum over the depth; the loss is `40 ε₀ m²` per piece of side `m` (`cutb_noe`). No axioms, no `sorry`.
-/
import FH.KG_Cells
import FH.Q_Empty
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace FH.KG
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG
theorem sq_sum (n : ℕ) : ∑ k ∈ Finset.range n, (((1 + k : ℝ)) ^ 2)⁻¹ ≤ 2 - 1 / n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos n with rfl | h
    · norm_num
    · have h0 : (0 : ℝ) < n := by exact_mod_cast h
      have : (((1 + n : ℝ)) ^ 2)⁻¹ ≤ 1 / n - 1 / (n + 1 : ℕ) := by
        push_cast
        rw [div_sub_div _ _ h0.ne' (by positivity), inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
/-- weight of the depth -/
def wt (n : ℤ) : ℝ := ((1 + (n.toNat : ℝ)) ^ 2)⁻¹
theorem wt_nn (n : ℤ) : 0 ≤ wt n := by unfold wt; positivity
theorem wt_lo (a : ℤ) (n : ℕ) : ∑ z ∈ Finset.Ico a (a + n), wt (z - a) ≤ 2 := by
  have e : ∑ z ∈ Finset.Ico a (a + n), wt (z - a) = ∑ k ∈ Finset.range n, (((1 + k : ℝ)) ^ 2)⁻¹ := by
    symm
    refine Finset.sum_nbij' (fun k : ℕ => a + k) (fun z => (z - a).toNat) ?_ ?_ ?_ ?_ ?_
    · intro k hk; have := Finset.mem_range.1 hk; exact Finset.mem_Ico.2 ⟨by dsimp only; omega, by dsimp only; omega⟩
    · intro z hz; have := Finset.mem_Ico.1 hz; exact Finset.mem_range.2 (by dsimp only; omega)
    · intro k _; simp
    · intro z hz; have := Finset.mem_Ico.1 hz; dsimp only; omega
    · intro k _; simp [wt]
  rw [e]; refine (sq_sum n).trans ?_
  have : (0 : ℝ) ≤ 1 / n := by positivity
  linarith
theorem wt_hi (a : ℤ) (n : ℕ) : ∑ z ∈ Finset.Ico a (a + n), wt (a + n - 1 - z) ≤ 2 := by
  refine le_trans (le_of_eq ?_) (wt_lo a n)
  refine Finset.sum_nbij' (fun z => a + (a + n - 1) - z) (fun z => a + (a + n - 1) - z) ?_ ?_ ?_ ?_ ?_
  · intro z hz; have := Finset.mem_Ico.1 hz; exact Finset.mem_Ico.2 ⟨by dsimp only; omega, by dsimp only; omega⟩
  · intro z hz; have := Finset.mem_Ico.1 hz; exact Finset.mem_Ico.2 ⟨by dsimp only; omega, by dsimp only; omega⟩
  · intro z _; dsimp only; omega
  · intro z _; dsimp only; omega
  · intro z _; congr 1; ring
/-- the cells of a cube of side `m` (all cells that meet it) -/
def cel (Q : Box) (m : ℕ) : Finset Cell := (Finset.Ico Q.x1 (Q.x1 + m) ×ˢ Finset.Ico Q.x2 (Q.x2 + m)) ×ˢ Finset.Ico ⌊Q.t0⌋ (⌊Q.t0⌋ + (m + 1 : ℕ))
/-- sum over the six faces of the weights of the distances -/
def dw (Q : Box) (m : ℕ) (z : Cell) : ℝ := wt (z.1.1 - Q.x1) + wt (Q.x1 + m - 1 - z.1.1) + wt (z.1.2 - Q.x2) + wt (Q.x2 + m - 1 - z.1.2) + wt (z.2 - ⌊Q.t0⌋) + wt (⌊Q.t0⌋ + (m + 1 : ℕ) - 1 - z.2)
theorem dw_nn (Q : Box) (m : ℕ) (z : Cell) : 0 ≤ dw Q m z := by 
  have n1 := wt_nn (z.1.1 - Q.x1); have n2 := wt_nn (Q.x1 + m - 1 - z.1.1); have n3 := wt_nn (z.1.2 - Q.x2); have n4 := wt_nn (Q.x2 + m - 1 - z.1.2)
  have n5 := wt_nn (z.2 - ⌊Q.t0⌋); have n6 := wt_nn (⌊Q.t0⌋ + (m + 1 : ℕ) - 1 - z.2)
  unfold dw; linarith
theorem dw_sum (Q : Box) {m : ℕ} (hm : 0 < m) : ∑ z ∈ cel Q m, dw Q m z ≤ 20 * (m : ℝ) ^ 2 := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have c : ∀ (a : ℤ) (n : ℕ), ((Finset.Ico a (a + n)).card : ℝ) = n := fun a n => by simp
  unfold dw cel
  simp only [Finset.sum_add_distrib]
  have s1 := wt_lo Q.x1 m; have s2 := wt_hi Q.x1 m; have s3 := wt_lo Q.x2 m; have s4 := wt_hi Q.x2 m
  have s5 := wt_lo ⌊Q.t0⌋ (m + 1); have s6 := wt_hi ⌊Q.t0⌋ (m + 1)
  have A : ∀ f : ℤ → ℝ, ∑ z ∈ Finset.Ico Q.x1 (Q.x1 + m), f z ≤ 2 → ∑ z ∈ (Finset.Ico Q.x1 (Q.x1 + m) ×ˢ Finset.Ico Q.x2 (Q.x2 + m)) ×ˢ Finset.Ico ⌊Q.t0⌋ (⌊Q.t0⌋ + (m + 1 : ℕ)), f z.1.1 ≤ 4 * (m : ℝ) ^ 2 := fun f h => by
    rw [Finset.sum_product, Finset.sum_product]
    simp only [Finset.sum_const, nsmul_eq_mul, c]
    rw [← Finset.mul_sum, ← Finset.mul_sum]; push_cast
    have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ m * (m + 1) by positivity)
    nlinarith
  have B : ∀ f : ℤ → ℝ, ∑ z ∈ Finset.Ico Q.x2 (Q.x2 + m), f z ≤ 2 → ∑ z ∈ (Finset.Ico Q.x1 (Q.x1 + m) ×ˢ Finset.Ico Q.x2 (Q.x2 + m)) ×ˢ Finset.Ico ⌊Q.t0⌋ (⌊Q.t0⌋ + (m + 1 : ℕ)), f z.1.2 ≤ 4 * (m : ℝ) ^ 2 := fun f h => by
    rw [Finset.sum_product, Finset.sum_product]
    simp only [Finset.sum_const, nsmul_eq_mul, c]
    rw [← Finset.mul_sum]; push_cast
    have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ m * (m + 1) by positivity)
    nlinarith
  have C : ∀ f : ℤ → ℝ, ∑ z ∈ Finset.Ico ⌊Q.t0⌋ (⌊Q.t0⌋ + (m + 1 : ℕ)), f z ≤ 2 → ∑ z ∈ (Finset.Ico Q.x1 (Q.x1 + m) ×ˢ Finset.Ico Q.x2 (Q.x2 + m)) ×ˢ Finset.Ico ⌊Q.t0⌋ (⌊Q.t0⌋ + (m + 1 : ℕ)), f z.2 ≤ 2 * (m : ℝ) ^ 2 := fun f h => by
    rw [Finset.sum_product, Finset.sum_product]
    simp only [Finset.sum_const, nsmul_eq_mul, c]
    have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ m * m by positivity)
    nlinarith
  have a1 := A _ s1; have a2 := A _ s2; have a3 := B _ s3; have a4 := B _ s4; have a5 := C _ s5; have a6 := C _ s6
  linarith
/-- **depth against diameter**: a set with the cell `z` of the cube that is not strictly inside it -/
theorem depth {Q : Box} {m : ℕ} (hm : 0 < m) (h1 : Q.L1 = m) (h2 : Q.L2 = m) (h3 : Q.len = m) {X : Finset Cell} {z : Cell} (hz : z ∈ X) (hc : cm Q z) (hn : ¬ Str Q X) :
    z ∈ cel Q m ∧ 1 ≤ (1 + (cdiam X : ℝ)) ^ 6 * dw Q m z := by
  obtain ⟨c1, c2, c3⟩ := hc
  rw [mem_s, h1, h2] at c1
  have t1 : Q.t1 = Q.t0 + m := by unfold Box.t1; rw [h3]
  have ft : ⌊Q.t1⌋ = ⌊Q.t0⌋ + m := by rw [t1, Int.floor_add_natCast]
  have b1 : ⌊Q.t0⌋ < z.2 + 1 := by rw [Int.floor_lt]; push_cast; exact c2
  have b2 : z.2 ≤ ⌊Q.t1⌋ := Int.le_floor.2 c3.le
  refine ⟨Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_Ico.2 c1.1, Finset.mem_Ico.2 c1.2⟩, Finset.mem_Ico.2 ⟨by omega, by push_cast; omega⟩⟩, ?_⟩
  unfold Str at hn; push_neg at hn
  obtain ⟨w, hw, hn⟩ := hn
  have dd : cdist z w ≤ cdiam X := (Finset.le_sup (f := fun z' => cdist z z') hw).trans (Finset.le_sup (f := fun z => X.sup fun z' => cdist z z') hz)
  have d1 : (z.1.1 - w.1.1).natAbs ≤ cdiam X := le_trans ((le_max_left _ _).trans (le_max_left _ _)) dd
  have d2 : (z.1.2 - w.1.2).natAbs ≤ cdiam X := le_trans ((le_max_right _ _).trans (le_max_left _ _)) dd
  have d3 : (z.2 - w.2).natAbs ≤ cdiam X := le_trans (le_max_right _ _) dd
  -- one of the six distances is at most the diameter
  have fin : ∀ n : ℤ, n.toNat ≤ cdiam X → 1 ≤ (1 + (cdiam X : ℝ)) ^ 6 * wt n := fun n h => by
    have h' : (n.toNat : ℝ) ≤ cdiam X := by exact_mod_cast h
    unfold wt
    rw [← div_eq_mul_inv, one_le_div (by positivity)]
    calc (1 + (n.toNat : ℝ)) ^ 2 ≤ (1 + (cdiam X : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ ≤ (1 + (cdiam X : ℝ)) ^ 6 := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (cdiam X)]) (by norm_num)
  have p6 : 0 ≤ (1 + (cdiam X : ℝ)) ^ 6 := by positivity
  have alt : (z.1.1 - Q.x1).toNat ≤ cdiam X ∨ (Q.x1 + m - 1 - z.1.1).toNat ≤ cdiam X ∨ (z.1.2 - Q.x2).toNat ≤ cdiam X ∨ (Q.x2 + m - 1 - z.1.2).toNat ≤ cdiam X ∨ (z.2 - ⌊Q.t0⌋).toNat ≤ cdiam X ∨
      (⌊Q.t0⌋ + (m + 1 : ℕ) - 1 - z.2).toNat ≤ cdiam X := by
    by_cases hs : w.1 ∈ Q.sites
    · obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := hn hs
      by_cases c : Q.t0 < t
      · have := ht c
        have e : ⌊Q.t1⌋ < w.2 + 1 := by rw [Int.floor_lt]; push_cast; linarith
        push_cast; omega
      · have e : w.2 ≤ ⌊Q.t0⌋ := Int.le_floor.2 (by linarith)
        omega
    · rw [mem_s, h1, h2] at hs; omega
  have n1 := wt_nn (z.1.1 - Q.x1); have n2 := wt_nn (Q.x1 + m - 1 - z.1.1); have n3 := wt_nn (z.1.2 - Q.x2); have n4 := wt_nn (Q.x2 + m - 1 - z.1.2)
  have n5 := wt_nn (z.2 - ⌊Q.t0⌋); have n6 := wt_nn (⌊Q.t0⌋ + (m + 1 : ℕ) - 1 - z.2)
  unfold dw
  rcases alt with h | h | h | h | h | h <;> exact (fin _ h).trans (mul_le_mul_of_nonneg_left (by linarith) p6)
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
open Classical in
/-- weighted version of `supp_sum` -/
theorem supp_wsum {ε : ℝ} {β : Finset Cell → ℝ} (h0 : ∀ X, 0 ≤ β X) (h : ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) → ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ ε)
    {κ : Type} (T : Finset κ) (c : κ → Cell) (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (G : Finset Cell → ℝ) (g0 : ∀ X, 0 ≤ G X) (hG : ∀ X, G X = 0 ∨ G X ≤ β X ∧ ∃ k ∈ T, c k ∈ X ∧ 1 ≤ (1 + (cdiam X : ℝ)) ^ 6 * w k) :
    Summable G ∧ ∑' X, G X ≤ (∑ k ∈ T, w k) * ε := by
  have key : ∀ S : Finset (Finset Cell), ∑ X ∈ S, G X ≤ (∑ k ∈ T, w k) * ε := fun S => by
    calc _ ≤ ∑ X ∈ S, ∑ k ∈ T, (if c k ∈ X then w k * ((1 + (cdiam X : ℝ)) ^ 6 * β X) else 0) := Finset.sum_le_sum fun X _ => by
          have nn : ∀ k ∈ T, 0 ≤ (if c k ∈ X then w k * ((1 + (cdiam X : ℝ)) ^ 6 * β X) else 0) := fun k _ => by
            split_ifs
            · exact mul_nonneg (hw k) (mul_nonneg (by positivity) (h0 X))
            · exact le_rfl
          rcases hG X with h | ⟨h1, k, hk, h2, h3⟩
          · rw [h]; exact Finset.sum_nonneg nn
          · refine le_trans ?_ (Finset.single_le_sum nn hk)
            rw [if_pos h2]
            calc G X ≤ 1 * β X := by rw [one_mul]; exact h1
              _ ≤ ((1 + (cdiam X : ℝ)) ^ 6 * w k) * β X := mul_le_mul_of_nonneg_right h3 (h0 X)
              _ = _ := by ring
      _ = ∑ k ∈ T, w k * ∑ X ∈ S with c k ∈ X, (1 + (cdiam X : ℝ)) ^ 6 * β X := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun X _ => by split_ifs <;> simp
      _ ≤ ∑ k ∈ T, w k * ε := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h (c k) _ fun X hX => (Finset.mem_filter.1 hX).2) (hw k)
      _ = _ := by rw [Finset.sum_mul]
  have sm := summable_of_sum_le g0 key
  exact ⟨sm, sm.tsum_le_of_sum_le key⟩
open Classical in
/-- **the potential of the box against those of the pieces, without connected supports** -/
theorem cutb_noe (D : Dv I B Q S) {P : Params} {Φ : Potential} (hΦ : PotOk P Φ) (h0 : ∀ h, Φ ∅ h = 0) {m : ℕ} (hm : 0 < m) (hB : ∀ i ∈ I, (B i).L1 = m ∧ (B i).L2 = m ∧ (B i).len = m) :
    Cutb I B Q Φ .open_ (I.card * (40 * (m : ℝ) ^ 2) * P.ε₀) := by
  intro h h' h1 _
  obtain ⟨β, b1, b2⟩ := hΦ.norm
  have b0 : ∀ X, 0 ≤ β X := fun X => (abs_nonneg _).trans (b1 X h)
  have e0 : 0 ≤ P.ε₀ := by simpa using b2 (0, 0) ∅ (by simp)
  let T : Finset (Σ _ : ι, Cell) := I.sigma fun i => cel (B i) m
  let G : Finset Cell → ℝ := fun X => if ∃ k ∈ T, k.2 ∈ X ∧ 1 ≤ (1 + (cdiam X : ℝ)) ^ 6 * dw (B k.1) m k.2 then β X else 0
  obtain ⟨s1, s2⟩ := supp_wsum b0 b2 T (fun k => k.2) (fun k => dw (B k.1) m k.2) (fun k => dw_nn _ _ _) G (fun X => by simp only [G]; split_ifs; exacts [b0 X, le_rfl]) fun X => by
    simp only [G]; split_ifs with c
    · exact Or.inr ⟨le_rfl, c⟩
    · exact Or.inl rfl
  have s3 : ∑ k ∈ T, dw (B k.1) m k.2 ≤ I.card * (20 * (m : ℝ) ^ 2) := by
    rw [Finset.sum_sigma]
    refine (Finset.sum_le_sum fun i _ => dw_sum (B i) hm).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [phi_eqQ]; simp only [phi_eqQ]
  rw [← Summable.tsum_finsetSum fun i _ => sl_sumQ hΦ (B i) .open_ _, ← (sl_sumQ hΦ Q .open_ _).tsum_sub (summable_sum fun i _ => sl_sumQ hΦ (B i) .open_ _)]
  have key : ∀ X, |(if sel Q .open_ X then (1 : ℝ) else 0) * Φ X (hst .open_ h) - ∑ i ∈ I, (if sel (B i) .open_ X then (1 : ℝ) else 0) * Φ X (hst .open_ (h' i))| ≤ 2 * G X := by
    intro X
    have gn : 0 ≤ G X := by simp only [G]; split_ifs; exacts [b0 X, le_rfl]
    rcases X.eq_empty_or_nonempty with rfl | hX
    · simp only [h0, mul_zero, Finset.sum_const_zero, sub_self, abs_zero]; linarith
    by_cases hi : ∃ i ∈ I, Str (B i) X
    · obtain ⟨i, hi, st⟩ := hi
      have stQ := D.str hi st
      rw [Finset.sum_eq_single_of_mem i hi fun j hj hne => by rw [if_neg (show ¬ sel (B j) .open_ X from fun h => hne (D.one hj hi hX h st.inside)), zero_mul]]
      rw [if_pos (stQ.selQ hX), if_pos (st.selQ hX), one_mul, one_mul]
      rw [show Φ X (hst .open_ h) = Φ X (hst .open_ (h' i)) from hΦ.reads X h (h' i) (h1 i hi X st), sub_self, abs_zero]; linarith
    push_neg at hi
    by_cases hq : Q.inside X
    · obtain ⟨z, hz⟩ := hX
      obtain ⟨i, hi', hcm⟩ := D.cm (ins_cm hq hz)
      obtain ⟨g1, g2, g3⟩ := hB i hi'
      obtain ⟨d1, d2⟩ := depth hm g1 g2 g3 hz hcm (hi i hi')
      have gX : G X = β X := if_pos ⟨⟨i, z⟩, Finset.mem_sigma.2 ⟨hi', d1⟩, hz, d2⟩
      have a1 : |(if sel Q .open_ X then (1 : ℝ) else 0) * Φ X (hst .open_ h)| ≤ β X := by
        split_ifs
        · rw [one_mul]; exact b1 _ _
        · simpa using b0 X
      have a2 : |∑ i ∈ I, (if sel (B i) .open_ X then (1 : ℝ) else 0) * Φ X (hst .open_ (h' i))| ≤ β X := by
        by_cases hj : ∃ i ∈ I, (B i).inside X
        · obtain ⟨i, hi, hin⟩ := hj
          rw [Finset.sum_eq_single_of_mem i hi fun j hj hne => by rw [if_neg (show ¬ sel (B j) .open_ X from fun h => hne (D.one hj hi ⟨z, hz⟩ h hin)), zero_mul]]
          rw [if_pos (show sel (B i) .open_ X from hin), one_mul]; exact b1 _ _
        · push_neg at hj
          rw [Finset.sum_eq_zero fun i h => by rw [if_neg (show ¬ sel (B i) .open_ X from hj i h), zero_mul], abs_zero]; exact b0 X
      rw [gX]
      calc _ ≤ _ := abs_sub _ _
        _ ≤ 2 * β X := by linarith
    · have g2 : ∀ i ∈ I, ¬ sel (B i) .open_ X := fun i h h6 => hq fun z hz => by
        obtain ⟨c1, c2⟩ := (show (B i).inside X from h6) z hz
        exact ⟨(D.sub i h).1 c1, fun t ht => ⟨(D.sub i h).2.1.trans (c2 ht).1, (c2 ht).2.trans (D.sub i h).2.2⟩⟩
      rw [if_neg (show ¬ sel Q .open_ X from hq), Finset.sum_eq_zero fun i h => by rw [if_neg (g2 i h), zero_mul], zero_mul, sub_zero, abs_zero]; linarith
  have sd := Summable.of_nonneg_of_le (fun X => abs_nonneg _) key (s1.mul_left 2)
  calc _ ≤ ∑' X, |(if sel Q .open_ X then (1 : ℝ) else 0) * Φ X (hst .open_ h) - ∑ i ∈ I, (if sel (B i) .open_ X then (1 : ℝ) else 0) * Φ X (hst .open_ (h' i))| := by
        have := norm_tsum_le_tsum_norm (f := fun X => (if sel Q .open_ X then (1 : ℝ) else 0) * Φ X (hst .open_ h) - ∑ i ∈ I, (if sel (B i) .open_ X then (1 : ℝ) else 0) * Φ X (hst .open_ (h' i))) (by simpa only [Real.norm_eq_abs] using sd)
        simpa only [Real.norm_eq_abs] using this
    _ ≤ ∑' X, 2 * G X := sd.tsum_le_tsum key (s1.mul_left 2)
    _ = 2 * ∑' X, G X := tsum_mul_left
    _ ≤ _ := by have := mul_le_mul_of_nonneg_right s3 e0; nlinarith
end FH.KG
#print axioms FH.KG.cutb_noe
