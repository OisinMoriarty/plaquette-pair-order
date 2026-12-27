/-
FH.HY_H13c: (1) Lemma H.11 REDUCED to its pointwise bounds `H11pt` (first sentence of the lemma): the `ℓ²` bounds on annuli, the dyadic sums and the telescoping clause are PROVED (`H_11_pt`).
(2) The closing arithmetic of Theorem H.13: `H13x_items` derives `H13x` from the item-level statement `CovItems`.
READ THIS: `CovItems` is a bookkeeping statement.  It records the outcome of (H22), H.7, (H19) and items 1 to 11 as numbers; the probed path model (kernels of Lemmas H.6 to H.10, H.12) is NOT encoded here, so `CovItems` is not a substitute for those lemmas.
No axioms, no `sorry`.
-/
import FH.HY_H13b
import FH.HX_XV
import FH.HX_XZA
import FH.HY_Prof
open MeasureTheory Matrix FH.HI FH.HR FH.HX FH.HX.Pm
open scoped ComplexConjugate
set_option linter.all false
noncomputable section
namespace FH.HY
section pt
/-- NAMED: the pointwise bounds of Lemma H.11 (its first sentence), exactly the hypotheses of the text -/
def H11pt (ℓ : ℝ × ℝ → ℝ) : Prop := ∀ K : ℕ, ∃ C : ℝ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → ∀ (p : HI.Site L) (u : ℝ), PU p u → ∀ (i : Link L) (x : HI.Site L), let r : ℝ := 1 + dinf (i.1 - x)
      ‖fgt ℓ (u^8) i x‖ ≤ C * r⁻¹ * (1 + u^8 * r)^(-(K:ℤ)) ∧
      ∀ j, ‖fgt ℓ (u^8) i (x + e1 L j) - fgt ℓ (u^8) i x‖ ≤ C * (r^2)⁻¹ * (1 + u^8 * r)^(-(K:ℤ))
variable {L : ℕ} [NeZero L]
lemma card_dinf (m : ℕ) : (Finset.univ.filter fun q : HI.Site L => dinf q ≤ m).card ≤ (2 * m + 1)^2 := by
  have : (Finset.univ.filter fun q : HI.Site L => dinf q ≤ m) ⊆ (Finset.univ.filter fun k : ZMod L => (rep L k).natAbs ≤ m) ×ˢ (Finset.univ.filter fun k : ZMod L => (rep L k).natAbs ≤ m) := by
    intro q hq; have := (Finset.mem_filter.mp hq).2; unfold dinf at this
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  refine (Finset.card_le_card this).trans ?_
  rw [Finset.card_product, pow_two]; exact Nat.mul_le_mul (card_le_rep m) (card_le_rep m)
/-- number of bonds on an annulus -/
lemma ann {ϱ : ℝ} (hϱ : 1 ≤ ϱ) (y : Link L → HI.Site L) (hy : ∀ j, Function.Injective fun z => y (z, j)) (F : Link L → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, ϱ ≤ 1 + dinf (y i) → (1 + dinf (y i) : ℝ) < 2 * ϱ → F i ≤ B) : ∑ i, (if ϱ ≤ 1 + dinf (y i) ∧ (1 + dinf (y i) : ℝ) < 2 * ϱ then F i else 0) ≤ 50 * ϱ^2 * B := by
  classical
  set m := ⌊2 * ϱ⌋₊
  have hm : (m:ℝ) ≤ 2 * ϱ := Nat.floor_le (by linarith)
  have a : ∀ j : Bool, ∑ z : HI.Site L, (if ϱ ≤ 1 + dinf (y (z,j)) ∧ (1 + dinf (y (z,j)) : ℝ) < 2 * ϱ then F (z,j) else 0) ≤ 25 * ϱ^2 * B := fun j => by
    have c : ((Finset.univ.filter fun z : HI.Site L => dinf (y (z,j)) ≤ m).card : ℝ) ≤ 25 * ϱ^2 := by
      have c1 : (Finset.univ.filter fun z : HI.Site L => dinf (y (z,j)) ≤ m).card ≤ (2 * m + 1)^2 := by
        refine le_trans ?_ (card_dinf (L := L) m)
        refine Finset.card_le_card_of_injOn (fun z => y (z,j)) (fun z hz => ?_) (hy j).injOn
        simpa using hz
      have c2 : (((2 * m + 1)^2 : ℕ) : ℝ) ≤ 25 * ϱ^2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      exact (Nat.cast_le.2 c1).trans c2
    calc _ ≤ ∑ z : HI.Site L, (if dinf (y (z,j)) ≤ m then B else 0) := Finset.sum_le_sum fun z _ => by
          by_cases k : ϱ ≤ 1 + dinf (y (z,j)) ∧ (1 + dinf (y (z,j)) : ℝ) < 2 * ϱ
          · rw [if_pos k, if_pos (Nat.le_floor (by linarith [k.2]))]; exact h _ k.1 k.2
          · rw [if_neg k]; split_ifs; exacts [hB, le_rfl]
      _ = (Finset.univ.filter fun z : HI.Site L => dinf (y (z,j)) ≤ m).card * B := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right c hB
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
  have := a true; have := a false; linarith
lemma step_f {ℓ : ℝ × ℝ → ℝ} {a u C P r : ℝ} {p : HI.Site L} (i : Link L) (x : HI.Site L) (j : Bool) (hp : pinf p ≤ u) (hr : 1 ≤ r) (hP : 0 ≤ P)
    (h1 : ‖fgt ℓ a i x‖ ≤ C * r⁻¹ * P) (h2 : ‖fgt ℓ a i (x + e1 L j) - fgt ℓ a i x‖ ≤ C * (r^2)⁻¹ * P) : ‖fker ℓ a p i x - fker ℓ a p i (x + e1 L j)‖ ≤ C * (r^2)⁻¹ * P + C * r⁻¹ * P * u := by
  have e : fker ℓ a p i x - fker ℓ a p i (x + e1 L j) = -((fgt ℓ a i (x + e1 L j) - fgt ℓ a i x) * conj (HI.chi p (x + e1 L j))) + fgt ℓ a i x * (conj (HI.chi p x) - conj (HI.chi p (x + e1 L j))) := by unfold fker; ring
  have g : ‖conj (HI.chi p x) - conj (HI.chi p (x + e1 L j))‖ ≤ u := (chi_grad p ((x, j) : Link L)).trans hp
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg, norm_mul, RCLike.norm_conj, chi_n1, mul_one]; exact h2
  · rw [norm_mul]; exact mul_le_mul h1 g (norm_nonneg _) ((norm_nonneg _).trans h1)
/-- **Lemma H.11 from its pointwise bounds** -/
theorem H_11_pt {ℓ : ℝ × ℝ → ℝ} (h : H11pt ℓ) : H_11 ℓ := by
  refine H_11_of fun K => ?_
  obtain ⟨C, hC⟩ := h K
  refine ⟨8 * |C|, fun L nz ev p u hu => ?_⟩
  have u0 : 0 ≤ u ∧ pinf p ≤ u := by
    rcases hu with ⟨a, b, c⟩ | ⟨rfl, rfl⟩
    · have : 0 ≤ pinf p := le_max_of_le_left (abs_nonneg _)
      exact ⟨this.trans b, b⟩
    · refine ⟨le_rfl, le_of_eq ?_⟩
      unfold pinf pj mom co; simp [rep]
  have up := pow_nonneg u0.1 8
  have Cl : C ≤ 8 * |C| := by have := le_abs_self C; have := abs_nonneg C; linarith
  -- the common bound on an annulus
  have key : ∀ (ϱ : ℝ), 1 ≤ ϱ → ∀ (i : Link L) (x : HI.Site L) (j : Bool), ϱ ≤ 1 + dinf (i.1 - x) →
      ‖fker ℓ (u^8) p i x - fker ℓ (u^8) p i (x + e1 L j)‖^2 ≤ (|C| * ϱ⁻¹ * (ϱ⁻¹ + u) * (1 + u^8 * ϱ)^(-(K:ℤ)))^2 := fun ϱ h1 i x j hr => by
    obtain ⟨a, b⟩ := hC L nz ev p u hu i x
    set r : ℝ := 1 + dinf (i.1 - x)
    have r1 : 1 ≤ r := h1.trans hr
    have P0 : 0 < (1 + u^8 * r)^(-(K:ℤ)) := by positivity
    have PP : (1 + u^8 * r)^(-(K:ℤ)) ≤ (1 + u^8 * ϱ)^(-(K:ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by nlinarith) K)
    have ab : ∀ t : ℝ, 0 ≤ t → C * t * (1 + u^8 * r)^(-(K:ℤ)) ≤ |C| * t * (1 + u^8 * r)^(-(K:ℤ)) := fun t ht => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) ht) P0.le
    have s := step_f i x j u0.2 r1 P0.le (a.trans (ab _ (by positivity))) ((b j).trans (ab _ (by positivity)))
    have ri : r⁻¹ ≤ ϱ⁻¹ := inv_anti₀ (by linarith) hr
    refine pow_le_pow_left₀ (norm_nonneg _) (s.trans ?_) 2
    have ri0 : 0 ≤ r⁻¹ := by positivity
    calc _ = |C| * (r⁻¹ * (r⁻¹ + u)) * (1 + u^8 * r)^(-(K:ℤ)) := by rw [← inv_pow]; ring
      _ ≤ |C| * (ϱ⁻¹ * (ϱ⁻¹ + u)) * (1 + u^8 * ϱ)^(-(K:ℤ)) := by
          have := u0.1
          gcongr
      _ = _ := by ring
  have fin : ∀ ϱ : ℝ, 1 ≤ ϱ → 50 * ϱ^2 * (|C| * ϱ⁻¹ * (ϱ⁻¹ + u) * (1 + u^8 * ϱ)^(-(K:ℤ)))^2 ≤ (8 * |C| * (ϱ⁻¹ + u) * (1 + u^8 * ϱ)^(-(K:ℤ)))^2 := fun ϱ h1 => by
    have : ϱ * ϱ⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    calc _ = 50 * (ϱ * ϱ⁻¹)^2 * (|C| * (ϱ⁻¹ + u) * (1 + u^8 * ϱ)^(-(K:ℤ)))^2 := by ring
      _ = 50 * (|C| * (ϱ⁻¹ + u) * (1 + u^8 * ϱ)^(-(K:ℤ)))^2 := by rw [this]; ring
      _ ≤ 64 * (|C| * (ϱ⁻¹ + u) * (1 + u^8 * ϱ)^(-(K:ℤ)))^2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      _ = _ := by ring
  refine ⟨fun i x => ?_, fun x j ϱ h1 => ?_, fun i ϱ h1 => ?_⟩
  · obtain ⟨a, b⟩ := hC L nz ev p u hu i x
    dsimp only at a b ⊢
    exact ⟨a.trans (by gcongr), fun j => (b j).trans (by gcongr)⟩
  · exact (ann h1 (fun i : Link L => i.1 - x) (fun j a b h => sub_left_injective h) _ (sq_nonneg _) fun i hi _ => key ϱ h1 i x j hi).trans (fin ϱ h1)
  · refine (ann h1 (fun e : Link L => i.1 - e.1) (fun j a b h => sub_right_injective h) (fun e : Link L => ‖fker ℓ (u^8) p i e.snd - fker ℓ (u^8) p i e.fst‖^2) (sq_nonneg _) fun e hi _ => ?_).trans (fin ϱ h1)
    show ‖fker ℓ (u^8) p i e.snd - fker ℓ (u^8) p i e.fst‖^2 ≤ _
    rw [norm_sub_rev]; exact key ϱ h1 i e.1 e.2 hi
end pt
/-! ## The closing arithmetic of Theorem H.13 -/
/-- NAMED, item level: `𝓜 = Nβ + β∑⟨W²⟩`, `S` the non-joining part (imaginary on every history), `T k` the eleven joining partitions, `A = ∑ E∫(R^mid)² dK`, `B = ∑ E sup R²` -/
def CovItems (D : Local) (C Cs δ0 η : ℝ) (L : ℕ) [NeZero L] (ε μ β : ℝ) (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ) : Prop :=
  let Md : ℝ := Nn L * β + β * ∑ e, (HI.gib β (two (Hmu D L ε μ)) (Wfld f d e * Wfld f d e)).re
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (S : Ω → ℂ) (T : Fin 11 → ℝ) (A B : ℝ), 0 ≤ B ∧ (∀ ω, (S ω).re = 0) ∧
    |β * chiF β (two (Hmu D L ε μ)) (FW D (Wfld f d)) - (∫ ω, (S ω * S ω).re ∂P + ∑ k, T k)| ≤ η ∧
    T 0 ≤ 4 * A + Cs * δ0 * B ∧ (∀ k, k ≠ 0 → T k ≤ Cs * δ0 * (Nn L * β + B)) ∧ B ≤ Cs * Md ∧ A ≤ (C + Cs * δ0) * Md
/-- **"So choose `R₀` with `C_* δ₀ ≤ 1`"**: the constant depends on the microscopic `C` only -/
theorem H21_items {D : Local} {C Cs δ0 η : ℝ} {L : ℕ} [NeZero L] {ε μ β : ℝ} {f : Link L → HI.Site L → ℝ} {d : Link L → ℝ} (h : CovItems D C Cs δ0 η L ε μ β f d) (hβ : 0 < β)
    (c0 : 0 ≤ Cs) (d0 : 0 ≤ δ0) (h1 : Cs * δ0 ≤ 1) (h2 : Cs^2 * δ0 ≤ 1) (hη : η ≤ Nn L * β) (hW : 0 ≤ ∑ e, (HI.gib β (two (Hmu D L ε μ)) (Wfld f d e * Wfld f d e)).re) :
    chiF β (two (Hmu D L ε μ)) (FW D (Wfld f d)) ≤ (4 * C + 26) * (Nn L + ∑ e, (HI.gib β (two (Hmu D L ε μ)) (Wfld f d e * Wfld f d e)).re) := by
  obtain ⟨Ω, _, P, S, T, A, B, B0, hS, e, t0, tk, b, a⟩ := h
  set w := ∑ e, (HI.gib β (two (Hmu D L ε μ)) (Wfld f d e * Wfld f d e)).re
  have N0 : 0 ≤ Nn L := by unfold Nn; positivity
  set Md := Nn L * β + β * w with hM
  have M0 : 0 ≤ Md := by positivity
  have NM : Nn L * β ≤ Md := le_add_of_nonneg_right (by positivity)
  have q := sq_im_int P S hS
  have cb : Cs * δ0 * B ≤ Md := by
    calc Cs * δ0 * B ≤ Cs * δ0 * (Cs * Md) := mul_le_mul_of_nonneg_left b (by positivity)
      _ = Cs^2 * δ0 * Md := by ring
      _ ≤ 1 * Md := mul_le_mul_of_nonneg_right h2 M0
      _ = Md := one_mul _
  have ca : A ≤ (C + 1) * Md := a.trans (mul_le_mul_of_nonneg_right (by linarith) M0)
  have cn : Cs * δ0 * (Nn L * β) ≤ Md := (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by rw [one_mul]; exact NM)
  have ts : ∑ k : Fin 11, T k ≤ (4 * A + Md) + 10 * (2 * Md) := by
    rw [Fin.sum_univ_succ]
    have : ∑ k : Fin 10, T k.succ ≤ ∑ k : Fin 10, 2 * Md := Finset.sum_le_sum fun k _ => (tk _ (Fin.succ_ne_zero k)).trans (by rw [mul_add]; linarith)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this; linarith
  have k := (abs_le.1 e).2
  have : β * chiF β (two (Hmu D L ε μ)) (FW D (Wfld f d)) ≤ β * ((4 * C + 26) * (Nn L + w)) := by
    have : β * ((4 * C + 26) * (Nn L + w)) = (4 * C + 26) * Md := by rw [hM]; ring
    rw [this]; linarith
  exact le_of_mul_le_mul_left this hβ
end FH.HY
#print axioms FH.HY.H_11_pt
#print axioms FH.HY.H21_items
