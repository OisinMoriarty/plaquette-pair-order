/-
FH.BR_B16: (B16) (l. 747) PROVED for the actual weighted kernels, with `PotOkR` and `ExpOk`. 
-/
import FH.BR_Pack
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.BR
open FH FH.B FH.Fin Classical

theorem prob_le_one (rk : RankRule) (P : Params) (H : ℝ≥0∞) (F : Flag) (h : MHist) : F.prob rk P H h ≤ 1 := by
  unfold Flag.prob
  have : ∀ n, (1 - F.padm rk P H h) ^ n ≤ 1 := fun n => pow_le_one₀ (zero_le _) tsub_le_self
  simp only
  split
  · split <;> simp
  · exact this _
  · split
    · exact le_rfl
    · exact this _

theorem prod_le_one' {α : Type*} (l : List α) {f : α → ℝ≥0∞} (h : ∀ a, f a ≤ 1) : (l.map f).prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons]; exact mul_le_one' (h a) ih

/-- a test function bounded by 1 has expectation at most 1 -/
theorem EPi_le_one (P : Params) (b : Fin 3 → ℝ) (Q : Box) {f : FreeList → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) : EPi P b Q f ≤ 1 := by
  set F := evs Q.sites
  have r0 := okRate_nonneg P b Q
  have hz : ∀ ev ∉ F, okRate P b Q ev = 0 := fun ev h => by unfold okRate; rw [if_neg fun h' => h (ok_mem h')]
  have hT : totRate P b Q = ∑ ev ∈ F, okRate P b Q ev := tsum_eq_sum hz
  have T0 : 0 ≤ totRate P b Q := by rw [hT]; exact Finset.sum_nonneg fun ev _ => r0 ev
  have hl := Q.hlen
  set y := totRate P b Q * Q.len
  have y0 : 0 ≤ y := by positivity
  have term : ∀ n : ℕ, ∑' ev : Fin n → FreeEvent, er (∏ i, okRate P b Q (ev i)) * ∫⁻ ts in simplex Q n, f ⟨n, ts, ev⟩ ≤ er (y ^ n / n.factorial) := by
    intro n
    have h1 : ∀ ev : Fin n → FreeEvent, er (∏ i, okRate P b Q (ev i)) * ∫⁻ ts in simplex Q n, f ⟨n, ts, ev⟩ ≤
        er (∏ i, okRate P b Q (ev i)) * er (Q.len ^ n / n.factorial) := fun ev => by
      refine mul_le_mul_left' ((lintegral_mono fun ts => hf _).trans ?_) _
      simpa using DR.simplex_vol Q n
    refine (ENNReal.tsum_le_tsum h1).trans ?_
    rw [tsum_eq_sum (s := Fintype.piFinset fun _ : Fin n => F)]
    · rw [← Finset.sum_mul, er, ← ENNReal.ofReal_sum_of_nonneg fun ev _ => Finset.prod_nonneg fun i _ => r0 _,
        ← ENNReal.ofReal_mul (Finset.sum_nonneg fun ev _ => Finset.prod_nonneg fun i _ => r0 _)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [Finset.sum_prod_piFinset F fun _ ev => okRate P b Q ev, ← hT, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp only [y]; rw [mul_pow]; ring
    · intro ev hev
      obtain ⟨i, hi⟩ : ∃ i, ev i ∉ F := by by_contra h; push_neg at h; exact hev (Fintype.mem_piFinset.2 h)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (hz _ hi)]; simp
  unfold EPi
  calc _ ≤ er (Real.exp (-y)) * ∑' n : ℕ, er (y ^ n / n.factorial) := mul_le_mul_left' (ENNReal.tsum_le_tsum term) _
    _ = er (Real.exp (-y)) * er (Real.exp y) := by
        rw [er, er, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (Real.summable_pow_div_factorial y), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    _ = 1 := by rw [er, er, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp

/-- **(B16), proved.** Same statement as `B_16`, with `PotOkR` and `ExpOk P₀`. -/
theorem B_16R (rk : RankRule) (P₀ : Params) (Cμ : ℝ) (hE : B.ExpOk P₀) : ∃ C : ℝ, ∀ P, SameFix P₀ P → Stand Cμ P →
  ∀ (H : ℝ≥0∞) (g Λ r₀ : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (Q : Box) (lam : Record) (G : Graph) (ext : ExtB) (Fl : List Flag),
    0 ≤ g → g ≤ 1 → n3 b ≤ 1 → PotOkR P.ε₀ Φ → 1 ≤ Q.s → Q.IsCube → 1 ≤ r₀ → Wall rk Q lam G ext →
    (g = 0 → netCount Q lam = 0) → FlagsOk P r₀ Q.s Q Fl → (∀ e ∈ G.full Q, Λ - Q.s ^ (-P.δ) ≤ G.charge e) →
    gPow g (netCount Q lam) * Zw rk P g b Φ ext Q lam G H Fl (fun _ => 1) ≤
      er (Real.exp (C * Q.vol - (Λ - C) * (G.full Q).card)) := by
  obtain ⟨C, C0, hC⟩ := B_8R rk P₀ Cμ
  refine ⟨C + 1, ?_⟩
  intro P hP hS H g Λ r₀ b Φ Q lam G ext Fl g0 g1 hb hΦ hs hQ hr hW hz hF hch
  have hδ : 0 ≤ P.δ := by
    have := hE.s0; have h2 := hP.2.2.1; simp only [Params.δ]; rw [h2]; linarith
  have sδ : Q.s ^ (-P.δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs (by linarith)
  have v0 : 0 ≤ Q.vol := by unfold Box.vol; have := Q.hlen; positivity
  have h1 := (hC P hP hS g b Φ Q lam G ext g0 g1 hb hΦ hs hQ hW.graph hW.wf).2
    (fun fl => (Fl.map fun F => F.prob rk P H ⟨Q, lam, G, fl, false⟩).prod * 1)
  have h2 := h1.1 hW.caps hz
  have h3 := EPi_le_one P b Q (f := fun fl => (Fl.map fun F => F.prob rk P H ⟨Q, lam, G, fl, false⟩).prod * 1) fun fl => by
    simp only [mul_one]; exact prod_le_one' _ fun F => prob_le_one _ _ _ _ _
  have h4 := reward_le (fun F h => ⟨hr.trans (hF.scale F h).1, by have := (hF.coef F h).2; linarith⟩) hF.inside hF.disj
  have h5 : (Λ - 1) * (G.full Q).card ≤ ∑ e ∈ G.full Q, G.charge e := by
    have := Finset.card_nsmul_le_sum (G.full Q) G.charge (Λ - 1) fun e he => by have := hch e he; linarith
    rwa [nsmul_eq_mul, mul_comm] at this
  have k0 : (0 : ℝ) ≤ (G.full Q).card := Nat.cast_nonneg _
  have h6 : C * n3 b * (G.full Q).card ≤ C * (G.full Q).card := mul_le_mul_of_nonneg_right (by nlinarith) k0
  unfold Zw
  rw [mul_left_comm]
  refine (mul_le_mul_left' (h2.trans (mul_le_of_le_one_right (zero_le _) h3)) _).trans ?_
  rw [er, er, er, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  nlinarith

#print axioms B_16R
end FH.BR
