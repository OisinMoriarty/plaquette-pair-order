/-
FH.GR_Frame: the frame between two cubes (G.17, G.20), l. 2981 and 3006 of the working text.md. The frame is divided into 26 boxes by the planes of the inner
cube (correction S1 of the queue); their sides are at least `eD/2`, their volumes add up to `|Q| - |Q'|`. Sums over graded widths: the price
`C₂w^{2+σ}` sums to `C_σ(eD)^σD²`, but the seams sum to `D² ×` (number of dyadic widths), not to `C D²` as l. 2981 says. Monotonicity of (B9),
(B10). No axioms, no `sorry`.
-/
import FH.GR_Cite1
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR
open FH FHG

/-! ## the 26 boxes -/

/-- the three intervals of an axis: before, inside, after the inner interval -/
def axI (lo : ℤ) (L : ℕ) (lo' : ℤ) (L' : ℕ) : Fin 3 → ℤ × ℕ := ![(lo, (lo' - lo).toNat), (lo', L'), (lo' + L', (lo + L - lo' - L').toNat)]
def axT (t0 t1 t0' t1' : ℝ) : Fin 3 → ℝ × ℝ := ![(t0, t0' - t0), (t0', t1' - t0'), (t1', t1 - t1')]
/-- box `(i,j,k)` of the division of `Q` by the planes of `Q'`; nominal side `w` -/
def fbox (Q Q' : Box) (w : ℝ) (i : Fin 3 × Fin 3 × Fin 3) : Box where
  x1 := (axI Q.x1 Q.L1 Q'.x1 Q'.L1 i.1).1
  x2 := (axI Q.x2 Q.L2 Q'.x2 Q'.L2 i.2.1).1
  L1 := (axI Q.x1 Q.L1 Q'.x1 Q'.L1 i.1).2
  L2 := (axI Q.x2 Q.L2 Q'.x2 Q'.L2 i.2.1).2
  t0 := (axT Q.t0 Q.t1 Q'.t0 Q'.t1 i.2.2).1
  len := if 0 < (axT Q.t0 Q.t1 Q'.t0 Q'.t1 i.2.2).2 then (axT Q.t0 Q.t1 Q'.t0 Q'.t1 i.2.2).2 else 1
  s := w
  ph := Q.ph
  hlen := by split_ifs with h <;> [exact h; exact one_pos]
/-- all but the inner cube -/
def frI : Finset (Fin 3 × Fin 3 × Fin 3) := Finset.univ.erase (1, 1, 1)
theorem frI_card : frI.card = 26 := by decide

/-- what is used of an inner box at distance at least `a > 0` -/
structure InB (Q Q' : Box) (a : ℝ) : Prop where
  a0 : 0 < a
  l1 : a ≤ (Q'.x1 : ℝ) - Q.x1
  h1 : a ≤ (Q.x1 : ℝ) + Q.L1 - Q'.x1 - Q'.L1
  l2 : a ≤ (Q'.x2 : ℝ) - Q.x2
  h2 : a ≤ (Q.x2 : ℝ) + Q.L2 - Q'.x2 - Q'.L2
  l3 : a ≤ Q'.t0 - Q.t0
  h3 : a ≤ Q.t1 - Q'.t1
  m1 : a ≤ (Q'.L1 : ℝ)
  m2 : a ≤ (Q'.L2 : ℝ)
  m3 : a ≤ Q'.len

theorem toNat_cast {z : ℤ} {a : ℝ} (h0 : 0 < a) (h : a ≤ (z : ℝ)) : ((z.toNat : ℕ) : ℝ) = z := by
  have : 0 ≤ z := by have : (0 : ℝ) < z := lt_of_lt_of_le h0 h
                     exact_mod_cast this.le
  exact_mod_cast Int.toNat_of_nonneg this

variable {Q Q' : Box} {a w : ℝ}
theorem ax1 (h : InB Q Q' a) (i : Fin 3) : ((axI Q.x1 Q.L1 Q'.x1 Q'.L1 i).2 : ℝ) = ![(Q'.x1 : ℝ) - Q.x1, Q'.L1, (Q.x1 : ℝ) + Q.L1 - Q'.x1 - Q'.L1] i := by
  fin_cases i
  · simpa [axI] using toNat_cast (z := Q'.x1 - Q.x1) h.a0 (by push_cast; exact h.l1)
  · simp [axI]
  · simpa [axI] using toNat_cast (z := Q.x1 + Q.L1 - Q'.x1 - Q'.L1) h.a0 (by push_cast; exact h.h1)
theorem ax2 (h : InB Q Q' a) (i : Fin 3) : ((axI Q.x2 Q.L2 Q'.x2 Q'.L2 i).2 : ℝ) = ![(Q'.x2 : ℝ) - Q.x2, Q'.L2, (Q.x2 : ℝ) + Q.L2 - Q'.x2 - Q'.L2] i := by
  fin_cases i
  · simpa [axI] using toNat_cast (z := Q'.x2 - Q.x2) h.a0 (by push_cast; exact h.l2)
  · simp [axI]
  · simpa [axI] using toNat_cast (z := Q.x2 + Q.L2 - Q'.x2 - Q'.L2) h.a0 (by push_cast; exact h.h2)
theorem ax3 (h : InB Q Q' a) (i : Fin 3 × Fin 3 × Fin 3) : (fbox Q Q' w i).len = ![Q'.t0 - Q.t0, Q'.len, Q.t1 - Q'.t1] i.2.2 := by
  obtain ⟨i, j, k⟩ := i
  have := h.a0; have := h.l3; have := h.h3; have := Q'.hlen
  fin_cases k
  · simp only [fbox, axT]; simp; intro; linarith
  · simp only [fbox, axT, Box.t1]; simp; intro; linarith
  · simp only [fbox, axT]; simp; intro; linarith

theorem fbox_vol (h : InB Q Q' a) : ∑ i ∈ frI, (fbox Q Q' w i).vol = Q.vol - Q'.vol := by
  have e : ∀ i, (fbox Q Q' w i).vol = ![(Q'.x1 : ℝ) - Q.x1, Q'.L1, (Q.x1 : ℝ) + Q.L1 - Q'.x1 - Q'.L1] i.1 *
      ![(Q'.x2 : ℝ) - Q.x2, Q'.L2, (Q.x2 : ℝ) + Q.L2 - Q'.x2 - Q'.L2] i.2.1 * ![Q'.t0 - Q.t0, Q'.len, Q.t1 - Q'.t1] i.2.2 := by
    intro i
    rw [← ax3 (w := w) h i, ← ax1 h, ← ax2 h]; rfl
  have t : ∑ i, (fbox Q Q' w i).vol = Q.vol := by
    simp only [e]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp [Box.vol, Box.t1]; ring
  have m := Finset.add_sum_erase Finset.univ (fun i => (fbox Q Q' w i).vol) (Finset.mem_univ (1, 1, 1))
  have u : (fbox Q Q' w (1, 1, 1)).vol = Q'.vol := by rw [e]; simp [Box.vol]
  simp only [u] at m
  rw [t] at m
  unfold frI; linarith

/-- every side of a frame box is at least `a` and at most the side of `Q` -/
theorem fbox_sides (h : InB Q Q' a) (i : Fin 3 × Fin 3 × Fin 3) :
    (a ≤ (fbox Q Q' w i).L1 ∧ a ≤ (fbox Q Q' w i).L2 ∧ a ≤ (fbox Q Q' w i).len) ∧
    ((fbox Q Q' w i).L1 : ℝ) ≤ Q.L1 ∧ ((fbox Q Q' w i).L2 : ℝ) ≤ Q.L2 ∧ (fbox Q Q' w i).len ≤ Q.len := by
  rw [ax3 h]
  rw [show ((fbox Q Q' w i).L1 : ℝ) = _ from ax1 h i.1, show ((fbox Q Q' w i).L2 : ℝ) = _ from ax2 h i.2.1]
  obtain ⟨i, j, k⟩ := i
  have := h.a0; have := h.l1; have := h.h1; have := h.l2; have := h.h2; have := h.l3; have := h.h3; have := h.m1; have := h.m2; have := h.m3
  have e1 : Q.t1 = Q.t0 + Q.len := rfl
  have e2 : Q'.t1 = Q'.t0 + Q'.len := rfl
  have k1 : (Q'.L1 : ℝ) ≤ Q.L1 := by linarith
  have k2 : (Q'.L2 : ℝ) ≤ Q.L2 := by linarith
  have k1' : Q'.L1 ≤ Q.L1 := by exact_mod_cast k1
  have k2' : Q'.L2 ≤ Q.L2 := by exact_mod_cast k2
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · fin_cases i <;> simp <;> linarith
  · fin_cases j <;> simp <;> linarith
  · fin_cases k <;> simp <;> linarith
  · fin_cases i <;> simp <;> first | assumption | linarith
  · fin_cases j <;> simp <;> first | assumption | linarith
  · fin_cases k <;> simp <;> linarith

/-- the frame boxes lie on the lattice of `Q`. Uses the alignment added to `InnerOk`; without it this is false. -/
theorem fbox_lat (h : InB Q Q' a) (hQ : Q.OnLattice) (hQ' : Q'.OnLattice) (c1 : (b₀ : ℤ) ∣ Q'.x1 - Q.x1) (c2 : (b₀ : ℤ) ∣ Q'.x2 - Q.x2)
    (i : Fin 3 × Fin 3 × Fin 3) : (fbox Q Q' w i).OnLattice := by
  obtain ⟨i, j, k⟩ := i
  obtain ⟨p1, p2, p3, p4⟩ := hQ
  obtain ⟨-, -, r3, r4⟩ := hQ'
  have nn : ∀ {z : ℤ}, a ≤ (z : ℝ) → 0 ≤ z := by
    intro z hz
    have : (0 : ℝ) < z := lt_of_lt_of_le h.a0 hz
    exact_mod_cast this.le
  have n1 := nn (z := Q'.x1 - Q.x1) (by push_cast; exact h.l1)
  have n2 := nn (z := Q.x1 + Q.L1 - Q'.x1 - Q'.L1) (by push_cast; exact h.h1)
  have n3 := nn (z := Q'.x2 - Q.x2) (by push_cast; exact h.l2)
  have n4 := nn (z := Q.x2 + Q.L2 - Q'.x2 - Q'.L2) (by push_cast; exact h.h2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp only [fbox, axI, b₀] at * <;> simp <;> omega
  · fin_cases j <;> simp only [fbox, axI, b₀] at * <;> simp <;> omega
  · fin_cases i <;> simp only [fbox, axI, b₀] at * <;> simp <;> omega
  · fin_cases j <;> simp only [fbox, axI, b₀] at * <;> simp <;> omega

/-- from the corrected `InnerOk` -/
theorem InnerOk.inB {e : ℝ} (h : InnerOk Q Q' e) (e0 : 0 < e) (e1 : e ≤ 1 / 20) (s0 : 0 < Q.s) : InB Q Q' (e * Q.s / 2) := by
  obtain ⟨c, c1, c2, c3, -, -, dep, -, -⟩ := h
  have a0 : 0 < e * Q.s / 2 := by positivity
  have l0 : e * Q.s / 2 ≤ Q'.s := by nlinarith
  have L1 : e * Q.s / 2 ≤ (Q'.L1 : ℝ) := c1 ▸ l0
  have L2 : e * Q.s / 2 ≤ (Q'.L2 : ℝ) := by rw [← c.2.1]; exact L1
  have p1 : 0 < Q'.L1 := by have := a0.trans_le L1; exact_mod_cast this
  have p2 : 0 < Q'.L2 := by have := a0.trans_le L2; exact_mod_cast this
  have A := dep (Q'.x1, Q'.x2) (by simp [Box.sites]; omega)
  have B := dep (Q'.x1 + Q'.L1 - 1, Q'.x2 + Q'.L2 - 1) (by simp [Box.sites]; omega)
  have b1 := (B .x1hi).1; have b2 := (B .x2hi).1
  simp only [faceDepth] at b1 b2; push_cast at b1 b2
  exact ⟨a0, by simpa [faceDepth] using (A .x1lo).1, by linarith, by simpa [faceDepth] using (A .x2lo).1, by linarith,
    by simpa [faceDepth] using (A .tlo).1, by simpa [faceDepth] using (A .thi).2, L1, L2, by rw [c.2.2.2]; exact l0⟩

/-! ## graded widths -/

/-- "the sum is at most `C₂C_σ(eD)^σD²`": at most `cD²/w²` cubes of width `w = W2^{-i}` -/
theorem graded_sum {σ W D c : ℝ} (hσ : 0 < σ) (hW : 0 < W) (hc : 0 ≤ c) (n : ℕ) (N : ℕ → ℝ) (hN : ∀ i, N i ≤ c * D ^ 2 / (W * (1 / 2) ^ i) ^ 2) :
    ∑ i ∈ Finset.range n, N i * (W * (1 / 2) ^ i) ^ (2 + σ) ≤ c * D ^ 2 * W ^ σ * (1 - (1 / 2 : ℝ) ^ σ)⁻¹ := by
  have r1 : (1 / 2 : ℝ) ^ σ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hσ
  have r0 : 0 ≤ (1 / 2 : ℝ) ^ σ := by positivity
  have t : ∀ i ∈ Finset.range n, N i * (W * (1 / 2) ^ i) ^ (2 + σ) ≤ c * D ^ 2 * W ^ σ * ((1 / 2 : ℝ) ^ σ) ^ i := by
    intro i _
    have w0 : 0 < W * (1 / 2 : ℝ) ^ i := by positivity
    refine (mul_le_mul_of_nonneg_right (hN i) (by positivity)).trans (le_of_eq ?_)
    rw [Real.rpow_add w0, Real.rpow_two, Real.mul_rpow hW.le (by positivity), ← Real.rpow_natCast (1 / 2 : ℝ) i, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((1 / 2 : ℝ) ^ σ) i, ← Real.rpow_mul (by norm_num), mul_comm (i : ℝ) σ]
    field_simp
  refine (Finset.sum_le_sum t).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [geom_sum_eq r1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.2 (by linarith)) (by have := pow_nonneg r0 n; linarith)

/-- **The seams of a graded partition** with exactly `D²/w²` cubes of each of `n` dyadic widths have area `n D²`: `C D² log D`, not `C D²`. Harmless in
(G34): `n ≤ C log(2D)` and the last term there is `C_e D^{2+κ_s} log(2D)`; or use `w² ≤ w^{2+σ}`, which is what the `1` in `C_σ(1+C₂)` is for. -/
theorem seams_log {W D : ℝ} (hW : 0 < W) (n : ℕ) : ∑ i ∈ Finset.range n, (D ^ 2 / (W * (1 / 2) ^ i) ^ 2) * (W * (1 / 2) ^ i) ^ 2 = n * D ^ 2 := by
  rw [Finset.sum_congr rfl fun i _ => div_mul_cancel₀ _ (by positivity)]; simp

/-! ## ranges widen on smaller cubes -/

theorem amp_anti {P : Params} (hγ : 0 ≤ P.γ) (hθ : 0 ≤ P.θ₁) (H : ℝ≥0∞) {s s' : ℝ} (h0 : 0 < s) (h : s ≤ s') : amp P H s' ≤ amp P H s :=
  max_le_max (Real.rpow_le_rpow_of_nonpos h0 h (by linarith)) (min_le_min (Real.rpow_le_rpow_of_nonpos h0 h (by linarith)) le_rfl)
theorem amp_nonneg (P : Params) (H : ℝ≥0∞) {s : ℝ} (h0 : 0 < s) : 0 ≤ amp P H s := (Real.rpow_nonneg h0.le _).trans (le_max_left _ _)
theorem B10.anti {P : Params} (hγ : 0 ≤ P.γ) (hθ : 0 ≤ P.θ₁) (hδ : 0 ≤ P.δ) {H : ℝ≥0∞} {b : Fin 3 → ℝ} {s s' : ℝ} (h0 : 0 < s) (h : s ≤ s')
    (hb : B10 P s' H b) : B10 P s H b := by
  refine le_trans hb (min_le_min (Real.rpow_le_rpow_of_nonpos h0 h (by linarith)) ?_)
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos h0 h (by linarith)) (amp_anti hγ hθ H h0 h) (amp_nonneg P H (h0.trans_le h)) (Real.rpow_nonneg h0.le _)
theorem B9.anti {P : Params} (hδ : 0 ≤ P.δ) {H Hact : ℝ≥0∞} {s s' : ℝ} (h0 : 0 < s) (h : s ≤ s') (hb : B9 P s' H Hact) : B9 P s H Hact :=
  ⟨le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith [Real.rpow_le_rpow_of_nonpos h0 h (show -P.δ ≤ 0 by linarith)])) le_rfl) hb.1, hb.2⟩

/-! ## logarithms -/
theorem upper_of_le {Z : ℝ≥0∞} {x : ℝ} (h : Z ≤ er (Real.exp x)) : upper Z x := by
  unfold upper logZ
  split_ifs with h0 h1
  · exact bot_le
  · rw [h1] at h; exact absurd h (by simp [er])
  · refine EReal.coe_le_coe_iff.2 ?_
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
    exact (Real.log_le_iff_le_exp (ENNReal.toReal_pos h0 h1)).2 this
theorem le_of_upper {Z : ℝ≥0∞} {x : ℝ} (h : upper Z x) : Z ≤ er (Real.exp x) := by
  unfold upper logZ at h
  split_ifs at h with h0 h1
  · rw [h0]; exact zero_le _
  · exact absurd h (by simp)
  · rw [← ENNReal.ofReal_toReal h1]
    exact ENNReal.ofReal_le_ofReal ((Real.log_le_iff_le_exp (ENNReal.toReal_pos h0 h1)).1 (EReal.coe_le_coe_iff.1 h))
theorem upper.mono {Z : ℝ≥0∞} {x y : ℝ} (h : upper Z x) (hx : x ≤ y) : upper Z y := le_trans h (EReal.coe_le_coe_iff.2 hx)
theorem er_exp_add (x y : ℝ) : er (Real.exp x) * er (Real.exp y) = er (Real.exp (x + y)) := by
  rw [Real.exp_add]; exact (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
theorem er_exp_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) : ∏ i ∈ s, er (Real.exp (x i)) = er (Real.exp (∑ i ∈ s, x i)) := by
  rw [Real.exp_sum]; exact (ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le).symm

end FHGR
#print axioms FHGR.fbox_vol
#print axioms FHGR.fbox_lat
#print axioms FHGR.InnerOk.inB
#print axioms FHGR.graded_sum
#print axioms FHGR.seams_log
#print axioms FHGR.B9.anti
