/-
FH.DX_OpA: Operation A (D12) from Lemma D.8 (in the form `D_8A` that includes the terminals, D.3) and one named core,
`Core_split8`: split into eight children with exactly balanced data, slots, gluing. All smallness, goodness of the raw tiles, the
visited sum and the accounting are proved here. Line 3352-3354 of the working text.md as corrected.
-/
import FH.DX_Raw
import FH.D_CiteMain17
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {A : PriorPreds} {P₀ : Params} {c : DConst} {Pal : Palette}

/-- **Core_split8**: "Split into eight children (resolving the imbalances by a tree). Each child has three faces from the parent
and three internal faces". Content: exactly balanced integer fluxes and parities on the 12 internal faces (`Fin.balance` on
`Fin.conn_cube`), ports with slots at distance `w^{-C}` from the inherited times, and gluing over the seams with a loss
`E w²(1+log w)²`. No lower bound for a kernel is asserted. `C₅` comes before `k₀`. -/
def Core_split8 (P₀ : Params) (c : DConst) (Pal : Palette) : Prop := ∃ C₅ : ℝ, 0 ≤ C₅ ∧ ∀ k, KOk P₀ c k → ∀ Cm : ℝ, 0 ≤ Cm →
  ∃ Cm' Eg w₀ : ℝ, 0 ≤ Cm' ∧ 0 ≤ Eg ∧ ∀ (S : State), MOk P₀ (c.kk k) S → ∀ (Q : Box) (lam : Record) (a : ℝ) (ext : Ext),
  Near (c.kk k) Q → (S.P.B : ℝ) ≤ Q.s → w₀ ≤ Q.s → ext.ok Q lam → InhPorts S.P Cm a Q lam → 0 ≤ a → a ≤ 1 →
  ∃ (m : ℕ) (Sl : Set (Fin m → ℝ)) (W : Fin 8 → Box) (rW : Fin 8 → (Fin m → ℝ) → Record) (I : Fin 8 → Finset Face)
    (u : Fin 8 → Face → ℝ) (emb : Fin 8 → Tile → Tile), Sl.Nonempty ∧ ∑ i, (W i).vol = Q.vol ∧
    (∀ i, Near (c.kk k) (W i) ∧ (W i).s = Q.s / 2 ∧ (I i).Nonempty ∧
      (¬ (.x1lo ∈ I i ∧ .x1hi ∈ I i) ∧ ¬ (.x2lo ∈ I i ∧ .x2hi ∈ I i) ∧ ¬ (.tlo ∈ I i ∧ .thi ∈ I i)) ∧
      (∀ f ∉ I i, |u i f| ≤ C₅ * a + Cm' * (1 + Real.log Q.s) / Q.s) ∧
      ∀ t ∈ Sl, WellFormed (W i) (rW i t) ∧ netCount (W i) (rW i t) = 0 ∧ netParity (W i) (rW i t) = 0 ∧
        (∀ f ∉ I i, RegFace Pal S.P (W i) (rW i t) f (u i f)) ∧ RawEmb S.P.B Q lam (W i) (rW i t) (I i) (emb i) ∧
        (∀ b ∈ (rW i t).acts, ∀ j ≤ 2 ^ lastLevel S.P.B (W i).s,
          (W i).s ^ (-Cm') ≤ |b.t - tplane (W i) (lastLevel S.P.B (W i).s) j|) ∧
        ((rW i t).acts.Pairwise fun b b' => b.u.x = b'.u.x → (W i).s ^ (-Cm') ≤ |b.t - b'.t|)) ∧
    ∀ x : Fin 8 → ℝ, (∀ t ∈ Sl, ∀ i e, Ext.ok (W i) (rW i t) e → lower (x i) (Zfree S 0 e (W i) (rW i t))) →
      lower (∑ i, x i - Eg * (Q.s ^ 2 * (1 + Real.log Q.s) ^ 2)) (Zfree S 0 ext Q lam)

/-- `1 + r log(2+r) ≤ 9 r^{5/4}` for `r ≥ 1` -/
theorem rlog_le {r : ℝ} (h : 1 ≤ r) : 1 + r * Real.log (2 + r) ≤ 9 * r ^ (5 / 4 : ℝ) := by
  have h0 : 0 < r := by linarith
  have h1 : Real.log (2 + r) ≤ (2 + r) ^ (1 / 4 : ℝ) / (1 / 4) := Real.log_le_rpow_div (by linarith) (by norm_num)
  have h2 : (2 + r) ^ (1 / 4 : ℝ) ≤ 2 * r ^ (1 / 4 : ℝ) := by
    have e : (2 : ℝ) = 16 ^ (1 / 4 : ℝ) := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (2 + r) ^ (1 / 4 : ℝ) ≤ (16 * r) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = _ := by rw [Real.mul_rpow (by norm_num) h0.le, ← e]
  have h3 : r ^ (5 / 4 : ℝ) = r * r ^ (1 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add h0, Real.rpow_one]
  have h4 : 1 ≤ r * r ^ (1 / 4 : ℝ) := by rw [← h3]; exact Real.one_le_rpow h (by norm_num)
  rw [h3]
  have h5 : Real.log (2 + r) ≤ 8 * r ^ (1 / 4 : ℝ) := by linarith
  nlinarith

/-- `(1 + r log(2+r))²/r ≤ 81 r^{3/2}` -/
theorem rlog_sq {r : ℝ} (h : 1 ≤ r) : (1 + r * Real.log (2 + r)) ^ 2 / r ≤ 81 * r ^ (3 / 2 : ℝ) := by
  have h0 : 0 < r := by linarith
  have h1 := rlog_le h
  have h2 : 0 ≤ 1 + r * Real.log (2 + r) := by
    have := Real.log_nonneg (show 1 ≤ 2 + r by linarith); positivity
  rw [div_le_iff₀ h0]
  calc _ ≤ (9 * r ^ (5 / 4 : ℝ)) ^ 2 := by gcongr
    _ = 81 * (r ^ (5 / 4 : ℝ) * r ^ (5 / 4 : ℝ)) := by ring
    _ = 81 * (r ^ (3 / 2 : ℝ) * r ^ (1 : ℝ)) := by rw [← Real.rpow_add h0, ← Real.rpow_add h0]; norm_num
    _ = _ := by rw [Real.rpow_one]; ring

/-- "The visited sum is `∑_r (w/r)²(ar² + C(1+r log(2+r)))²/r ≤ Ca²w³ + C''w²`" (line 3354) -/
theorem visited_A {B : ℕ} (hB : 0 < B) {W : Box} (hW : (B : ℝ) ≤ W.s) {a Cm : ℝ} :
    ∑ T ∈ allTiles B W, (a * T.width W ^ 2 + Cm * (1 + T.width W * Real.log (2 + T.width W))) ^ 2 / T.width W ≤
      24 * a ^ 2 * W.s ^ 3 + 4000 * Cm ^ 2 * W.s ^ 2 := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hw : 1 ≤ W.s := hB'.trans hW
  have hw0 : 0 < W.s := by linarith
  set J := lastLevel B W.s with hJ
  have hJ2 : (2 : ℝ) ^ J ≤ W.s := (two_pow_lastLevel_le hB hW).trans (div_le_self hw0.le hB')
  set g : ℕ → ℝ := fun j => (a * (W.s / 2 ^ j) ^ 2 + Cm * (1 + W.s / 2 ^ j * Real.log (2 + W.s / 2 ^ j))) ^ 2 / (W.s / 2 ^ j)
  have h1 := sum_allTiles_le (B := B) (Q := W) g (fun j => by positivity)
  refine h1.trans ?_
  set s2 := Real.sqrt 2 with hs2
  have hsq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1.4 ≤ s2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hterm : ∀ j ∈ Finset.range (J + 1), 6 * 4 ^ j * g j ≤ 12 * a ^ 2 * W.s ^ 3 * (1 / 2) ^ j +
      972 * Cm ^ 2 * W.s ^ (3 / 2 : ℝ) * s2 ^ j := by
    intro j hj
    have hj' : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    set r := W.s / 2 ^ j with hr
    have hr1 : 1 ≤ r := by
      rw [hr, le_div_iff₀ (by positivity), one_mul]
      exact (pow_le_pow_right₀ (by norm_num) hj').trans hJ2
    have hr0 : 0 < r := by linarith
    have e1 : g j ≤ 2 * a ^ 2 * r ^ 3 + 2 * Cm ^ 2 * (81 * r ^ (3 / 2 : ℝ)) := by
      show (a * r ^ 2 + Cm * (1 + r * Real.log (2 + r))) ^ 2 / r ≤ _
      have q1 : (a * r ^ 2 + Cm * (1 + r * Real.log (2 + r))) ^ 2 ≤
          2 * (a * r ^ 2) ^ 2 + 2 * (Cm * (1 + r * Real.log (2 + r))) ^ 2 := by
        nlinarith [sq_nonneg (a * r ^ 2 - Cm * (1 + r * Real.log (2 + r)))]
      calc _ ≤ (2 * (a * r ^ 2) ^ 2 + 2 * (Cm * (1 + r * Real.log (2 + r))) ^ 2) / r := by gcongr
        _ = 2 * a ^ 2 * r ^ 3 + 2 * Cm ^ 2 * ((1 + r * Real.log (2 + r)) ^ 2 / r) := by field_simp
        _ ≤ _ := by gcongr; exact rlog_sq hr1
    have e2 : (4 : ℝ) ^ j * r ^ 3 = W.s ^ 3 * (1 / 2) ^ j := by
      rw [hr, div_pow, show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num, div_pow, one_pow]; field_simp
    have e3 : (4 : ℝ) ^ j * r ^ (3 / 2 : ℝ) = W.s ^ (3 / 2 : ℝ) * s2 ^ j := by
      rw [hr, Real.div_rpow hw0.le (by positivity)]
      have : ((2 : ℝ) ^ j) ^ (3 / 2 : ℝ) = 2 ^ j * s2 ^ j := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow,
          hs2, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm (j : ℝ)]
      rw [this, show (4 : ℝ) ^ j = (2 ^ j * s2 ^ j) * s2 ^ j by
        rw [mul_assoc, ← mul_pow s2, ← pow_two, hsq, ← mul_pow]; norm_num]
      field_simp
    calc 6 * 4 ^ j * g j ≤ 6 * 4 ^ j * (2 * a ^ 2 * r ^ 3 + 2 * Cm ^ 2 * (81 * r ^ (3 / 2 : ℝ))) := by gcongr
      _ = 12 * a ^ 2 * (4 ^ j * r ^ 3) + 972 * Cm ^ 2 * (4 ^ j * r ^ (3 / 2 : ℝ)) := by ring
      _ = _ := by rw [e2, e3]; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have g1 : ∑ j ∈ Finset.range (J + 1), ((1 : ℝ) / 2) ^ j ≤ 2 := by
    have := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) (J + 1)
    rw [this]
    have : 0 < ((1 : ℝ) / 2) ^ (J + 1) := by positivity
    rw [div_le_iff_of_neg (by norm_num)]; linarith
  have g2 : ∑ j ∈ Finset.range (J + 1), s2 ^ j ≤ 4 * s2 ^ J := by
    have := geom_sum_eq (show s2 ≠ 1 by linarith) (J + 1)
    rw [this, div_le_iff₀ (by linarith), pow_succ]
    have : 0 < s2 ^ J := by positivity
    nlinarith
  have g3 : W.s ^ (3 / 2 : ℝ) * s2 ^ J ≤ W.s ^ 2 := by
    have : s2 ^ J ≤ W.s ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      refine Real.le_sqrt_of_sq_le ?_
      rw [← pow_mul, mul_comm J 2, pow_mul, hsq]; exact hJ2
    calc _ ≤ W.s ^ (3 / 2 : ℝ) * W.s ^ (1 / 2 : ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add hw0]; norm_num
  have k1 : 12 * a ^ 2 * W.s ^ 3 * ∑ j ∈ Finset.range (J + 1), ((1 : ℝ) / 2) ^ j ≤ 12 * a ^ 2 * W.s ^ 3 * 2 := by gcongr
  have k2 : 972 * Cm ^ 2 * W.s ^ (3 / 2 : ℝ) * ∑ j ∈ Finset.range (J + 1), s2 ^ j ≤ 4000 * Cm ^ 2 * W.s ^ 2 := by
    calc _ ≤ 972 * Cm ^ 2 * W.s ^ (3 / 2 : ℝ) * (4 * s2 ^ J) := by gcongr
      _ = 3888 * Cm ^ 2 * (W.s ^ (3 / 2 : ℝ) * s2 ^ J) := by ring
      _ ≤ 3888 * Cm ^ 2 * W.s ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg Cm) (sq_nonneg W.s)]
  linarith


theorem dn_sum_le (l : List Action) (h : ∀ b ∈ l, |b.u.dn| = 1) : |(sumDn l : ℝ)| ≤ l.length := by
  have : |sumDn l| ≤ (l.length : ℤ) := by
    induction l with
    | nil => simp [sumDn]
    | cons b l ih =>
      have h1 := ih fun b' hb' => h b' (List.mem_cons_of_mem _ hb')
      have h2 := h b List.mem_cons_self
      have e : sumDn (b :: l) = b.u.dn + sumDn l := by simp [sumDn]
      rw [e, List.length_cons]; push_cast
      exact (abs_add_le _ _).trans (by omega)
  exact_mod_cast this

/-- "Standard faces have no bad tiles once `h_*` is small and `𝖡` large", for inherited data at widths `≥ r₀` -/
theorem good_A {P : Params} {Cm a : ℝ} {Q : Box} {lam : Record} (hI : InhPorts P Cm a Q lam) (hh : 0 < P.h₀)
    (hB : 6 * ((P.B : ℝ) ^ 2)⁻¹ ≤ P.h₀ / 4) (ha : a ≤ P.h₀ / 4) {T : Tile} (hT : T ∈ allTiles P.B Q) (h1 : Cm ≤ T.width Q)
    (h2 : Cm * (1 + T.width Q * Real.log (2 + T.width Q)) ≤ P.h₀ / 4 * T.width Q ^ 2) : ¬ Bad P P.h₀ Q lam T := by
  have hfl := hI.fl T hT
  have hw2 : 0 ≤ T.width Q ^ 2 := sq_nonneg _
  have hh2 : 0 ≤ P.h₀ * T.width Q ^ 2 := by positivity
  have haw : a * T.width Q ^ 2 ≤ P.h₀ / 4 * T.width Q ^ 2 := by gcongr
  have hF : |flux P Q lam T| ≤ P.h₀ * T.width Q ^ 2 := by linarith
  unfold Bad
  by_cases ht : T.f.temporal = true
  · rw [if_pos ht]
    have h0 : onTile Q lam T = [] := by
      unfold onTile
      rw [List.filter_eq_nil_iff]
      intro b hb hb'
      have := ((hI.wf b hb).2.2.2.1 (hI.half b hb)).1
      simp only [decide_eq_true_eq] at hb'
      rw [hb'.1, ht] at this; simp at this
    have e : |(NP Q (if T.f = .tlo then lam.wlo else lam.whi) T : ℝ) - P.ν * (T.sites Q).card| = |flux P Q lam T| := by
      unfold flux
      cases hf : T.f <;> rw [hf] at ht <;> simp [Face.temporal] at ht <;> simp [h0, sumDn, abs_neg, abs_sub_comm]
    rintro (h | h | h)
    · rw [e] at h; linarith
    · linarith
    · exact h (hI.mob T hT h1 ht)
  · rw [if_neg ht]
    have hK := hI.cnt T hT (by simpa using ht)
    have key : ∀ p : Action → Bool, |(sumDn ((onTile Q lam T).filter p) : ℝ)| ≤ P.h₀ * T.width Q ^ 2 := by
      intro p
      refine (dn_sum_le _ fun b hb => ?_).trans ?_
      · have hb1 : b ∈ lam.acts := List.mem_of_mem_filter (List.mem_of_mem_filter hb)
        exact ((hI.wf b hb1).2.2.2.1 (hI.half b hb1)).2
      · have : (((onTile Q lam T).filter p).length : ℝ) ≤ KP Q lam T := by
          unfold KP; exact_mod_cast List.length_filter_le _ _
        have : (a + 6 * ((P.B : ℝ) ^ 2)⁻¹) * T.width Q ^ 2 ≤ a * T.width Q ^ 2 + P.h₀ / 4 * T.width Q ^ 2 := by rw [add_mul]; gcongr
        nlinarith
    rintro ⟨θ, h | h⟩
    · exact absurd (key _) (not_le.2 h)
    · exact absurd (key _) (not_le.2 h)

/-- a stopping width: `Cm(1+r log(2+r)) ≤ (h/4) r²` for `r ≥ R₀` (line 3305) -/
theorem stop_width {h Cm : ℝ} (hh : 0 < h) (hC : 0 ≤ Cm) {r : ℝ} (h1 : 1 ≤ r) (h2 : (36 * Cm / h) ^ 2 ≤ r) :
    Cm * (1 + r * Real.log (2 + r)) ≤ h / 4 * r ^ 2 := by
  have h0 : 0 < r := by linarith
  have h3 : 36 * Cm / h ≤ r ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le h2
  rw [div_le_iff₀ hh] at h3
  have h4 : r ^ (5 / 4 : ℝ) * r ^ (1 / 2 : ℝ) ≤ r ^ 2 := by
    rw [← Real.rpow_add h0, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have h5 : 0 ≤ r ^ (5 / 4 : ℝ) := by positivity
  calc _ ≤ Cm * (9 * r ^ (5 / 4 : ℝ)) := by gcongr; exact rlog_le h1
    _ = (36 * Cm) * r ^ (5 / 4 : ℝ) / 4 := by ring
    _ ≤ (r ^ (1 / 2 : ℝ) * h) * r ^ (5 / 4 : ℝ) / 4 := by gcongr
    _ = h / 4 * (r ^ (5 / 4 : ℝ) * r ^ (1 / 2 : ℝ)) := by ring
    _ ≤ _ := by gcongr

#print axioms visited_A
#print axioms good_A
#print axioms stop_width
end FH
