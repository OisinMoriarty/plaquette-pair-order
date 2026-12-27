/-
FH.D_ClassA: `classA_addPins`: the hypotheses of Theorem D.17 on the adjusted record of Theorem D.19 (tests 1-7 with
doubled tolerances, (Q), separations, zero net count) follow from admission at `(D,H)` and the density of the pins.
Proved. This is the "Adjusted record" paragraph, line 3492.
-/
import FH.D_Pins
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH

/-- the constant `A₅(ϱ)` of line 3492, explicit -/
def A5of (K₂ : ℝ) : ℝ := 50 + 96 * K₂ ^ 2

theorem geom34 (n : ℕ) : ∑ j ∈ Finset.range n, ((3 : ℝ) / 4) ^ j ≤ 4 - 4 * (3 / 4) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith
theorem geom8 (n : ℕ) : ∑ j ∈ Finset.range (n + 1), (8 : ℝ) ^ j ≤ 2 * 8 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have : (0 : ℝ) < 8 ^ n := by positivity
    rw [pow_succ]; linarith

theorem two_rpow_le {σ : ℝ} (h : σ ≤ 1 / 2) : (2 : ℝ) ^ σ ≤ 3 / 2 := by
  calc (2 : ℝ) ^ σ ≤ 2 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h
    _ ≤ 3 / 2 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num

/-- extra trace sum of a perturbation of size `K a r² + 1` per tile -/
theorem extra_trace {B : ℕ} {Q : Box} (hB : 1 ≤ B) (hs : (B : ℝ) ≤ Q.s) {σ g K : ℝ} (h0 : 0 ≤ σ)
    (h1 : σ ≤ 1 / 2) (hg : σ ≤ 1 - 2 * g) :
    ∑ T ∈ allTiles B Q, (Q.s / T.width Q) ^ σ * T.width Q ^ 3 *
      (2 * K ^ 2 * (Q.s ^ (-g)) ^ 2 + 2 / T.width Q ^ 4) ≤ (48 * K ^ 2 + 24) * ((Q.s ^ (-g)) ^ 2 * Q.s ^ 3) := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hD : (1 : ℝ) ≤ Q.s := hB1.trans hs
  have hD0 : (0 : ℝ) < Q.s := by linarith
  set D := Q.s with hDdef
  set a := D ^ (-g) with ha
  set J := lastLevel B D with hJ
  have hJD : (2 : ℝ) ^ J ≤ D := (two_pow_lastLevel_le (Q := Q) (by omega) hs).trans (div_le_self hD0.le hB1)
  have key := sum_allTiles_le (B := B) (Q := Q)
    (fun j => (D / (D / 2 ^ j)) ^ σ * (D / 2 ^ j) ^ 3 * (2 * K ^ 2 * a ^ 2 + 2 / (D / 2 ^ j) ^ 4))
    (fun j => by positivity)
  refine key.trans ?_
  have term : ∀ j ∈ Finset.range (J + 1),
      6 * 4 ^ j * ((D / (D / 2 ^ j)) ^ σ * (D / 2 ^ j) ^ 3 * (2 * K ^ 2 * a ^ 2 + 2 / (D / 2 ^ j) ^ 4)) ≤
      12 * K ^ 2 * (a ^ 2 * D ^ 3) * (3 / 4) ^ j + 12 * (D ^ σ / D) * 8 ^ j := by
    intro j hj
    have hj' : j ≤ J := by simpa [Nat.lt_succ_iff] using hj
    have e1 : D / (D / 2 ^ j) = 2 ^ j := by field_simp
    have p : (0 : ℝ) < 2 ^ j := by positivity
    have hsD : ((2 : ℝ) ^ j) ^ σ ≤ D ^ σ :=
      Real.rpow_le_rpow p.le ((pow_le_pow_right₀ (by norm_num) hj').trans hJD) h0
    have hs2 : ((2 : ℝ) ^ j) ^ σ ≤ (3 / 2) ^ j := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) (two_rpow_le h1) j
    have four : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
    have eight : (8 : ℝ) ^ j = 2 ^ j * 2 ^ j * 2 ^ j := by rw [← mul_pow, ← mul_pow]; norm_num
    have t34 : ((3 : ℝ) / 4) ^ j = (3 / 2) ^ j / 2 ^ j := by rw [← div_pow]; norm_num
    rw [e1]
    have e2 : 6 * 4 ^ j * (((2 : ℝ) ^ j) ^ σ * (D / 2 ^ j) ^ 3 * (2 * K ^ 2 * a ^ 2 + 2 / (D / 2 ^ j) ^ 4)) =
        12 * K ^ 2 * (a ^ 2 * D ^ 3) * (((2 : ℝ) ^ j) ^ σ / 2 ^ j) + 12 * (((2 : ℝ) ^ j) ^ σ / D) * 8 ^ j := by
      rw [four, eight]; field_simp; norm_num
    rw [e2, t34]
    gcongr
  refine (Finset.sum_le_sum term).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have g1 : ∑ j ∈ Finset.range (J + 1), ((3 : ℝ) / 4) ^ j ≤ 4 :=
    (geom34 _).trans (by have : (0 : ℝ) < (3 / 4) ^ (J + 1) := by positivity
                         linarith)
  have g2 : ∑ j ∈ Finset.range (J + 1), (8 : ℝ) ^ j ≤ 2 * D ^ 3 := by
    refine (geom8 J).trans ?_
    have : (8 : ℝ) ^ J = (2 ^ J) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]
    gcongr
  have g3 : D ^ σ / D * D ^ 3 ≤ a ^ 2 * D ^ 3 := by
    have e : D ^ σ / D * D ^ 3 = D ^ (σ - 1) * D ^ 3 := by rw [Real.rpow_sub hD0, Real.rpow_one]
    have e' : a ^ 2 = D ^ (-2 * g) := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; congr 1; push_cast; ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hD (by linarith)) (by positivity)
  have hT : 0 ≤ a ^ 2 * D ^ 3 := by positivity
  calc _ ≤ 12 * K ^ 2 * (a ^ 2 * D ^ 3) * 4 + 12 * (D ^ σ / D) * (2 * D ^ 3) := by gcongr
    _ = 48 * K ^ 2 * (a ^ 2 * D ^ 3) + 24 * (D ^ σ / D * D ^ 3) := by ring
    _ ≤ _ := by linarith

section main
variable {P : Params} {c : DConst} {H : ℝ≥0∞} {Q : Box} {lam : Record} {N : ℕ} {u : Fin N → Unit1}
  {f : Fin N → Face} {s t : Fin N → ℝ} {Csep K₂ : ℝ}

set_option maxHeartbeats 1000000 in
theorem test5_core (hexp : ExpOk P) (hB1 : 1 ≤ P.B) (hBs : (P.B : ℝ) ≤ Q.s)
    (hTTe : TT P H Q.s = (Q.s ^ (-P.γ)) ^ 2 * Q.s ^ 3) (hpin : ∀ i, pinMove (u i).a (u i).a' = true) (hK0 : 0 ≤ K₂)
    (hw : ∀ T ∈ allTiles P.B Q, (P.B : ℝ) ≤ T.width Q)
    (hK : ∀ T ∈ allTiles P.B Q, ((pinsOn u f t Q T).length : ℝ) ≤ K₂ * Q.s ^ (-P.γ) * T.width Q ^ 2 + 1)
    (ht5 : ∑ T ∈ allTiles P.B Q, (Q.s / T.width Q) ^ P.σ * T.width Q ^ 3 *
      hfun (flux P Q lam T / T.width Q ^ 2) ≤ TT P H Q.s) :
    ∑ T ∈ allTiles P.B Q, (Q.s / T.width Q) ^ P.σ * T.width Q ^ 3 *
      hfun (flux P Q (addPins lam u f t) T / T.width Q ^ 2) ≤ A5of K₂ * TT P H Q.s := by
    have hBR : (1 : ℝ) ≤ P.B := by exact_mod_cast hB1
    have hD1 : 1 ≤ Q.s := hBR.trans hBs
    have hD0 : 0 < Q.s := by linarith
    have hσ1 : P.σ ≤ 1 / 2 := by linarith [hexp.s1, hexp.θpos, hexp.θγ, hexp.σpos]
    have hx := extra_trace (Q := Q) (K := K₂) (g := P.γ) hB1 hBs hexp.σpos.le hσ1 (by linarith [hexp.s1, hexp.σpos])
    rw [← hTTe] at hx
    have hterm : ∀ T ∈ allTiles P.B Q, (Q.s / T.width Q) ^ P.σ * T.width Q ^ 3 *
        hfun (flux P Q (addPins lam u f t) T / T.width Q ^ 2) ≤
        2 * ((Q.s / T.width Q) ^ P.σ * T.width Q ^ 3 * hfun (flux P Q lam T / T.width Q ^ 2)) +
        2 * ((Q.s / T.width Q) ^ P.σ * T.width Q ^ 3 *
          (2 * K₂ ^ 2 * (Q.s ^ (-P.γ)) ^ 2 + 2 / T.width Q ^ 4)) := by
      intro T hT
      have hr : 0 < T.width Q := by linarith [hw T hT]
      set x : ℝ := (sumDn (pinsOn u f t Q T) : ℝ) with hxdef
      have hxa : |x| ≤ K₂ * Q.s ^ (-P.γ) * T.width Q ^ 2 + 1 := (pinsOn_dn u f t hpin T).trans (hK T hT)
      have h1 : hfun (flux P Q (addPins lam u f t) T / T.width Q ^ 2) ≤
          2 * hfun (flux P Q lam T / T.width Q ^ 2) + 2 * hfun (-x / T.width Q ^ 2) := by
        rw [flux_addPins, sub_eq_add_neg, add_div]; exact hfun_add _ _
      have h3 : hfun (-x / T.width Q ^ 2) ≤ 2 * K₂ ^ 2 * (Q.s ^ (-P.γ)) ^ 2 + 2 / T.width Q ^ 4 := by
        refine (hfun_le_sq _).trans ?_
        have h4 : |-x / T.width Q ^ 2| ≤ K₂ * Q.s ^ (-P.γ) + 1 / T.width Q ^ 2 := by
          rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < T.width Q ^ 2), div_le_iff₀ (by positivity)]
          refine hxa.trans (le_of_eq ?_)
          field_simp
        rw [← sq_abs]
        have h5 : |-x / T.width Q ^ 2| ^ 2 ≤ (K₂ * Q.s ^ (-P.γ) + 1 / T.width Q ^ 2) ^ 2 := by gcongr
        refine h5.trans ?_
        have h6 : 2 / T.width Q ^ 4 = 2 * (1 / T.width Q ^ 2) ^ 2 := by field_simp
        rw [h6]
        nlinarith [sq_nonneg (K₂ * Q.s ^ (-P.γ) - 1 / T.width Q ^ 2)]
      have hpos : 0 ≤ (Q.s / T.width Q) ^ P.σ * T.width Q ^ 3 := by positivity
      calc _ ≤ (Q.s / T.width Q) ^ P.σ * T.width Q ^ 3 * (2 * hfun (flux P Q lam T / T.width Q ^ 2) +
            2 * (2 * K₂ ^ 2 * (Q.s ^ (-P.γ)) ^ 2 + 2 / T.width Q ^ 4)) := by gcongr; linarith
        _ = _ := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    unfold A5of
    linarith

set_option maxHeartbeats 1000000 in
theorem classA_addPins (hexp : ExpOk P) (hd1 : D1 P c) (hBs : (P.B : ℝ) ≤ Q.s)
    (hreg : ¬ Screened P H Q.s) (hadm : Admitted P H Q lam) (hamp : amp P H Q.s = Q.s ^ (-P.γ))
    (hsl : PinSlots P Csep Q lam u f s) (ht : t ∈ slotSet Csep Q s) (hK0 : 0 ≤ K₂)
    (hK : ∀ T ∈ allTiles P.B Q, ((pinsOn u f t Q T).length : ℝ) ≤ K₂ * Q.s ^ (-P.γ) * T.width Q ^ 2 + 1)
    (hQ : K₂ * Q.s ^ (-P.γ) ≤ P.h₀ / 4)
    (h2 : 6 * (K₂ * Q.s ^ (-P.γ) * (2 * P.B) ^ 2 + 1) * Q.s ^ 2 ≤ Q.s ^ (2 + 3 * P.σ))
    (h7 : P.h₀ ≤ P.C₀ * Q.s ^ (2 * P.σ)) (hnet : ∑ i, (u i).dn = netCount Q lam) :
    ClassA P (A5of K₂) Csep Q (addPins lam u f t) := by
  classical
  obtain ⟨hwf, hadd, ht1, ht2, ht3, ht4, hrest⟩ := hadm
  obtain ⟨ht5, ht6, ht7⟩ := hrest hreg
  have hB1 : 1 ≤ P.B := by
    obtain ⟨i, hi⟩ := hd1.Bdy; rw [hi]; exact Nat.mul_pos (by norm_num [b₀]) (by positivity)
  have hBR : (1 : ℝ) ≤ P.B := by exact_mod_cast hB1
  have hD1 : 1 ≤ Q.s := hBR.trans hBs
  have hD0 : 0 < Q.s := by linarith
  have hh := hd1.h0pos
  have hpin := hsl.pin
  have hTT : TT P ⊤ Q.s = TT P H Q.s := by unfold TT; rw [hamp, amp_top P hexp.p1pos _ hD0]
  have hTTe : TT P H Q.s = (Q.s ^ (-P.γ)) ^ 2 * Q.s ^ 3 := by unfold TT; rw [hamp]
  have hTpos : 0 < TT P H Q.s := by rw [hTTe]; positivity
  have hscr : ¬ Screened P ⊤ Q.s := by
    unfold Screened; rw [top_le_iff]; exact ENNReal.ofReal_ne_top
  have hB2 : 12 ≤ P.h₀ * (P.B : ℝ) ^ 2 := by
    have h1 := hd1.cB
    have h3 := hd1.Cgen6
    have hp : (0 : ℝ) < (P.B : ℝ) ^ 2 := by positivity
    have : c.Cgen ≤ P.h₀ / 4 * (P.B : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 hp.le
      rwa [mul_assoc, inv_mul_cancel₀ hp.ne', mul_one] at this
    linarith
  -- number of pins on a tile
  have hw : ∀ T ∈ allTiles P.B Q, (P.B : ℝ) ≤ T.width Q := fun T hT => width_ge (by omega) hBs hT
  have hκ : ∀ T ∈ allTiles P.B Q, ((pinsOn u f t Q T).length : ℝ) ≤ P.h₀ / 4 * T.width Q ^ 2 + 1 := fun T hT =>
    (hK T hT).trans (by gcongr)
  have hn : ∀ T ∈ allTiles P.B Q, ((pinsOn u f t Q T).length : ℝ) ≤ P.h₀ * T.width Q ^ 2 := fun T hT => by
    have h1 := hκ T hT
    have h2 : (P.B : ℝ) ^ 2 ≤ T.width Q ^ 2 := by gcongr; exact hw T hT
    nlinarith
  have hbad : ∀ T ∈ allTiles P.B Q, Bad P (2 * P.h₀) Q (addPins lam u f t) T → Bad P P.h₀ Q lam T :=
    fun T hT => bad_addPins u f t hpin hh.le T (hn T hT)
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩⟩, ?_⟩
  · -- well formed
    intro a ha
    rw [addPins_acts, List.mem_append] at ha
    rcases ha with ha | ha
    · exact hwf a ha
    · obtain ⟨i, rfl⟩ := mem_pinList u f t ha
      have h1 := hsl.inside i
      have h2 := ht i
      exact ⟨hsl.site i, by linarith [h2.1], by linarith [h2.2], fun h => by simp at h, fun h => absurd rfl h⟩
  · -- test 1
    obtain ⟨⟨e1, e2⟩, e3, e4, _⟩ := ht1
    refine ⟨⟨e1, ?_⟩, ?_, ?_, fun _ => ?_⟩
    · intro a ha
      rw [addPins_acts, List.mem_append] at ha
      rcases ha with ha | ha
      · exact e2 a ha
      · obtain ⟨i, rfl⟩ := mem_pinList u f t ha
        have h1 := hsl.inside i
        have h2 := ht i
        exact ⟨ne_of_gt (by simpa using lt_of_lt_of_le h1.1 h2.1), ne_of_lt (by simpa using lt_of_le_of_lt h2.2 h1.2)⟩
    · rwa [caps_addPins]
    · rwa [netParity_addPins u f t hpin]
    · rw [netCount_addPins, hnet, sub_self]
  · -- test 2
    unfold test2 at ht2 ⊢
    have e : (tol₀ P).mult = 1 := rfl
    have e' : (tolD17 P (A5of K₂)).mult = 2 := rfl
    rw [e, one_mul] at ht2
    rw [e']
    have hsum : ((∑ T ∈ tilesAt (lastLevel P.B Q.s), KP Q (addPins lam u f t) T : ℕ) : ℝ) =
        ((∑ T ∈ tilesAt (lastLevel P.B Q.s), KP Q lam T : ℕ) : ℝ) +
          ∑ T ∈ tilesAt (lastLevel P.B Q.s), ((pinsOn u f t Q T).length : ℝ) := by
      push_cast [KP_addPins]; rw [Finset.sum_add_distrib]
    have hp : ∑ T ∈ tilesAt (lastLevel P.B Q.s), ((pinsOn u f t Q T).length : ℝ) ≤
        6 * 4 ^ lastLevel P.B Q.s * (K₂ * Q.s ^ (-P.γ) * (2 * P.B) ^ 2 + 1) := by
      refine (Finset.sum_le_card_nsmul _ _ (K₂ * Q.s ^ (-P.γ) * (2 * P.B) ^ 2 + 1) fun T hT => ?_).trans ?_
      · have hmem : T ∈ allTiles P.B Q := by
          unfold allTiles; exact Finset.mem_biUnion.2 ⟨_, Finset.mem_range.2 (Nat.lt_succ_self _), hT⟩
        refine (hK T hmem).trans ?_
        have hu : T.width Q ≤ 2 * P.B := by
          unfold Tile.width
          rw [(mem_tilesAt_D.1 hT).1, div_le_iff₀ (by positivity)]
          have := lt_two_pow_lastLevel (B := P.B) (Q := Q)
          rw [div_lt_iff₀ (by linarith)] at this
          linarith
        have hl : 0 ≤ T.width Q := by linarith [hw T hmem]
        gcongr
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_tilesAt _) (by positivity)
    have h4 : (4 : ℝ) ^ lastLevel P.B Q.s ≤ Q.s ^ 2 := by
      have := (two_pow_lastLevel_le (Q := Q) (by omega) hBs).trans (div_le_self hD0.le hBR)
      calc (4 : ℝ) ^ lastLevel P.B Q.s = (2 ^ lastLevel P.B Q.s) ^ 2 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ _ := by gcongr
    have h5 : 6 * 4 ^ lastLevel P.B Q.s * (K₂ * Q.s ^ (-P.γ) * (2 * P.B) ^ 2 + 1) ≤ Q.s ^ (2 + 3 * P.σ) := by
      refine le_trans ?_ h2
      have : 0 ≤ K₂ * Q.s ^ (-P.γ) * (2 * P.B) ^ 2 + 1 := by positivity
      nlinarith
    rw [hsum]; linarith
  · -- test 3
    unfold test3; rw [clock_addPins]; exact ⟨⟨ht3.1.1, capOrd_caps (caps_addPins u f t) ht3.1.2⟩, ht3.2⟩
  · -- test 4
    unfold test4 at ht4 ⊢
    rw [clock_addPins, if_neg hscr, hTT]
    rw [if_neg hreg] at ht4
    have e : (tol₀ P).mult = 1 := rfl
    have e' : (tolD17 P (A5of K₂)).mult = 2 := rfl
    rw [e, one_mul] at ht4
    rw [e']
    have : 0 ≤ Q.s ^ P.σ * TT P H Q.s / Q.s := by positivity
    linarith
  · -- test 5
    unfold test5 at ht5 ⊢
    have e : (tol₀ P).A5 = 1 := rfl
    have e' : (tolD17 P (A5of K₂)).A5 = A5of K₂ := rfl
    rw [e, div_le_one hTpos] at ht5
    rw [e', hTT, div_le_iff₀ hTpos]
    exact test5_core hexp hB1 hBs hTTe hpin hK0 hw hK ht5
  · -- test 6
    obtain ⟨h6a, h6b⟩ := ht6
    have eh : (tolD17 P (A5of K₂)).h = 2 * P.h₀ := rfl
    have eh' : (tol₀ P).h = P.h₀ := rfl
    have e : (tol₀ P).mult = 1 := rfl
    have e' : (tolD17 P (A5of K₂)).mult = 2 := rfl
    refine ⟨fun T hT hb => h6a T hT (hbad T hT (by rwa [eh] at hb)), ?_⟩
    rw [eh', e, one_mul] at h6b
    rw [eh, e', hTT]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T hT _ => ?_).trans
      (h6b.trans ?_)
    · rw [Finset.mem_filter] at hT ⊢; exact ⟨hT.1, hbad T hT.1 hT.2⟩
    · have := hw T (Finset.mem_filter.1 hT).1
      have : 0 ≤ T.width Q := by linarith
      positivity
    · have : 0 ≤ Q.s ^ (-10 * P.σ) * TT P H Q.s := by positivity
      linarith
  · -- test 7
    unfold test7 at ht7 ⊢
    have eh : (tolD17 P (A5of K₂)).C = 2 * P.C₀ := rfl
    have eh' : (tol₀ P).C = P.C₀ := rfl
    have e : (tol₀ P).mult = 1 := rfl
    have e' : (tolD17 P (A5of K₂)).mult = 2 := rfl
    rw [eh', e, one_mul] at ht7
    rw [eh, e', hTT]
    refine (Finset.sum_le_sum fun T hT => ?_).trans (ht7.trans ?_)
    · have hT' := (Finset.mem_filter.1 hT).1
      have hr : 0 ≤ T.width Q := by linarith [hw T hT']
      refine mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) hr
      rw [KP_addPins]; push_cast
      have h1 := hn T hT'
      have h2 : P.h₀ * T.width Q ^ 2 ≤ P.C₀ * Q.s ^ (2 * P.σ) * T.width Q ^ 2 := by gcongr
      linarith
    · have : 0 ≤ Q.s ^ (-10 * P.σ) * TT P H Q.s := by positivity
      linarith
  · -- added actions
    have hA := added_addPins u f t hadd
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha; rw [hA] at ha; obtain ⟨i, rfl⟩ := mem_pinList u f t ha; exact hpin i
    · intro a ha; rw [hA] at ha; obtain ⟨i, rfl⟩ := mem_pinList u f t ha; exact hsl.near i _ (ht i)
    · intro a ha; rw [hA] at ha; obtain ⟨i, rfl⟩ := mem_pinList u f t ha; rfl
    · rw [hA]
      unfold pinList
      rw [List.pairwise_ofFn]
      intro i j hij
      have h1 := hsl.self i j hij.ne
      have h2 := ht i
      have h3 := ht j
      have h4 := h2.1; have h5 := h2.2; have h6 := h3.1; have h7 := h3.2
      show Q.s ^ (-Csep) ≤ |t i - t j|
      rcases le_total 0 (s i - s j) with h | h
      · rw [abs_of_nonneg h] at h1
        exact le_trans (by linarith) (le_abs_self _)
      · rw [abs_of_nonpos h] at h1
        exact le_trans (by linarith) (neg_le_abs _)
    · intro a ha r hr; rw [hA] at ha; rw [clock_addPins] at hr
      obtain ⟨i, rfl⟩ := mem_pinList u f t ha; exact hsl.clock i _ (ht i) r hr
    · intro a ha k hk; rw [hA] at ha
      obtain ⟨i, rfl⟩ := mem_pinList u f t ha; exact hsl.plane i _ (ht i) k hk
    · intro T hT
      rw [nAdded_addPins u f t hadd]
      exact hκ T hT
end main
#print axioms classA_addPins
end FH
