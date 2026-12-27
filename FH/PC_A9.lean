/-
FH.PC_A9: **`Γ_Z` is small, with slope, tilts `e^{κ k_Z}` and explicit conditions** (`gam_small`): Lemma A.8 with the extra factors of Lemma A.9, for an arbitrary marked system. The conditions are explicit inequalities between the gap, the incident norms, `κ, C_*, τ` and the wanted rate `Λ`.
No axioms, no `sorry`.
-/
import FH.PC_A8
open MeasureTheory Filter FH.AR FH.PC.A8
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.PC
variable {S : Type} [Fintype S] [LinearOrder S] {Y : Sys S}
local notation "er" => ENNReal.ofReal
/-- (A23) for `|X| ≤ 2 deg` (letters of a broken chain are zero, but have a set) -/
theorem A23' {τ : ℝ} (hτ : 0 < τ) {M : ℕ} {ω : Y.Ω} (hu : StrictMono ω.2) (hX : ∀ i, (Y.X i).card ≤ 2 * Y.deg i) (hd : ∀ i, 1 ≤ Y.deg i) :
    ((foot τ M ω).card : ℝ) ≤ 2 * dtot ω + Tfail (M*τ) ω / τ := by
  classical
  -- touched cells
  set A : Finset (S × Fin M) := Finset.univ.filter fun c => ∃ k, c.1 ∈ Y.X (ω.1.2.1 k).1 ∧ ω.2 k ∈ slabS τ c.2 with hA
  set F := foot τ M ω \ A with hF
  have h1 : (A.card : ℝ) ≤ 2 * dtot ω := by
    have uniq : ∀ (t : ℝ) (j j' : Fin M), t ∈ slabS τ j → t ∈ slabS τ j' → j = j' := fun t j j' h h' => by
      have a1 : (j:ℝ) < j' + 1 := lt_of_mul_lt_mul_right (h.1.trans_lt h'.2) hτ.le
      have a2 : (j':ℝ) < j + 1 := lt_of_mul_lt_mul_right (h'.1.trans_lt h.2) hτ.le
      have a3 : (j:ℕ) < j' + 1 := by exact_mod_cast a1
      have a4 : (j':ℕ) < j + 1 := by exact_mod_cast a2
      exact Fin.ext (by omega)
    have hsub : A ⊆ Finset.univ.biUnion fun k : Fin ω.1.1 => Finset.univ.filter fun c : S × Fin M => c.1 ∈ Y.X (ω.1.2.1 k).1 ∧ ω.2 k ∈ slabS τ c.2 := by
      intro c hc; obtain ⟨k, hk⟩ := (Finset.mem_filter.1 hc).2
      exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
    have h2 : A.card ≤ ∑ k, 2 * Y.deg (ω.1.2.1 k).1 := by
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_))
      refine le_trans (Finset.card_le_card_of_injOn Prod.fst (t := Y.X (ω.1.2.1 k).1) (fun c hc => (Finset.mem_filter.1 hc).2.1) ?_) ?_
      · intro a ha b hb hab
        exact Prod.ext hab (uniq _ _ _ (Finset.mem_filter.1 ha).2.2 (Finset.mem_filter.1 hb).2.2)
      · have := hX (ω.1.2.1 k).1; have := hd (ω.1.2.1 k).1; omega
    rw [← Finset.mul_sum] at h2
    unfold dtot; exact_mod_cast h2
  -- untouched cells are failed for the whole slab
  have h3 : (F.card : ℝ) * τ ≤ Tfail (M*τ) ω := by
    have hfail : ∀ c ∈ F, ∀ t ∈ slabS τ c.2, stt ω t c.1 ≠ none := fun c hc t ht => by
      obtain ⟨hc1, hc2⟩ := Finset.mem_sdiff.1 hc
      have hn : ∀ k, c.1 ∈ Y.X (ω.1.2.1 k).1 → ω.2 k ∉ slabS τ c.2 := fun k hk hk' =>
        hc2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, k, hk, hk'⟩)
      have hpos : 0 < volume (Fset τ ω c.1 c.2) := by
        rcases (Finset.mem_filter.1 hc1).2 with ⟨k, hk, hk'⟩ | h
        · exact absurd hk' (hn k hk)
        · exact h
      obtain ⟨s, hs⟩ := nonempty_of_measure_ne_zero hpos.ne'
      rw [← untouched hu hn hs.1 ht]; exact hs.2
    have hint : ∀ a b, IntervalIntegrable (fun t => ((Finset.univ.filter fun x => stt ω t x ≠ none).card : ℝ)) volume a b := fun a b => by
      refine (intervalIntegrable_const (c := (Fintype.card S : ℝ))).mono_fun
        (stt_meas ω fun η => ((Finset.univ.filter fun x => η x ≠ none).card : ℝ)).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      simp only [Real.norm_natCast]; exact_mod_cast Finset.card_le_univ _
    unfold Tfail
    rw [slab_union hτ M _ hint]
    have h4 : (F.card : ℝ) * τ = ∑ j : Fin M, ((F.filter fun c => c.2 = j).card : ℝ) * τ := by
      rw [← Finset.sum_mul]; congr 1
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
    rw [h4, ← Fin.sum_univ_eq_sum_range (fun j : ℕ => ∫ t in (j*τ)..((j+1)*τ), ((Finset.univ.filter fun x => stt ω t x ≠ none).card : ℝ)) M]
    refine Finset.sum_le_sum fun j _ => ?_
    have hle : (j:ℝ)*τ ≤ ((j:ℝ)+1)*τ := by nlinarith
    have h5 : ((F.filter fun c => c.2 = j).card : ℝ) * τ = ∫ _t in ((j:ℝ)*τ)..(((j:ℝ)+1)*τ), ((F.filter fun c => c.2 = j).card : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [h5]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hle (intervalIntegrable_const) (hint _ _) fun t ht => ?_
    have : (F.filter fun c => c.2 = j).card ≤ (Finset.univ.filter fun x => stt ω t x ≠ none).card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun c hc => ?_) fun a ha b hb hab => ?_
      · obtain ⟨h6, h7⟩ := Finset.mem_filter.1 hc
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hfail c h6 t (by rw [h7]; exact ⟨ht.1.le, ht.2⟩)⟩
      · exact Prod.ext hab ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
    exact_mod_cast this
  have h6 : (foot τ M ω).card ≤ A.card + F.card := by
    rw [hF]; have := Finset.card_le_card (show foot τ M ω ⊆ A ∪ (foot τ M ω \ A) by intro c hc; by_cases h : c ∈ A <;> simp [h, hc])
    exact this.trans (Finset.card_union_le _ _)
  have h7 : (F.card : ℝ) ≤ Tfail (M*τ) ω / τ := by rwa [le_div_iff₀ hτ]
  have h8 : ((foot τ M ω).card : ℝ) ≤ A.card + F.card := by exact_mod_cast h6
  linarith
/-- **`Γ_Z ≤ e^{(16 log 2 + cc τ - Λ)|Z|}`** -/
theorem gam_small (ne : ∀ i, (Y.X i).Nonempty) (hX : ∀ i, (Y.X i).card ≤ 2 * Y.deg i) (d1 : ∀ i, 1 ≤ Y.deg i) (hL : Fintype.card Y.Λ ≤ 2^16) (h4 : (Finset.univ.filter fun l : Y.Λ => Y.succ l = true).card = 4)
    (sand : ∀ i, Y.deg i ≤ 2 → ∀ β α, (Y.m0 i β α ≠ 0 ∨ Y.m1 i β α ≠ 0) → (∃ x ∈ Y.X i, Y.succ (α x) = false) ∧ ∃ x ∈ Y.X i, Y.succ (β x) = false)
    {μ κ Cs τ gt q cc Λ B1 B2 : ℝ} {B : ℕ → ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ Cs) (hτ : 0 < τ) (hq : 0 ≤ q) (hcc : 0 ≤ cc) (hΛ : 0 ≤ Λ) {c c' : Y.ι → ℝ}
    (nn : ∀ i, FH.A.OpLe (locM i (Y.m0 i)) (c i) ∧ FH.A.OpLe (locM i (Y.m1 i)) (c' i))
    (h1 : ∀ x, ∀ I : Finset Y.ι, (∀ i ∈ I, x ∈ Y.X i) → (∀ i ∈ I, Y.deg i = 1) → ∑ i ∈ I, (c i + c' i) ≤ B1)
    (h2 : ∀ x, ∀ I : Finset Y.ι, (∀ i ∈ I, x ∈ Y.X i) → (∀ i ∈ I, Y.deg i = 2) → ∑ i ∈ I, (c i + c' i) ≤ B2)
    (h3 : ∀ x, ∀ d, 3 ≤ d → ∀ I : Finset Y.ι, (∀ i ∈ I, x ∈ Y.X i) → (∀ i ∈ I, Y.deg i = d) → ∑ i ∈ I, (c i + c' i) ≤ B d)
    {ex : ℝ} (hex : ex = Real.exp (2 * (Λ + 2 * κ) + κ * Cs)) (p1 : 0 ≤ B1) (p2 : 0 ≤ B2)
    (c1 : 2 ^ 20 * ex * B1 + 2 ^ 40 * ex ^ 2 * B2 ≤ q) (c2 : ∑' d : ℕ, er (2 ^ (10 * (2 * (d + 3))) * ex ^ (d + 3) * B (d + 3)) ≤ er cc)
    (gap : ∀ l, Y.succ l = false → q + gt / 16 + (Λ + 2 * κ + κ * Cs) / τ ≤ Y.en l - μ * Y.q l)
    {M : ℕ} (hM : 0 < M) (Z : Finset (S × Fin M)) (hZ : Z.Nonempty) :
    GamZ Y μ κ Cs τ gt M Z ≤ er (Real.exp ((16 * Real.log 2 + cc * τ - Λ) * Z.card)) := by
  classical
  have ex0 : 0 ≤ ex := by rw [hex]; exact (Real.exp_pos _).le
  have hb : 0 ≤ (M:ℝ) * τ := by positivity
  have R : ∀ (T : Finset S) (η : S → Option Y.Λ), ∑' v, (if PC.A8.Adm T v η then er (PC.A8.aw Y ex v) else 0) ≤ er (q * Nf η + cc * T.card) := fun T η => by
    refine (rate_le hL h4 (B1 := B1) (B2 := B2) (B := B) ex0 nn (fun d => 2 * d) hX d1 ne sand h1 h2 h3 T η).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), mul_comm q, mul_comm cc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    refine add_le_add (mul_le_mul_left' ?_ _) (mul_le_mul_left' c2 _)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; exact ENNReal.ofReal_le_ofReal c1
  have tot := foot_total hτ hM hq hcc hL h4 (fun v => er (aw Y ex v)) R Z
  have z1 : (1:ℝ) ≤ Z.card := by exact_mod_cast Finset.card_pos.2 hZ
  have pt : ∀ ω : Y.Ω, ω.2 ∈ Simp ω.1.1 (M*τ) → Valid true ω → foot τ M ω = Z →
      er (jet μ (M*τ) ω) * er (AR.tilt κ Cs τ gt M Z ω) ≤ er (Real.exp (-(Λ * Z.card))) * ((∏ k, er (aw Y ex (ω.1.2.1 k))) * er (Real.exp (-(q * Tfail (M*τ) ω)))) := fun ω hu hV hf => by
    have a23 := A23' hτ hu.2 (M := M) hX d1
    rw [hf] at a23
    set G := q + gt / 16 + (Λ + 2 * κ + κ * Cs) / τ with hG
    have gp : G * Tfail (M*τ) ω ≤ ∫ t in (0:ℝ)..(M*τ), ∑ x, (stt ω t x).elim 0 fun l => Y.en l - μ * Y.q l := by
      unfold Tfail; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hb ((nf_ii ω.1.2.1 ω.1.2.2 ω.2 (fun η => G * ((Finset.univ.filter fun x => η x ≠ none).card : ℝ)) _ _)) (nf_ii ω.1.2.1 ω.1.2.2 ω.2 (fun η => ∑ x, (η x).elim 0 fun l => Y.en l - μ * Y.q l) _ _) fun t _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      cases e : stt ω t x with
      | none => simp
      | some l => have := gap l (stk_fail hV _ x l e); simpa using this
    have pa : 0 ≤ ∏ k, (‖Y.m0 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖ + ‖Y.m1 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖) := by positivity
    have ep : ∏ k, aw Y ex (ω.1.2.1 k) = (∏ k, (‖Y.m0 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖ + ‖Y.m1 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖)) * Real.exp ((2 * (Λ + 2 * κ) + κ * Cs) * dtot ω) := by
      unfold aw; rw [Finset.prod_mul_distrib]; congr 1
      rw [Finset.prod_pow_eq_pow_sum, hex, ← Real.exp_nat_mul]; congr 1; unfold dtot; ring
    rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => by unfold aw; positivity, ← ENNReal.ofReal_mul (jet_nonneg _ _ _), ← ENNReal.ofReal_mul (by rw [ep]; positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ep]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold jet decay AR.tilt kZ
    have ar : ∀ P a b c d e : ℝ, 0 ≤ P → a + b ≤ c + d + e → P * Real.exp a * Real.exp b ≤ Real.exp c * (P * Real.exp d * Real.exp e) := fun P a b c d e hP h => by
      calc _ = P * Real.exp (a + b) := by rw [Real.exp_add]; ring
        _ ≤ P * Real.exp (c + d + e) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h) hP
        _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
    refine ar _ _ _ _ _ _ pa ?_
    have T0 := Tfail_nonneg hb ω
    set T := Tfail (M*τ) ω
    have ce := (Int.ceil_lt_add_one (Cs * ((dtot ω : ℝ) + T / τ))).le
    have k1 : κ * ((⌈Cs * ((dtot ω : ℝ) + T / τ)⌉ : ℝ) + Z.card) ≤ κ * (Cs * ((dtot ω : ℝ) + T / τ) + 2 * Z.card) := mul_le_mul_of_nonneg_left (by linarith) hκ
    have k2 : (Λ + 2 * κ) * Z.card ≤ (Λ + 2 * κ) * (2 * dtot ω + T / τ) := mul_le_mul_of_nonneg_left a23 (by positivity)
    have k3 : G * T = q * T + gt * T / 16 + (Λ + 2 * κ + κ * Cs) * (T / τ) := by rw [hG]; ring
    nlinarith
  unfold GamZ nu
  rw [lintegral_withDensity_eq_lintegral_mul _ (jet_meas μ hb).ennreal_ofReal (tilt_meas hτ.le).ennreal_ofReal]
  calc _ ≤ ∫⁻ ω in {ω : Y.Ω | Valid true ω ∧ foot τ M ω = Z}, er (Real.exp (-(Λ * Z.card))) * ((∏ k, er (aw Y ex (ω.1.2.1 k))) * er (Real.exp (-(q * Tfail (M*τ) ω)))) ∂(Y.ref (M*τ)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem (μ := Y.ref (M*τ)) (foot_meas' τ M Z), ae_restrict_of_ae (ref_simp Y (M*τ))] with ω h1 h2
        exact pt ω h2 h1.1 h1.2
    _ = er (Real.exp (-(Λ * Z.card))) * _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ er (Real.exp (-(Λ * Z.card))) * er (2 ^ (16 * Z.card) * Real.exp (cc * (τ * Z.card))) := mul_le_mul_left' tot _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [show (2:ℝ) ^ (16 * Z.card) = Real.exp ((16 * Z.card : ℕ) * Real.log 2) by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)], ← Real.exp_add, ← Real.exp_add]
        congr 1; push_cast; ring
end FH.PC
#print axioms FH.PC.gam_small
