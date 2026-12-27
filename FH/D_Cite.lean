/-
FH.D_Cite: Theorem D.19 as an application of Theorem D.17, Lemma D.18, Lemma D.16(i), Theorem E.15(7) and the
combinatorial core `Core_placement`. All hypotheses of the cited statements are discharged here (or in the imported
files, all proved). Theorem D.17 from its citations is in FH.D_CiteMain17. No step of the proof of D.19 other than the placement of pins is assumed.
-/
import FH.D_Cite19
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {A : PriorPreds} {P₀ : Params} {c : DConst}

/-- what is known about the pins at one member of the sequence -/
structure GoodPins (P : Params) (c : DConst) (Q : Box) (lam : Record) (j₀ : ℕ) (n : Tile → ℕ) (sg : Tile → ℤ) (A₅ : ℝ)
    {N : ℕ} (u : Fin N → Unit1) (f : Fin N → Face) (s : Fin N → ℝ) : Prop where
  sl : PinSlots P c.Csep Q lam u f s
  num : N = ∑ A ∈ tilesAt j₀, n A
  cls : ∀ t ∈ slotSet c.Csep Q s, ClassA P A₅ c.Csep Q (addPins lam u f t)
  sgn : ∀ t ∈ slotSet c.Csep Q s, ∀ T ∈ allTiles P.B Q,
    |(sumDn (pinsOn u f t Q T) : ℝ) - dyad j₀ (fun A => ((sg A * n A : ℤ) : ℝ)) T| ≤ 1

theorem tileIdx_of_mem {B : ℕ} {Q : Box} {T : Tile} (h : T ∈ allTiles B Q) : TileIdx T := (mem_tilesAt_D.1 (mem_allTiles h).2).2

theorem self_mem_slotSet {C : ℝ} {Q : Box} (h : 0 ≤ Q.s) {N : ℕ} (s : Fin N → ℝ) : s ∈ slotSet C Q s := fun i =>
  ⟨le_rfl, by have := Real.rpow_nonneg h (-C); linarith⟩

set_option maxHeartbeats 1000000 in
/-- The paragraphs "Pins" and "Adjusted record" for large `D`. -/
theorem goodPins_eventually (hcore : Core_placement P₀ c) (R : Run A P₀ c) (Q : ℕ → Box) (lam : ℕ → Record)
    (H : ℕ → ℝ≥0∞) (hQ : ∀ n, (Q n).s = R.D n ∧ (Q n).IsCube)
    (hadm : ∀ n, ¬ Screened (R.S n).P (H n) (R.D n) ∧ Admitted (R.S n).P (H n) (Q n) (lam n))
    (hamp : ∀ᶠ n in atTop, amp (R.S n).P (H n) (R.D n) = R.D n ^ (-(R.S n).P.γ))
    (j₀ : ℕ) (nA : ℕ → Tile → ℕ) (sg : ℕ → Tile → ℤ) (hsg : ∀ n A, sg n A = 1 ∨ sg n A = -1)
    (hsum : ∀ᶠ n in atTop, ∑ A ∈ tilesAt j₀, sg n A * nA n A = netCount (Q n) (lam n))
    {K : ℝ} (hK0 : 0 < K) (hK : ∀ᶠ n in atTop, ∀ A ∈ tilesAt j₀, (nA n A : ℝ) ≤ K * (R.D n ^ (-P₀.γ) * R.D n ^ 2)) :
    ∀ᶠ n in atTop, ∃ (N : ℕ) (u : Fin N → Unit1) (f : Fin N → Face) (s : Fin N → ℝ),
      GoodPins (R.S n).P c (Q n) (lam n) j₀ (nA n) (sg n) (A5of (6 * 16 ^ j₀ * K)) u f s := by
  have he := R.exp
  have hγ : 0 < P₀.γ := by linarith [he.θpos, he.θγ]
  obtain ⟨D₀, hD₀⟩ := hcore j₀
  have hd1 := (R.ok 0).d1
  have hs0 := (R.ok 0).same
  have hBpos : 0 < P₀.B := by
    obtain ⟨i, hi⟩ := hd1.Bdy
    rw [← hs0.B, hi]; exact Nat.mul_pos (by norm_num [b₀]) (by positivity)
  have hBR : (0 : ℝ) < P₀.B := by exact_mod_cast hBpos
  obtain ⟨D₁, hD₁⟩ := lastLevel_tendsto hBpos j₀
  have hh0 : 0 < P₀.h₀ := by rw [← hs0.h₀]; exact hd1.h0pos
  have hC0 : 0 < P₀.C₀ := by rw [← hs0.C₀]; exact hd1.C0pos
  set K₂ : ℝ := 6 * 16 ^ j₀ * K with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  have hsm := R.Dneg hγ
  have ev1 : ∀ᶠ n in atTop, K₂ * R.D n ^ (-P₀.γ) ≤ P₀.h₀ / 4 := by
    have := hsm.const_mul K₂
    rw [mul_zero] at this
    exact this.eventually_le_const (by linarith)
  have ev2 : ∀ᶠ n in atTop, K * R.D n ^ (-P₀.γ) * (4 * P₀.B ^ 2 * 4 ^ j₀) ≤ 1 := by
    have := (hsm.const_mul K).mul_const (4 * (P₀.B : ℝ) ^ 2 * 4 ^ j₀)
    rw [mul_zero, zero_mul] at this
    exact this.eventually_le_const one_pos
  have ev3 := (R.Dpow (show 0 < 3 * P₀.σ by linarith [he.σpos])).eventually_ge_atTop
    (6 * (P₀.h₀ / 4 * (2 * P₀.B) ^ 2 + 1))
  have ev4 := (R.Dpow (show 0 < 2 * P₀.σ by linarith [he.σpos])).eventually_ge_atTop (P₀.h₀ / P₀.C₀)
  filter_upwards [hamp, hsum, hK, ev1, ev2, ev3, ev4, R.top.eventually_ge_atTop D₀, R.top.eventually_ge_atTop D₁,
    R.top.eventually_ge_atTop (P₀.B : ℝ)] with n h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hsame := (R.ok n).same
  have hQs := (hQ n).1
  have hD0 : 0 < R.D n := by linarith [R.one n]
  have hcap : ∀ A ∈ tilesAt j₀, (nA n A : ℝ) ≤ 4 ^ (lastLevel (R.S n).P.B (Q n).s - j₀) := by
    intro A hA
    refine (h3 A hA).trans ?_
    rw [hsame.B]
    have hj : j₀ ≤ lastLevel P₀.B (Q n).s := hD₁ _ (by rw [hQs]; exact h9)
    have e : (4 : ℝ) ^ lastLevel P₀.B (Q n).s = 4 ^ j₀ * 4 ^ (lastLevel P₀.B (Q n).s - j₀) := by
      rw [← pow_add]; congr 1; omega
    have h11 := lt_two_pow_lastLevel (B := P₀.B) (Q := Q n)
    rw [hQs, div_lt_iff₀ hBR] at h11
    have h12 : R.D n ^ 2 ≤ 4 * (P₀.B : ℝ) ^ 2 * 4 ^ lastLevel P₀.B (R.D n) := by
      have e4 : (4 : ℝ) ^ lastLevel P₀.B (R.D n) = (2 ^ lastLevel P₀.B (R.D n)) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [e4]
      calc R.D n ^ 2 ≤ (2 * 2 ^ lastLevel P₀.B (R.D n) * P₀.B) ^ 2 := by gcongr
        _ = _ := by ring
    rw [hQs] at e ⊢
    rw [e] at h12
    have hp : (0 : ℝ) < 4 ^ (lastLevel P₀.B (R.D n) - j₀) := by positivity
    have hg : 0 < R.D n ^ (-P₀.γ) := by positivity
    calc K * (R.D n ^ (-P₀.γ) * R.D n ^ 2) ≤ K * (R.D n ^ (-P₀.γ) *
          (4 * (P₀.B : ℝ) ^ 2 * (4 ^ j₀ * 4 ^ (lastLevel P₀.B (R.D n) - j₀)))) := by gcongr
      _ = K * R.D n ^ (-P₀.γ) * (4 * P₀.B ^ 2 * 4 ^ j₀) * 4 ^ (lastLevel P₀.B (R.D n) - j₀) := by ring
      _ ≤ 1 * 4 ^ (lastLevel P₀.B (R.D n) - j₀) := by gcongr
      _ = _ := one_mul _
  have hreg := (hadm n).1
  have had := (hadm n).2
  obtain ⟨N, u, f, s, hsl, hN, hdn, hcnt⟩ := hD₀ (R.S n) (R.ok n) (Q n) (lam n) (hQ n).2 (by rw [hQs]; exact h8)
    had.1 had.2.2.2.1 (nA n) (sg n) (hsg n) hcap
  refine ⟨N, u, f, s, hsl, hN, fun t ht => ?_, fun t ht T hT => (hcnt t ht T hT).2⟩
  refine classA_addPins (H := H n) (R.ok n).exp (R.ok n).d1 (by rw [hsame.B, hQs]; exact h10) (by rw [hQs]; exact hreg) had
    (by rw [hQs]; exact h1) hsl ht hK₂0.le ?_ ?_ ?_ ?_ ?_
  · intro T hT
    have a1 := (abs_le.1 (hcnt t ht T hT).1).2
    have a2 := dyad_le (j₀ := j₀) (r := fun A => (nA n A : ℝ)) (M := K * (R.D n ^ (-P₀.γ) * R.D n ^ 2)) (by positivity)
      (fun A hA => by rw [abs_of_nonneg (by positivity)]; exact h3 A hA) (tileIdx_of_mem hT)
    have a3 := (abs_le.1 a2).2
    have e : 6 * 16 ^ j₀ * (K * (R.D n ^ (-P₀.γ) * R.D n ^ 2)) / 4 ^ T.j =
        K₂ * (Q n).s ^ (-(R.S n).P.γ) * T.width (Q n) ^ 2 := by
      unfold Tile.width
      rw [hQs, hsame.γ, hK₂]
      have : (4 : ℝ) ^ T.j = (2 ^ T.j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this]; field_simp
    linarith
  · rw [hQs, hsame.γ, hsame.h₀]; exact h4
  · rw [hQs, hsame.γ, hsame.B, hsame.σ, Real.rpow_add hD0, Real.rpow_two]
    have : 6 * (K₂ * R.D n ^ (-P₀.γ) * (2 * P₀.B) ^ 2 + 1) ≤ R.D n ^ (3 * P₀.σ) := le_trans (by gcongr) h6
    rw [mul_comm (R.D n ^ 2)]
    gcongr
  · rw [hQs, hsame.h₀, hsame.C₀, hsame.σ]
    rw [div_le_iff₀ hC0] at h7; linarith
  · rw [hdn, h2]

theorem log_small {g : ℝ} (hg : g < 1) (R : Run A P₀ c) (k₁ k₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, k₁ * Real.log (R.D n) + k₂ ≤ ε * (R.D n ^ (-g) * R.D n) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 - g)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by linarith)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => x ^ (-(1 - g))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by linarith)
  have h3 := ((h1.const_mul k₁).add (h2.const_mul k₂)).comp R.top
  rw [mul_zero, mul_zero, add_zero] at h3
  filter_upwards [h3.eventually_le_const hε] with n hn
  have hD0 : 0 < R.D n := by linarith [R.one n]
  have e : R.D n ^ (-g) * R.D n = R.D n ^ (1 - g) := by
    rw [show 1 - g = -g + 1 by ring, Real.rpow_add hD0, Real.rpow_one]
  rw [e]
  simp only [Function.comp] at hn
  rw [Real.rpow_neg hD0.le] at hn
  have hp : 0 < R.D n ^ (1 - g) := by positivity
  have e2 : k₁ * (Real.log (R.D n) / R.D n ^ (1 - g)) + k₂ * (R.D n ^ (1 - g))⁻¹ =
      (k₁ * Real.log (R.D n) + k₂) / R.D n ^ (1 - g) := by field_simp
  rw [e2, div_le_iff₀ hp] at hn
  exact hn

set_option maxHeartbeats 2000000 in
/-- **Theorem D.19 from its citations.** -/
theorem D_19_of_citations {cper C₃ Cq : ℝ} (hcper : 0 < cper) (h16 : D_16_i A P₀ c cper C₃ Cq) (h157 : E_15_7)
    (h18 : D_18 P₀ c) (h17 : D_17 A P₀ c) (hcore : Core_placement P₀ c) : D_19 A P₀ c := by
  intro R qj q hq H Hact lm Q lam ext l hH hlm hlam hQ hadm hflux
  have he := R.exp
  have hγ : 0 < P₀.γ := by linarith [he.θpos, he.θγ]
  have hle : ∀ n, Hact n ≤ H n := by
    intro n
    rcases (hH n).2.2 with h | h
    · exact h.2.2
    · exact absurd h.1 (hH n).1
  have hHa : ∀ n, Hact n ≠ ⊤ := fun n => ne_top_of_le_ne_top (hH n).1 (hle n)
  have hamp := amp_eventually R H Hact hlm hle hlam
  refine ⟨hamp, fun C hC => ?_⟩
  have hQ' : ∀ n, (Q n).s = R.D n ∧ (Q n).IsCube := fun n => ⟨(hQ n).1, (hQ n).2.1⟩
  have hE1 : E1 q := by
    obtain ⟨_, _, h1, h2, _⟩ := h16 R qj q hq
    exact ⟨h1, cper, C₃, hcper, fun z => ⟨(h2 z).1, (h2 z).2.1⟩⟩
  obtain ⟨J, j₀, r, hJ, hN, hrs, hsig, hcost⟩ := h157 q hE1 l (E14_limit R Q lam H l hQ' hadm hamp hflux) lm hlm C hC
  -- normalisation
  set x : ℕ → ℝ := fun n => R.D n ^ (-P₀.γ) * R.D n ^ 2 with hx
  have hD0 : ∀ n, 0 < R.D n := fun n => by linarith [R.one n]
  have hxpos : ∀ n, 0 < x n := fun n => by have := hD0 n; positivity
  have hxT : Tendsto x atTop atTop := by
    refine (R.Dpow (show 0 < 2 - P₀.γ by linarith [he.γhalf])).congr fun n => ?_
    simp only [hx]
    rw [show 2 - P₀.γ = -P₀.γ + 2 by ring, Real.rpow_add (hD0 n), Real.rpow_two]
  have hampx : ∀ᶠ n in atTop, amp (R.S n).P (H n) (R.D n) * R.D n ^ 2 = x n := by
    filter_upwards [hamp] with n hn; rw [hn, (R.ok n).same.γ]
  have hfl : ∀ T, TileIdx T → Tendsto (fun n => flux (R.S n).P (Q n) (lam n) T / x n) atTop (𝓝 (l T)) := by
    intro T hT
    refine (hflux T hT).congr' ?_
    filter_upwards [hampx] with n hn; rw [hn]
  have hm : Tendsto (fun n => (netCount (Q n) (lam n) : ℝ) / x n) atTop (𝓝 (∑ A ∈ tilesAt j₀, r A)) := by
    rw [hrs]
    have h1 : Tendsto (fun n => ∑ T ∈ tilesAt 0, flux (R.S n).P (Q n) (lam n) T / x n) atTop (𝓝 (tot l)) :=
      tendsto_finset_sum _ fun T hT => hfl T (by obtain ⟨h0, h⟩ := mem_tilesAt_D.1 hT; rw [TileIdx, h0]; exact h)
    refine h1.congr fun n => ?_
    rw [← Finset.sum_div, net_eq_sum_flux (hadm n).2.1 (hadm n).2.2.1]
  have hne : (tilesAt j₀).Nonempty := ⟨⟨.tlo, j₀, 0, 0⟩, mem_tilesAt_D.2 ⟨rfl, by positivity, by positivity⟩⟩
  obtain ⟨nA, sg, hsg, hsum, hsgT, hnT, htot⟩ := exists_counts hne r _ x hxT hm
  -- a bound for the counts
  set K : ℝ := ∑ A ∈ tilesAt j₀, |r A| + 1 with hKdef
  have hKs : 0 ≤ ∑ A ∈ tilesAt j₀, |r A| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hK0 : 0 < K := by linarith
  have hK : ∀ᶠ n in atTop, ∀ A ∈ tilesAt j₀, (nA n A : ℝ) ≤ K * (R.D n ^ (-P₀.γ) * R.D n ^ 2) := by
    rw [Finset.eventually_all]
    intro A hA
    have : |r A| < K := by
      have := Finset.single_le_sum (f := fun A => |r A|) (fun _ _ => abs_nonneg _) hA
      simp only at this; linarith
    filter_upwards [(hnT A hA).eventually_le_const this] with n hn
    rwa [div_le_iff₀ (hxpos n)] at hn
  have hgood := goodPins_eventually hcore R Q lam H hQ' hadm hamp j₀ nA sg hsg hsum hK0 hK
  set A₅ := A5of (6 * 16 ^ j₀ * K)
  -- total number of pins
  set Ntot : ℕ → ℕ := fun n => ∑ A ∈ tilesAt j₀, nA n A with hNtot
  have hNT : Tendsto (fun n => (Ntot n : ℝ) / x n) atTop (𝓝 (∑ A ∈ tilesAt j₀, |r A|)) := by
    refine (tendsto_finset_sum _ fun A hA => hnT A hA).congr fun n => ?_
    simp only [hNtot]; push_cast; rw [Finset.sum_div]
  have hNK : ∀ᶠ n in atTop, (Ntot n : ℝ) ≤ K * x n := by
    filter_upwards [hNT.eventually_le_const (show ∑ A ∈ tilesAt j₀, |r A| < K by linarith)] with n hn
    rwa [div_le_iff₀ (hxpos n)] at hn
  -- splitting of the cost
  have hsplit : ∃ C₁ L : ℝ, costI q J < ENNReal.ofReal C₁ ∧ C₁ + L < C ∧ ∀ ε > 0, ∀ᶠ n in atTop,
      (Hact n).toReal * ((Ntot n : ℝ) - mAbs (Q n) (lam n)) ≤ (L + ε) * (x n * (R.D n ^ (-P₀.γ) * R.D n)) := by
    by_cases hlt : lm = ⊤
    · rw [if_pos hlt, add_zero] at hcost
      obtain ⟨C₁, _, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hcost
      have h3 : C₁ < C := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ‹_›).1 h2
      refine ⟨C₁, 0, h1, by linarith, fun ε hε => ?_⟩
      have hs' : (∀ A ∈ tilesAt j₀, 0 ≤ r A) ∨ (∀ A ∈ tilesAt j₀, r A ≤ 0) := by
        rcases hsig hlt with h | h
        · exact Or.inl h.2
        · exact Or.inr h.2
      filter_upwards [htot hs'] with n hn
      have : (Ntot n : ℝ) = mAbs (Q n) (lam n) := by unfold mAbs; exact_mod_cast hn
      rw [this, sub_self, mul_zero]
      have := hxpos n; have := hD0 n; positivity
    · rw [if_neg hlt] at hcost
      have hΔ : 0 ≤ ∑ A ∈ tilesAt j₀, |r A| - |tot l| := by
        rw [← hrs]; linarith [Finset.abs_sum_le_sum_abs r (tilesAt j₀)]
      set Δ := ∑ A ∈ tilesAt j₀, |r A| - |tot l| with hΔd
      have hcT : costI q J ≠ ⊤ := ne_top_of_le_ne_top hcost.ne_top le_self_add
      have hC0 : 0 < C := ENNReal.ofReal_pos.1 (lt_of_le_of_lt (zero_le _) hcost)
      have h1 : (costI q J).toReal + lm.toReal * Δ < C := by
        have h2 := (ENNReal.toReal_lt_toReal hcost.ne_top ENNReal.ofReal_ne_top).2 hcost
        rwa [ENNReal.toReal_add hcT (ENNReal.mul_ne_top hlt ENNReal.ofReal_ne_top), ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hΔ, ENNReal.toReal_ofReal hC0.le] at h2
      refine ⟨(costI q J).toReal + (C - ((costI q J).toReal + lm.toReal * Δ)) / 2, lm.toReal * Δ, ?_, by linarith, ?_⟩
      · rw [← ENNReal.ofReal_toReal hcT]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 (by
          rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; linarith)
      · intro ε hε
        have h2 : Tendsto (fun n => (lamD (R.S n).P (H n) (Hact n) (R.D n)).toReal *
            ((Ntot n : ℝ) / x n - |(netCount (Q n) (lam n) : ℝ) / x n|)) atTop (𝓝 (lm.toReal * Δ)) := by
          have := hm.abs
          rw [hrs] at this
          exact ((ENNReal.tendsto_toReal hlt).comp hlam).mul (hNT.sub this)
        filter_upwards [h2.eventually_le_const (show lm.toReal * Δ < lm.toReal * Δ + ε by linarith), hamp] with n hn ha
        have hd := hD0 n
        have hxn := hxpos n
        have hap : 0 < R.D n ^ (-P₀.γ) * R.D n := by positivity
        rw [(R.ok n).same.γ] at ha
        have e : (lamD (R.S n).P (H n) (Hact n) (R.D n)).toReal = (Hact n).toReal / (R.D n ^ (-P₀.γ) * R.D n) := by
          unfold lamD; rw [ha, ENNReal.toReal_div, ENNReal.toReal_ofReal hap.le]
        rw [e, abs_div, abs_of_pos hxn, ← sub_div, div_mul_div_comm, div_le_iff₀ (by positivity)] at hn
        unfold mAbs
        linarith
  obtain ⟨C₁, L, hC₁, hCL, hLT⟩ := hsplit
  -- the subsequence on which the pins exist, and the worst times
  obtain ⟨k, hk⟩ := eventually_atTop.1 hgood
  have hφ : Tendsto (fun n => n + k) atTop atTop := tendsto_add_atTop_nat k
  have hg' : ∀ n, _ := fun n => hk (n + k) (by omega)
  choose N u f s hG using hg'
  classical
  set bad : ∀ n, (Fin (N n) → ℝ) → Prop := fun n t => ¬ lower ((R.S (n + k)).P.p * (Q (n + k)).vol -
    C₁ * TR (R.S (n + k)).P (R.D (n + k))) (Zfree (R.S (n + k)) 0 (ext (n + k)) (Q (n + k))
      (addPins (lam (n + k)) (u n) (f n) t)) with hbad
  have hts : ∀ n, ∃ t ∈ slotSet c.Csep (Q (n + k)) (s n), (∃ t' ∈ slotSet c.Csep (Q (n + k)) (s n), bad n t') → bad n t := by
    intro n
    by_cases h : ∃ t' ∈ slotSet c.Csep (Q (n + k)) (s n), bad n t'
    · obtain ⟨t', h1, h2⟩ := h; exact ⟨t', h1, fun _ => h2⟩
    · exact ⟨s n, self_mem_slotSet (by rw [(hQ _).1]; exact (hD0 _).le) _, fun h' => absurd h' h⟩
  choose t ht htb using hts
  have hfit : ∀ n (t : Fin (N n) → ℝ), (ext (n + k)).fits (Q (n + k)) (addPins (lam (n + k)) (u n) (f n) t) := by
    intro n t
    have := (hQ (n + k)).2.2
    cases he : ext (n + k) with
    | open_ => trivial
    | cond h => rw [he] at this; exact ⟨this.out, this.lo⟩
  have hk0 : (128 : ℝ) ≤ c.k₀ := by
    have h := (R.ok 0).d1
    have h1 := h.cPb
    have h2 := h.k0
    have : (0 : ℝ) ≤ (R.S 0).P.B := by positivity
    norm_num [b₀] at h1
    linarith
  have hD17 := h17 (R.sub _ hφ) qj q (hq.sub hφ) (fun n => Q (n + k))
    (fun n => addPins (lam (n + k)) (u n) (f n) (t n)) (fun n => ext (n + k)) A₅ c.Csep (fun T => l T - dyad j₀ r T)
    (fun n => ⟨(hQ _).1, by
      obtain ⟨h1, h2, h3, h4⟩ := (hQ (n + k)).2.1
      have h5 : |((Q (n + k)).L1 : ℝ) - (Q (n + k)).s| ≤ c.k₀ := h3.trans (by norm_num [b₀]; linarith)
      exact ⟨h1, h5, by rw [← h2]; exact h5, by rw [h4, sub_self, abs_zero]; linarith⟩, hfit n _⟩)
    (fun n => (hG n).cls _ (ht n)) ?_ ?_ C₁ ?_
  rotate_left
  · -- limit fluxes of the adjusted record
    intro T hT
    have h1 := (hfl T hT).comp hφ
    have hBpos : 0 < P₀.B := by
      obtain ⟨i, hi⟩ := (R.ok 0).d1.Bdy
      rw [← (R.ok 0).same.B, hi]; exact Nat.mul_pos (by norm_num [b₀]) (by positivity)
    obtain ⟨D₁, hD₁⟩ := lastLevel_tendsto hBpos T.j
    have h2 := (dyad_tendsto (r := fun n A => ((sg n A * nA n A : ℤ) : ℝ) / x n) hsgT hT).comp hφ
    have h3 : Tendsto (fun n => (x (n + k))⁻¹) atTop (𝓝 0) := (tendsto_inv_atTop_zero.comp hxT).comp hφ
    have h4 : Tendsto (fun n => (sumDn (pinsOn (u n) (f n) (t n) (Q (n + k)) T) : ℝ) / x (n + k)) atTop
        (𝓝 (dyad j₀ r T)) := by
      rw [← tendsto_sub_nhds_zero_iff] at h2 ⊢
      have h5 : Tendsto (fun n => (sumDn (pinsOn (u n) (f n) (t n) (Q (n + k)) T) : ℝ) / x (n + k) -
          dyad j₀ (fun A => ((sg (n + k) A * nA (n + k) A : ℤ) : ℝ) / x (n + k)) T) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ h3
        filter_upwards [hφ.eventually (R.top.eventually_ge_atTop D₁)] with n hn
        have hmem : T ∈ allTiles (R.S (n + k)).P.B (Q (n + k)) := by
          unfold allTiles
          refine Finset.mem_biUnion.2 ⟨T.j, Finset.mem_range.2 ?_, mem_tilesAt_D.2 ⟨rfl, hT⟩⟩
          have := hD₁ (Q (n + k)) (by rw [(hQ _).1]; exact hn)
          rw [(R.ok _).same.B]; omega
        have h6 := (hG n).sgn _ (ht n) T hmem
        rw [dyad_div, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos (hxpos _), div_eq_mul_inv]
        have := inv_pos.2 (hxpos (n + k))
        calc _ ≤ 1 * (x (n + k))⁻¹ := by gcongr
          _ = _ := one_mul _
      have := h5.add h2
      rw [add_zero] at this
      refine this.congr fun n => ?_
      simp only [Function.comp]; ring
    refine (h1.sub h4).congr fun n => ?_
    simp only [Function.comp, Run.sub, aR, hx, flux_addPins, (R.ok (n + k)).same.γ]
    rw [sub_div]
  · -- total
    have h1 : tot (fun T => l T - dyad j₀ r T) = tot l - tot (dyad j₀ r) := by unfold tot; rw [Finset.sum_sub_distrib]
    rw [h1, tot_dyad, hrs, sub_self]
  · exact lt_of_le_of_lt (iInf₂_le J ⟨hJ, hN⟩) hC₁
  -- conclusion
  obtain ⟨C18, h18⟩ := h18
  set τ' : ℝ := Real.log (Real.sqrt 2 * P₀.τ) with hτ'
  set η : ℝ := (C - (C₁ + L)) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hall : ∀ᶠ n in atTop, ∀ t ∈ slotSet c.Csep (Q (n + k)) (s n), ¬ bad n t := by
    filter_upwards [hD17] with n hn t' ht' hb
    exact htb n ⟨t', ht', hb⟩ hn
  have hmain : ∀ᶠ n in atTop, lower ((R.S (n + k)).P.p * (Q (n + k)).vol - C * TT (R.S (n + k)).P (H (n + k)) (R.D (n + k)) -
      (Hact (n + k)).toReal * mAbs (Q (n + k)) (lam (n + k)))
      (Zcirc (R.S (n + k)).P (gOf (Hact (n + k))) 0 (PhiOn (R.S (n + k)).Φ (Q (n + k)) (ext (n + k))) (Q (n + k)) (lam (n + k))) := by
    filter_upwards [hall, hφ.eventually (hLT η hη0), hφ.eventually hamp, hφ.eventually hNK,
      hφ.eventually (log_small (g := P₀.γ) (by linarith [he.γhalf]) R |c.Csep| (|τ'| + |C18|) (show 0 < η / K by positivity))]
      with n h1 h2 h3 h4 h5
    set n' := n + k
    have hsame := (R.ok n').same
    have hd := hD0 n'
    have hgg := (hG n)
    have h6 := h18 (R.S n') (R.ok n') c.Csep (Hact n') (hHa n') (Q n') (lam n') (ext n') (N n) (u n) (f n) (s n)
      (by rw [(hQ n').1]; exact R.one n')
      (fun a ha => ⟨((hadm n').2.1 a ha).1, ((hadm n').2.1 a ha).2.1, ((hadm n').2.1 a ha).2.2.1⟩) (hQ n').2.2 hgg.sl
      ((R.S n').P.p * (Q n').vol - C₁ * TR (R.S n').P (R.D n')) (fun t' ht' => not_not.1 (h1 t' ht'))
    refine le_trans ?_ h6
    rw [EReal.coe_le_coe_iff]
    have hNn : (N n : ℝ) = Ntot n' := by exact_mod_cast hgg.num
    have hT1 : TT (R.S n').P (H n') (R.D n') = x n' * (R.D n' ^ (-P₀.γ) * R.D n') := by
      unfold TT; rw [h3, hsame.γ]; simp only [hx]; ring
    have hT2 : TR (R.S n').P (R.D n') = x n' * (R.D n' ^ (-P₀.γ) * R.D n') := by
      unfold TR aR; rw [hsame.γ]; simp only [hx]; ring
    have hlog : Real.log (Real.sqrt 2 * gOf (Hact n') * (R.S n').P.τ * (Q n').s ^ (-c.Csep)) =
        τ' - (Hact n').toReal - c.Csep * Real.log (R.D n') := by
      have hg : gOf (Hact n') = Real.exp (-(Hact n').toReal) := by unfold gOf; rw [if_neg (hHa n')]
      have h2' : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      have hτ := P₀.hτ
      rw [hg, hsame.τ, (hQ n').1, show Real.sqrt 2 * Real.exp (-(Hact n').toReal) * P₀.τ * R.D n' ^ (-c.Csep) =
        (Real.sqrt 2 * P₀.τ) * Real.exp (-(Hact n').toReal) * R.D n' ^ (-c.Csep) by ring,
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp,
        Real.log_rpow hd]
      ring
    rw [hlog, hT1, hT2, hNn]
    set X := x n' * (R.D n' ^ (-P₀.γ) * R.D n') with hX
    set NN : ℝ := (Ntot n' : ℝ) with hNN
    have hNN0 : 0 ≤ NN := by positivity
    have hld : 0 ≤ Real.log (R.D n') := Real.log_nonneg (R.one n')
    have he0 := (R.ok n').eps
    have he1 := (R.ok n').pot.small
    have b1 : NN * (|c.Csep| * Real.log (R.D n') + (|τ'| + |C18|)) ≤ η * X := by
      calc _ ≤ (K * x n') * (η / K * (R.D n' ^ (-P₀.γ) * R.D n')) := by
            have := hxpos n'
            exact mul_le_mul h4 h5 (by positivity) (by positivity)
        _ = η * X := by rw [hX]; field_simp
    have b2 : -(NN * (|c.Csep| * Real.log (R.D n') + (|τ'| + |C18|))) ≤
        NN * (τ' - c.Csep * Real.log (R.D n')) - C18 * (R.S n').P.ε₀ * NN := by
      have c1 : c.Csep * Real.log (R.D n') ≤ |c.Csep| * Real.log (R.D n') := by gcongr; exact le_abs_self _
      have c2 := neg_abs_le τ'
      have c3 : C18 * (R.S n').P.ε₀ ≤ |C18| := by
        calc C18 * (R.S n').P.ε₀ ≤ |C18| * (R.S n').P.ε₀ := by gcongr; exact le_abs_self _
          _ ≤ |C18| * 1 := by gcongr
          _ = _ := mul_one _
      nlinarith
    have b3 : (Hact n').toReal * (NN - mAbs (Q n') (lam n')) ≤ (L + η) * X := h2
    have b4 : C₁ + L + 2 * η = C := by rw [hη]; ring
    have b5 : C * X = C₁ * X + L * X + η * X + η * X := by rw [← b4]; ring
    nlinarith
  exact (eventually_atTop.1 hmain).elim fun a ha => eventually_atTop.2 ⟨a + k, fun n hn => by
    have := ha (n - k) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this⟩

#print axioms D_19_of_citations
end FH
