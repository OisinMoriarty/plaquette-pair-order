/-
FH.SH_D20c: **Lemma D.20** as `DR.D_20g` from (P5) (`DR.D_14g`) and the repaired Lemma D.8′ (`D8atO`): the limit `D → ∞`. Order of the constants: `M₀ = 2^e` from `ε` (visited sum), then everything else is `o(T)` at fixed `e`.
No axioms, no `sorry`.
-/
import FH.SH_D20b
import FH.SH_RStatement
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH
open FH
variable {A : PriorPreds} {P₀ : Params} {c : DConst} {Pal : Palette} {Ok : State → ℝ → Prop}
set_option maxHeartbeats 2000000 in
/-- the error of all cells is `o(T)` at fixed `e` -/
theorem err_small {σ ζ : ℝ} (hσ : 0 < σ) (hσ1 : 40 * σ ≤ 1) (hζ : ζ ≤ 1 - 14 * σ) {L C3 K' rs CA K1 lt Cs : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C3) (hK : 0 ≤ K') (hrs : 0 ≤ rs) (hK1 : 0 ≤ K1) (hlt : 0 ≤ lt) (e : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ d₀ : ℝ, 1 ≤ d₀ ∧ ∀ d T : ℝ, d₀ ≤ d → d ^ (2 + 50 * σ) ≤ T →
      8 ^ e * (eA L C3 K' rs (CA / d ^ 2) σ ζ T d + (288 * d ^ 2 + K1 * d ^ 2 * (lt + |Real.log (d ^ (-Cs))|))) + L * C3 * (192 * d ^ 2) ≤ η * T := by
  set Eg := L * (1 + 2 * C3) * (CA ^ 2 + 1) + 288 + K1 * (lt + |Cs|) + L * C3 * 192 with hEg
  have hEg0 : 0 ≤ Eg := by positivity
  set q := L * (1 + 2 * C3) with hq
  have hq0 : 0 ≤ q := by positivity
  obtain ⟨d₁, hd₁, h1⟩ := errB_small hσ hσ1 one_pos K' Eg rs hK hEg0 hrs (show 0 < η / (2 * 8 ^ e) by positivity)
  obtain ⟨d₂, hd₂, h2⟩ := X_small hσ one_pos (show 0 < η / (2 * 8 ^ e * (q + 1)) by positivity)
  refine ⟨max d₁ d₂, hd₁.trans (le_max_left _ _), fun d T hd hT => ?_⟩
  have hd1 : 1 ≤ d := hd₁.trans ((le_max_left _ _).trans hd)
  have hd0 : 0 < d := by linarith
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have a1 := h1 d T ((le_max_left _ _).trans hd) (by rw [one_pow, one_mul]; exact (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)).trans hT)
  have a2 := h2 d T ((le_max_right _ _).trans hd) (by rw [one_pow, one_mul]; exact hT)
  have hl : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hl2 : (1 : ℝ) ≤ (1 + Real.log d) ^ 2 := one_le_pow₀ (by linarith)
  have hl3 : 1 + Real.log d ≤ (1 + Real.log d) ^ 2 := by nlinarith
  set Y := d ^ 2 * (1 + Real.log d) ^ 2 with hY
  have y1 : d ^ 2 ≤ Y := le_mul_of_one_le_right (by positivity) hl2
  have y0 : 0 ≤ Y := by positivity
  have b1 : (CA / d ^ 2) ^ 2 * d ^ 3 ≤ CA ^ 2 * Y := by
    have : (CA / d ^ 2) ^ 2 * d ^ 3 = CA ^ 2 * (1 / d) := by field_simp
    rw [this]; gcongr
    have : 1 / d ≤ 1 := by rw [div_le_one hd0]; exact hd1
    nlinarith
  have b2 : |Real.log (d ^ (-Cs))| ≤ |Cs| * Real.log d := by rw [Real.log_rpow hd0, abs_mul, abs_neg, abs_of_nonneg hl]
  have b3 : K1 * d ^ 2 * (lt + |Real.log (d ^ (-Cs))|) ≤ K1 * (lt + |Cs|) * Y := by
    have : lt + |Real.log (d ^ (-Cs))| ≤ (lt + |Cs|) * (1 + Real.log d) ^ 2 := by
      have c1 : lt ≤ lt * (1 + Real.log d) ^ 2 := le_mul_of_one_le_right hlt hl2
      have c2 : |Cs| * Real.log d ≤ |Cs| * (1 + Real.log d) ^ 2 := by gcongr; linarith
      linarith
    calc _ ≤ K1 * d ^ 2 * ((lt + |Cs|) * (1 + Real.log d) ^ 2) := by gcongr
      _ = _ := by rw [hY]; ring
  have b4 : q * ((CA / d ^ 2) ^ 2 * d ^ 3 + d ^ 2 + d ^ (2 + 20 * σ)) ≤ q * (CA ^ 2 + 1) * Y + q * d ^ (2 + 20 * σ) := by
    calc _ ≤ q * (CA ^ 2 * Y + Y + d ^ (2 + 20 * σ)) := by gcongr
      _ = _ := by ring
  have b5 : q * d ^ (2 + 20 * σ) ≤ η / (2 * 8 ^ e) * T := by
    calc _ ≤ (q + 1) * (η / (2 * 8 ^ e * (q + 1)) * T) := by gcongr; linarith
      _ = _ := by field_simp
  have b6 : K' * (d ^ (4 * σ) * ((1 + d ^ (2 * σ)) * (d ^ 2 + d ^ (-(9 * σ)) * T) + d ^ (-(9 * σ)) * T) + (max rs (2 * d ^ ζ)) * d ^ σ * T / d + d ^ 2 * (1 + Real.log d)) ≤
      K' * (d ^ (4 * σ) * ((1 + d ^ (2 * σ)) * (d ^ 2 + d ^ (-(9 * σ)) * T) + d ^ (-(9 * σ)) * T) + (max rs (2 * d ^ (1 - 14 * σ))) * d ^ σ * T / d + d ^ 2 * (1 + Real.log d)) := by
    have : d ^ ζ ≤ d ^ (1 - 14 * σ) := Real.rpow_le_rpow_of_exponent_le hd1 hζ
    gcongr
  have h8 : (1 : ℝ) ≤ 8 ^ e := one_le_pow₀ (by norm_num)
  have b7 : L * C3 * (192 * d ^ 2) ≤ 8 ^ e * (L * C3 * 192 * Y) := by
    calc _ ≤ 1 * (L * C3 * 192 * Y) := by rw [one_mul, ← mul_assoc]; gcongr
      _ ≤ _ := by gcongr
  have b8 : eA L C3 K' rs (CA / d ^ 2) σ ζ T d + (288 * d ^ 2 + K1 * d ^ 2 * (lt + |Real.log (d ^ (-Cs))|)) + L * C3 * 192 * Y ≤ η / (2 * 8 ^ e) * T + η / (2 * 8 ^ e) * T := by
    unfold eA; rw [← hq]
    have e1 : Eg * Y = q * (CA ^ 2 + 1) * Y + 288 * Y + K1 * (lt + |Cs|) * Y + L * C3 * 192 * Y := by rw [hEg]; ring
    linarith
  calc _ ≤ 8 ^ e * (eA L C3 K' rs (CA / d ^ 2) σ ζ T d + (288 * d ^ 2 + K1 * d ^ 2 * (lt + |Real.log (d ^ (-Cs))|)) + L * C3 * 192 * Y) := by rw [mul_add _ _ (L * C3 * 192 * Y)]; gcongr
    _ ≤ 8 ^ e * (η / (2 * 8 ^ e) * T + η / (2 * 8 ^ e) * T) := by gcongr
    _ = _ := by field_simp; ring
/-- **Lemma D.20** for records whose caps satisfy the order `O`: `DR.D_20g` with this one hypothesis added (it is part of "wall record" in the text, B.D3) -/
def D_20O (O : Params → Box → Record → Prop) (A : PriorPreds) (P₀ : Params) (c : DConst) (Ok : State → ℝ → Prop) : Prop := ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) →
  ∀ (H Hact : ℕ → ℝ≥0∞) (Q : ℕ → Box) (lam : ℕ → Record) (ext : ℕ → Ext),
    (∀ n, H n ≠ ⊤ ∧ H n ≠ 0 ∧ RatesB9 (R.S n).P (H n) (Hact n) (R.D n)) →
    Tendsto (fun n => lamD (R.S n).P (H n) (Hact n) (R.D n)) atTop (𝓝 0) →
    (∀ n, (Q n).s = R.D n ∧ (Q n).IsCube ∧ (ext n).ok (Q n) (lam n)) →
    (∀ n, ¬ Screened (R.S n).P (H n) (R.D n) ∧ Adm (R.S n).P (H n) (Q n) (lam n)) → (∀ n, O (R.S n).P (Q n) (lam n)) →
    ∀ ε > 0, ∀ᶠ n in atTop,
      lower ((R.S n).P.p * (Q n).vol - ε * TT (R.S n).P (H n) (R.D n) - (Hact n).toReal * mAbs (Q n) (lam n))
        (Zcirc (R.S n).P (gOf (Hact n)) 0 (PhiOn (R.S n).Φ (Q n) (ext n)) (Q n) (lam n))
/-- with the trivial order this is `D_20g` -/
theorem D_20O_true : D_20O (fun _ _ _ => True) A P₀ c Ok ↔ DR.D_20g A P₀ c Ok :=
  ⟨fun h R a H Hact Q lam ext b1 b2 b3 b4 => h R a H Hact Q lam ext b1 b2 b3 b4 fun _ => trivial, fun h R a H Hact Q lam ext b1 b2 b3 b4 _ => h R a H Hact Q lam ext b1 b2 b3 b4⟩
/-- the order depends on the caps and on the two words only -/
def CapOnly (O : Params → Box → Record → Prop) : Prop := ∀ P Q (l l' : Record), l.caps = l'.caps → l.wlo = l'.wlo → l.whi = l'.whi → O P Q l → O P Q l'
set_option maxHeartbeats 8000000 in
/-- **Lemma D.20** from (P5) and the one-cell bound. -/
theorem D_20_raw {O : Params → Box → Record → Prop} (hO : CapOnly O) {cH C₁ Cρ : ℝ} (hcH : 0 < cH) (hOkM : ∀ S D, Ok S D → DR.MeasOk S.Φ) (hfit : Pal.Fits P₀.B) (hnum : 2 * (P₀.B ^ 2 + 16) ≤ Pal.N)
    (h14 : DR.D_14g A P₀ c Pal Ok) (h8 : RawBound (fun S => Supp S.Φ) O P₀ c Pal cH C₁ Cρ) : D_20O O A P₀ c Ok := by
  classical
  intro R hRO H Hact Q lam ext hH hlam hQ hadm hOr ε hε
  have he := R.exp
  have hσ := he.σpos
  have hγ : 0 < P₀.γ := by linarith [he.θpos, he.θγ]
  have hs0 := (R.ok 0).same
  have hd0 := (R.ok 0).d1
  have hh0 : 0 < P₀.h₀ := by rw [← hs0.h₀]; exact hd0.h0pos
  have hC0 : 0 < P₀.C₀ := by rw [← hs0.C₀]; exact hd0.C0pos
  have hhs : 0 < c.hstar := hd0.hspos
  have hsep : 10 ≤ c.Csep := hd0.sep
  have hσ1 : 40 * P₀.σ ≤ 1 := by linarith [he.s1]
  have hζ : P₀.ζ ≤ 1 - 14 * P₀.σ := by linarith [he.s2]
  obtain ⟨L, hL1, h14⟩ := DR.D_14g_one h14
  have hL : 0 ≤ L := by linarith
  obtain ⟨K', L₀, hK', hraw⟩ := h8 (2 * (P₀.B : ℝ)) c.Csep le_rfl
  obtain ⟨C18, h18⟩ := FH.HX.Sh.D_18v_proof P₀ c
  set C3 := |C₁| + |Cρ| with hC3
  have hC30 : 0 ≤ C3 := by positivity
  obtain ⟨e, he1, he0⟩ : ∃ e : ℕ, L * C3 * 10 * ((2 : ℝ) ^ (-P₀.σ)) ^ e ≤ ε / 8 ∧ 1 ≤ e := by
    have : Tendsto (fun e : ℕ => L * C3 * 10 * ((2 : ℝ) ^ (-P₀.σ)) ^ e) atTop (𝓝 (L * C3 * 10 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).const_mul _
    rw [mul_zero] at this
    obtain ⟨e, h⟩ := eventually_atTop.1 (this.eventually_le_const (show 0 < ε / 8 by positivity))
    exact ⟨max e 1, h _ (le_max_left _ _), le_max_right _ _⟩
  obtain ⟨Dp, hpl⟩ := FH.K.placement P₀ c e
  set CA : ℝ := (1 + 24 * Ys (2 * 4 ^ e) e) * (2 ^ e) ^ 2 with hCA
  set K1 : ℝ := 8 * ((P₀.B : ℝ) ^ 2 + 8) with hK1
  obtain ⟨d₀, hd₀, herr⟩ := err_small hσ hσ1 hζ (L := L) (C3 := C3) (K' := K') (rs := 2 * (P₀.B : ℝ)) (CA := CA) (K1 := K1) (lt := |Real.log (P₀.τ / 2)|) (Cs := c.Csep) hL hC30 hK' (by positivity) (by positivity) (abs_nonneg _) e (show 0 < ε / 8 by positivity)
  obtain ⟨d₁, -, hz⟩ := FH.X.pow_small he.ζlt (3 * 2 ^ e)
  set CM : ℝ := 6 * 4 ^ e with hCMd
  have hCM : 0 ≤ CM := by positivity
  set τ' : ℝ := Real.log (Real.sqrt 2 * P₀.τ) with hτ'
  have hHa : ∀ n, Hact n ≠ ⊤ := by
    intro n
    rcases (hH n).2.2 with h | h
    · exact ne_top_of_le_ne_top (hH n).1 h.2.2
    · exact absurd h.1 (hH n).1
  have hlr : Tendsto (fun n => (lamD (R.S n).P (H n) (Hact n) (R.D n)).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp hlam
    simpa using this
  have hAsm : 0 < min (1 / 64) (min (min cH (c.hstar / (2 * max c.Cra 1))) c.hstar) := by
    have : 0 < max c.Cra 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    positivity
  have hsq : Tendsto (fun n => CA / R.D n ^ 2) atTop (𝓝 0) := ((tendsto_pow_atTop two_ne_zero).comp R.top).const_div_atTop CA
  have hθ := R.Dneg he.θpos
  have ev1 : ∀ᶠ n in atTop, 12 * 16 ^ e * R.D n ^ (-P₀.θ₁) ≤ P₀.h₀ / 4 := by
    have := hθ.const_mul (12 * 16 ^ e : ℝ); rw [mul_zero] at this; exact this.eventually_le_const (by linarith)
  have ev2 : ∀ᶠ n in atTop, 2 * R.D n ^ (-P₀.θ₁) * (4 * (P₀.B : ℝ) ^ 2 * 4 ^ e) ≤ 1 := by
    have := (hθ.const_mul (2 : ℝ)).mul_const (4 * (P₀.B : ℝ) ^ 2 * 4 ^ e); rw [mul_zero, zero_mul] at this; exact this.eventually_le_const one_pos
  have ev3 := (R.Dpow (show 0 < 3 * P₀.σ by linarith)).eventually_ge_atTop (6 * (P₀.h₀ / 4 * (2 * P₀.B) ^ 2 + 1))
  have ev4 := (R.Dpow (show 0 < 2 * P₀.σ by linarith)).eventually_ge_atTop (P₀.h₀ / P₀.C₀)
  have ev5 := (R.Dpow hσ).eventually_ge_atTop 2
  have ev6 := (R.Dneg (one_pos)).eventually_le_const Pal.hgap
  have ev7 : ∀ᶠ n in atTop, 4 * (4 + (e + 1) * K1 + 1) * R.D n ^ (-(1:ℝ)) ≤ Pal.len := by
    have := (R.Dneg one_pos).const_mul (4 * (4 + (e + 1) * K1 + 1)); rw [mul_zero] at this; exact this.eventually_le_const Pal.hlen
  filter_upwards [R.top.eventually_ge_atTop (max (max d₀ d₁) (max (max Dp L₀) (2 ^ e * (2 * P₀.B + 1)))), hsq.eventually_le_const hAsm, ev1, ev2, ev3, ev4, ev5, ev6, ev7,
    hlr.eventually_le_const (show 0 < ε / (8 * (2 * CM + 1)) by positivity),
    log_small (g := P₀.γ) (by linarith [he.γhalf]) R |c.Csep| (|τ'| + |C18|) (show 0 < ε / (8 * (2 * CM + 1)) by positivity)] with n hbig hAn e1 e2 e3 e4 e5 e6 e7 hlm hlg
  simp only [max_le_iff] at hbig
  obtain ⟨⟨m1, m2⟩, ⟨m3, m4⟩, m5⟩ := hbig
  have hok := R.ok n
  have hsame := hok.same
  have hD1 := R.one n
  have hQn := hQ n
  set S := R.S n with hS
  set D := R.D n with hD
  have hD0 : 0 < D := by linarith
  have p2 : (0:ℝ) < 2 ^ e := by positivity
  set a := amp S.P (H n) D with ha
  have haγ : D ^ (-P₀.γ) ≤ a := by have := FH.amp_ge (P := S.P) (H n) D; rwa [hsame.γ] at this
  have haθ : a ≤ D ^ (-P₀.θ₁) := by
    have h1 : a ≤ max (D ^ (-S.P.γ)) (D ^ (-S.P.θ₁)) := max_le_max le_rfl (min_le_left _ _)
    rw [hsame.γ, hsame.θ₁] at h1
    exact h1.trans (max_le (Real.rpow_le_rpow_of_exponent_le hD1 (by linarith [he.θγ])) le_rfl)
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) haγ
  set T := TT S.P (H n) D with hT
  have hTe : T = a ^ 2 * D ^ 3 := rfl
  have hT0 : 0 < T := by rw [hTe]; positivity
  have haD : D ^ (-P₀.γ) * D ≤ a * D := by gcongr
  have haD2 : 1 ≤ a * D ^ 2 := by
    calc (1 : ℝ) ≤ D ^ (2 - P₀.γ) := Real.one_le_rpow hD1 (by linarith [he.γhalf])
      _ = D ^ (-P₀.γ) * D ^ 2 := by rw [← Real.rpow_natCast D 2, ← Real.rpow_add hD0]; congr 1; push_cast; ring
      _ ≤ _ := by gcongr
  have hTge : D ^ (3 - 2 * P₀.γ) ≤ T := by
    calc D ^ (3 - 2 * P₀.γ) = (D ^ (-P₀.γ)) ^ 2 * D ^ 3 := by
          rw [← Real.rpow_natCast (D ^ (-P₀.γ)) 2, ← Real.rpow_mul hD0.le, ← Real.rpow_natCast D 3, ← Real.rpow_add hD0]; congr 1; push_cast; ring
      _ ≤ _ := by rw [hTe]; gcongr
  have hTσ : D ^ (2 + 50 * P₀.σ) ≤ T := (Real.rpow_le_rpow_of_exponent_le hD1 (by linarith [he.s1])).trans hTge
  have w1 : 2 * (P₀.B : ℝ) < D / 2 ^ e := by rw [lt_div_iff₀ p2]; linarith
  have w3 : 3 * D ^ P₀.ζ ≤ D / 2 ^ e := by rw [le_div_iff₀ p2]; linarith [hz D m2]
  have hzp : 0 < D ^ P₀.ζ := by positivity
  obtain ⟨k, N, u, f, s, hsl, hN, hPn⟩ := pins (H := H n) (Q := Q n) (lam := lam n) (e := e) hok (fun Q lam => hpl S hok Q lam) (by rw [hQn.1]; exact m3) hQn.2.1 (by rw [hQn.1]; exact (hadm n).1) (hadm n).2
    (by rw [hQn.1, hsame.B]; exact w1.le) (by rw [hQn.1, hsame.ζ]; linarith)
    (by rw [hQn.1, hsame.h₀, hsame.B, hsame.σ, Real.rpow_add hD0, Real.rpow_two, mul_comm]; gcongr)
    (by rw [hQn.1, hsame.h₀, hsame.C₀, hsame.σ]; rw [div_le_iff₀ hC0] at e4; linarith)
    (by rw [hQn.1]; exact haD2) (by rw [hQn.1, hsame.h₀]; exact le_trans (by gcongr) e1) (by rw [hQn.1, hsame.B]; exact le_trans (by gcongr) e2)
  have hN2 : (N : ℝ) ≤ 2 * CM * (a * D ^ 2) := by rw [hQn.1] at hN; refine hN.trans (le_of_eq ?_); rw [hCMd]; ring
  have hall : ∀ t ∈ slotSet c.Csep (Q n) s, lower (S.P.p * (Q n).vol - 3 * (ε / 8) * T) (Zfree S 0 (ext n) (Q n) (addPins (lam n) u f t)) := by
    intro t ht
    have hAe : CA / D ^ 2 = (1 + 24 * Ys (2 * 4 ^ e) e) / ((Q n).s / 2 ^ e) ^ 2 := by rw [hQn.1, hCA]; field_simp
    simp only [le_min_iff] at hAn
    have hcs : D ^ (-c.Csep) ≤ D ^ (-(1:ℝ)) := Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
    have hcap : 4 * (Q n).s ^ (-c.Csep) * (4 * (Q n).s ^ (2 + 3 * S.P.σ) + (e + 1) * (8 * ((S.P.B : ℝ) ^ 2 + 8) * (Q n).s ^ 2) + 1) ≤ Pal.len := by
      rw [hQn.1, hsame.σ, hsame.B]
      refine le_trans ?_ e7
      have z1 : D ^ (2 + 3 * P₀.σ) ≤ D ^ 3 := by rw [← Real.rpow_natCast D 3]; exact Real.rpow_le_rpow_of_exponent_le hD1 (by push_cast; linarith)
      have z2 : D ^ 2 ≤ D ^ 3 := pow_le_pow_right₀ hD1 (by norm_num)
      have z3 : (1:ℝ) ≤ D ^ 3 := one_le_pow₀ hD1
      have z4 : D ^ (-c.Csep) * D ^ 3 ≤ D ^ (-(1:ℝ)) := by
        rw [← Real.rpow_natCast D 3, ← Real.rpow_add hD0]; exact Real.rpow_le_rpow_of_exponent_le hD1 (by push_cast; linarith)
      have z5 : 0 ≤ D ^ (-c.Csep) := by positivity
      have z6 : 0 ≤ K1 := by positivity
      calc 4 * D ^ (-c.Csep) * (4 * D ^ (2 + 3 * P₀.σ) + (e + 1) * (K1 * D ^ 2) + 1) ≤ 4 * D ^ (-c.Csep) * (4 * D ^ 3 + (e + 1) * (K1 * D ^ 3) + D ^ 3) := by gcongr
        _ = 4 * (4 + (e + 1) * K1 + 1) * (D ^ (-c.Csep) * D ^ 3) := by ring
        _ ≤ _ := by gcongr
    have h := cell20 (Pal := Pal) (cH := cH) (C₁ := C₁) (Cρ := Cρ) (L₀ := L₀) (ext := ext n) ⟨hok, hOkM _ _ (hRO n)⟩ hok.supp (by rw [hsame.B]; exact hfit) (by rw [hsame.B]; exact hnum) hL hK' (hraw S L hL ⟨hok, hOkM _ _ (hRO n)⟩ hok.supp)
      (hPn t ht) (hO _ _ _ _ (caps_addPins u f t).symm rfl rfl (hOr n)) hQn.2.2 (fun Q' lam' v' J e' b1 b2 b3 b4 b5 b6 b7 => h14 S D hok (R.prior n) (hRO n) Q' lam' v' J e' b1 b2 (by rw [hQn.1] at b3; exact b3) b4 b5 b6 b7) he0 (by rw [hQn.1]; exact m4)
      (by rw [hQn.1]; exact w1) (by rw [hQn.1, hsame.ζ]; exact w3) (by rw [hQn.1, hsame.σ]; exact e5) hAe hAn.1 (le_min hAn.2.1.1 hAn.2.1.2) hAn.2.2 (by rw [hQn.1]; exact hcs.trans e6) hcap
    refine le_trans ?_ h
    rw [EReal.coe_le_coe_iff]
    have r := herr D T m1 hTσ
    rw [hQn.1, hsame.σ, hsame.ζ, hsame.B, hsame.τ]
    have r2 := mul_le_mul_of_nonneg_right he1 hT0.le
    have r3 : 0 ≤ ε * T := by positivity
    linarith
  have h6 := h18 S hok (hOkM _ _ (hRO n)) c.Csep (Hact n) (hHa n) (Q n) (lam n) (ext n) N u f s (by rw [(hQ n).1]; exact hD1)
    (fun b hb => ⟨((hadm n).2.1.1 b hb).1, ((hadm n).2.1.1 b hb).2.1, ((hadm n).2.1.1 b hb).2.2.1⟩) (hQ n).2.2 hsl _ hall
  refine le_trans ?_ h6
  rw [EReal.coe_le_coe_iff]
  have hlog : Real.log (Real.sqrt 2 * gOf (Hact n) * S.P.τ * (Q n).s ^ (-c.Csep)) = τ' - (Hact n).toReal - c.Csep * Real.log D := by
    have hg : gOf (Hact n) = Real.exp (-(Hact n).toReal) := by unfold gOf; rw [if_neg (hHa n)]
    have h2' : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hτ := P₀.hτ
    rw [hg, hsame.τ, (hQ n).1, show Real.sqrt 2 * Real.exp (-(Hact n).toReal) * P₀.τ * D ^ (-c.Csep) =
      (Real.sqrt 2 * P₀.τ) * Real.exp (-(Hact n).toReal) * D ^ (-c.Csep) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_rpow hD0]
    ring
  rw [hlog]
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hld : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hq : 2 * CM * (ε / (8 * (2 * CM + 1))) ≤ ε / 8 := by
    rw [show 2 * CM * (ε / (8 * (2 * CM + 1))) = ε / 8 * (2 * CM / (2 * CM + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  -- `N·H_act ≤ C λ_D T`
  have b1 : (N : ℝ) * (Hact n).toReal ≤ ε / 8 * T := by
    have hHe : (Hact n).toReal = (lamD S.P (H n) (Hact n) D).toReal * (a * D) := by
      unfold lamD
      rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity), div_mul_cancel₀ _ (by positivity)]
    have : (0 : ℝ) ≤ (lamD S.P (H n) (Hact n) D).toReal := ENNReal.toReal_nonneg
    calc _ ≤ 2 * CM * (a * D ^ 2) * (ε / (8 * (2 * CM + 1)) * (a * D)) := by rw [hHe]; gcongr
      _ = 2 * CM * (ε / (8 * (2 * CM + 1))) * T := by rw [hTe]; ring
      _ ≤ _ := by gcongr
  have b2 : (N : ℝ) * (|c.Csep| * Real.log D + (|τ'| + |C18|)) ≤ ε / 8 * T := by
    calc _ ≤ 2 * CM * (a * D ^ 2) * (ε / (8 * (2 * CM + 1)) * (a * D)) := by
          refine mul_le_mul hN2 (hlg.trans ?_) (by positivity) (by positivity)
          gcongr
      _ = 2 * CM * (ε / (8 * (2 * CM + 1))) * T := by rw [hTe]; ring
      _ ≤ _ := by gcongr
  have b3 : -((N : ℝ) * (|c.Csep| * Real.log D + (|τ'| + |C18|))) ≤ N * (τ' - c.Csep * Real.log D) - C18 * S.P.ε₀ * N := by
    have c1 : c.Csep * Real.log D ≤ |c.Csep| * Real.log D := by gcongr; exact le_abs_self _
    have c2 := neg_abs_le τ'
    have he0 := hok.eps
    have he1 := hok.pot.small
    have c3 : C18 * S.P.ε₀ ≤ |C18| := by
      calc C18 * S.P.ε₀ ≤ |C18| * S.P.ε₀ := by gcongr; exact le_abs_self _
        _ ≤ |C18| * 1 := by gcongr
        _ = _ := mul_one _
    nlinarith
  have b4 : 0 ≤ (Hact n).toReal * mAbs (Q n) (lam n) := mul_nonneg ENNReal.toReal_nonneg (by unfold mAbs; positivity)
  have b5 : 0 ≤ ε * T := by positivity
  linarith

set_option linter.unusedVariables false in
/-- Backward-compatible form using the raw decomposition hypothesis. -/
theorem D_20_S {O : Params → Box → Record → Prop} (hO : CapOnly O) {cH C₁ Cρ : ℝ} (hcH : 0 < cH) (hOkM : ∀ S D, Ok S D → DR.MeasOk S.Φ) (hOkE : ∀ S D, Ok S D → Supp S.Φ) (hfit : Pal.Fits P₀.B) (hnum : 2 * (P₀.B ^ 2 + 16) ≤ Pal.N)
    (h14 : DR.D_14g A P₀ c Pal Ok) (h8 : D8atO (fun S => Supp S.Φ) O P₀ c Pal cH C₁ Cρ) : D_20O O A P₀ c Ok :=
  D_20_raw hO hcH hOkM hfit hnum h14 (RawBound.of_D8atO hcH h8)

#print axioms D_20_raw
#print axioms D_20_S
end FH.QG.SH
