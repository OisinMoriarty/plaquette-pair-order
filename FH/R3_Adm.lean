/-
FH.R3_Adm: **an admitted record with actions** (B.D7, all seven tests), and an exterior history that fits it. The record `gw`: the word of `rec0` on both temporal faces, a half-action `c → e`
on the face `x₁ = 0` and a half-action `e → c` on `x₂ = 0`, at the site `(0,0)`. Price `∞`, so the net count must vanish; it does. No axioms, no `sorry`.
-/
import FH.X_Sat
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R3
open FH FH.DR FH.V Letter FH.Fin FH.X
/-- the box of side `8192·2ⁿ` -/
def bx (n : ℕ) : Box := exBox (2 ^ (13 + n)) (by positivity)
def pr1 : Params := exP 1 0 one_pos
def gw (n : ℕ) : Record := recB (wJ pal2 (show 0 < 2 ^ (13 + n) by positivity) pr1.B) false

theorem gaps_two {a b : ℝ} (h : a ≤ b) : gaps [a, b] = [b - a] := by
  unfold gaps
  rw [List.mergeSort_of_sorted (by simp [h])]
  simp

set_option maxHeartbeats 4000000 in
/-- **an admitted record with two half-actions**, for all large sides and every price -/
theorem gw_admitted : ∀ᶠ n in atTop, ∀ H : ℝ≥0∞, Admitted pr1 H (bx n) (gw n) := by
  have eB : pr1.B = 8192 := by norm_num [pr1, exP]
  have eσ : pr1.σ = 1 / 1000 := rfl
  have eh : pr1.h₀ = 1 / 400 := rfl
  have eC : pr1.C₀ = 1 := rfl
  have eν : pr1.ν = 1 := rfl
  have eγ : pr1.γ = 1 / 4 := rfl
  have eBr : (pr1.B : ℝ) = 8192 := by rw [eB]; norm_num
  have hlim : Tendsto (fun n : ℕ => (8192 : ℝ) * 2 ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop (by norm_num)
  have hq : Tendsto (fun x : ℝ => Real.exp (-(x ^ (4 * pr1.σ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_rpow_atTop (by rw [eσ]; norm_num))
  filter_upwards [hlim.eventually (hq.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 48 by norm_num)))] with n hn3 H
  set Q := bx n with hQ
  have h0 : 0 < 2 ^ (13 + n) := by positivity
  have hs : Q.s = 8192 * 2 ^ n := by show ((2 ^ (13 + n) : ℕ) : ℝ) = _; rw [pow_add]; push_cast; norm_num
  have p1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hs1 : 8192 ≤ Q.s := by rw [hs]; linarith
  have s0 : 0 < Q.s := by linarith
  have hB0 : 0 < pr1.B := by omega
  have hBs : (pr1.B : ℝ) ≤ Q.s := by rw [eBr]; exact hs1
  have t0 : Q.t0 = 1 / 2 := rfl
  have t1 : Q.t1 = 1 / 2 + Q.s := rfl
  have hlast : lastLevel pr1.B Q.s = n := by
    unfold lastLevel
    rw [hs, eBr, mul_div_assoc, mul_comm, div_mul_cancel₀ _ (by norm_num : (8192 : ℝ) ≠ 0)]
    rw [show ((2 : ℝ) ^ n) = ((2 ^ n : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast, Nat.log_pow (by norm_num)]
  have hdiv : Q.len / 2 ^ lastLevel pr1.B Q.s = 8192 := by rw [hlast, show Q.len = Q.s from rfl, hs]; field_simp
  have h256 : 256 ∣ 2 ^ (13 + n) := by rw [show 256 = 2 ^ 8 by norm_num]; exact pow_dvd_pow 2 (by omega)
  have h512 : 512 ≤ pr1.B := by omega
  have hBL : pr1.B ≤ 2 ^ (13 + n) := by rw [eB, pow_add]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have h00 : ((0, 0) : Site) ∈ Q.sites := by
    simp only [Box.sites, hQ, bx, exBox, Finset.mem_product, Finset.mem_Ico]; refine ⟨⟨le_rfl, ?_⟩, le_rfl, ?_⟩ <;> · rw [zero_add]; exact_mod_cast h0
  have hw : ∀ T ∈ allTiles pr1.B Q, (8192 : ℝ) ≤ T.width Q := fun T hT => by have := width_ge hB0 hBs hT; rwa [eBr] at this
  have htm : ∀ x ∈ (gw n).acts, 1 / 2 + 1 / 48 ≤ x.t ∧ x.t ≤ 1 / 2 + 1 / 4 := fun x hx => by
    rcases mem_recB hx with rfl | rfl | ⟨h', -⟩ <;> first | exact absurd h' (by simp) | norm_num [ha0, ha1]
  have hsub : ∀ T, (onTile Q (gw n) T).Sublist (gw n).acts := fun T => by unfold onTile; exact List.filter_sublist
  have hKP : ∀ T, (KP Q (gw n) T : ℝ) ≤ 2 := fun T => by
    have := (hsub T).length_le
    unfold KP; exact_mod_cast this.trans (by simp [gw, recB, pins])
  have hclock : (gw n).clock = [1 / 2 + 1 / 12, 1 / 2 + 1 / 4] := by simp [Record.clock, gw, recB, pins, ha0, ha1]
  have good0 : ∀ T ∈ allTiles pr1.B Q, ¬ Bad pr1 0 Q (rec0 pal2 h0 pr1.B) T := fun T hT => rec0_good pal2 h0 h256 h512 hBL rfl (tile_ok h0 hT) le_rfl
  have hsd : ∀ T, |(sumDn (onTile Q (gw n) T) : ℝ)| ≤ 4 := fun T => dn_le (hsub T)
  -- the words on the temporal faces
  have hnp : ∀ T ∈ allTiles pr1.B Q, T.f.temporal = true → (NP Q (gw n).whi T : ℝ) - pr1.ν * (T.sites Q).card = 0 ∧ Mobile (T.sites Q) (gw n).whi := by
    intro T hT hf
    have h := good0 T hT
    unfold Bad at h
    rw [if_pos hf] at h
    have hword : (if T.f = .tlo then (rec0 pal2 h0 pr1.B).wlo else (rec0 pal2 h0 pr1.B).whi) = (gw n).whi := by split <;> rfl
    simp only [hword, zero_mul, not_or, not_lt, not_not] at h
    exact ⟨abs_eq_zero.1 (le_antisymm h.1 (abs_nonneg _)), h.2.2⟩
  have hlo : (gw n).wlo = (gw n).whi := rfl
  have hfl : ∀ T ∈ allTiles pr1.B Q, |flux pr1 Q (gw n) T| ≤ 4 := by
    intro T hT
    have h3 := hsd T
    unfold flux
    by_cases hf : T.f.temporal = true
    · have h1 := (hnp T hT hf).1
      rw [hlo, h1]
      cases hh : T.f <;> rw [hh] at hf <;> simp only [Face.temporal, Bool.false_eq_true] at hf <;> simp only [neg_zero, zero_sub, abs_neg] <;> exact h3
    · cases hh : T.f <;> rw [hh] at hf <;> simp only [Face.temporal, not_true_eq_false, not_false_eq_true, Bool.false_eq_true] at hf <;> simp only [abs_neg] <;> exact h3
  have hgood : ∀ T ∈ allTiles pr1.B Q, ¬ Bad pr1 pr1.h₀ Q (gw n) T := by
    intro T hT
    have h1 : 4 ≤ pr1.h₀ * T.width Q ^ 2 := by rw [eh]; have := hw T hT; nlinarith
    unfold Bad
    split
    · next hf =>
      have hword : (if T.f = .tlo then (gw n).wlo else (gw n).whi) = (gw n).whi := by split <;> rfl
      simp only [hword]
      rintro (h | h | h)
      · rw [(hnp T hT hf).1, abs_zero] at h; linarith
      · linarith [hfl T hT]
      · exact h (hnp T hT hf).2
    · rintro ⟨θ, h | h⟩ <;> exact absurd (h.trans_le (dn_le (List.filter_sublist.trans (hsub T)))) (not_lt.2 h1)
  have hTT : Q.s ^ (5 / 2 : ℝ) ≤ TT pr1 H Q.s := by
    unfold TT amp
    have h1 : Q.s ^ (-pr1.γ) ≤ max (Q.s ^ (-pr1.γ)) (min (Q.s ^ (-pr1.θ₁)) (H ^ (-pr1.p₁)).toReal) := le_max_left _ _
    calc Q.s ^ (5 / 2 : ℝ) = (Q.s ^ (-pr1.γ)) ^ 2 * Q.s ^ 3 := by
          rw [← Real.rpow_natCast (Q.s ^ (-pr1.γ)), ← Real.rpow_mul s0.le, ← Real.rpow_natCast Q.s 3, ← Real.rpow_add s0, eγ]; norm_num
      _ ≤ _ := by gcongr
  have hTT0 : 0 < TT pr1 H Q.s := (Real.rpow_pos_of_pos s0 _).trans_le hTT
  have h4n : (8192 : ℝ) ^ 2 * 4 ^ n = Q.s ^ 2 := by rw [hs, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
  refine ⟨?_, by simp [Record.added, gw, recB, pins, ha0, ha1], ⟨⟨?_, fun x hx => ?_⟩, ?_, ?_, fun _ => ?_⟩, ?_, ?_, ?_, fun _ => ⟨?_, ⟨fun T hT hb => absurd hb (hgood T hT), ?_⟩, ?_⟩⟩
  · intro x hx
    have ht := htm x hx
    rcases mem_recB hx with rfl | rfl | ⟨h, -⟩
    · exact ⟨h00, by rw [t0]; linarith, by rw [t1]; linarith, fun _ => ⟨rfl, by simp [ha0, Unit1.dn, Letter.n]⟩, fun _ => ⟨rfl, fun _ => rfl⟩⟩
    · exact ⟨h00, by rw [t0]; linarith, by rw [t1]; linarith, fun _ => ⟨rfl, by simp [ha1, Unit1.dn, Letter.n]⟩, fun _ => ⟨rfl, fun _ => rfl⟩⟩
    · exact absurd h (by simp)
  · exact (rec0_admitted pal2 h0 h256 h512 hBL rfl (by rw [eh]; norm_num) (by rw [eC]; norm_num) H).2.2.1.1.1
  · have := htm x hx; rw [t0, t1]; constructor <;> intro h <;> linarith
  · simp [Record.caps, gw, recB, pins, ha0, ha1]
  · simp [netParity, gw, recB, pins, ha0, ha1, Unit1.dpar, Letter.par]
  · simp [netCount, gw, recB, pins, sumDn, ha0, ha1, Unit1.dn, Letter.n]
  · unfold test2
    push_cast
    calc ∑ T ∈ tilesAt (lastLevel pr1.B Q.s), (KP Q (gw n) T : ℝ) ≤ ∑ T ∈ tilesAt (lastLevel pr1.B Q.s), 2 := Finset.sum_le_sum fun T _ => hKP T
      _ ≤ 6 * 4 ^ n * 2 := by rw [Finset.sum_const, nsmul_eq_mul, hlast]; gcongr; exact card_tilesAt n
      _ ≤ Q.s ^ 2 := by rw [← h4n]; have : (0 : ℝ) < 4 ^ n := by positivity
                        nlinarith
      _ = Q.s ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ Q.s ^ (2 + 3 * pr1.σ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [eσ]; norm_num)
      _ = (tol₀ pr1).mult * Q.s ^ (2 + 3 * pr1.σ) := by simp [tol₀]
  · refine ⟨⟨by rw [hclock]; simp, capOrd_of_nocap (by simp [gw, recB, pins, ha0, ha1])⟩, fun t ht k _ => ?_⟩
    have hq' : qAp pr1 Q.s ≤ 1 / 48 := by unfold qAp; rw [hs]; exact hn3
    rw [hclock] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact hq'.trans (dist_pl t0 hdiv (by norm_num) (by norm_num) k)
  · have hq' : qAp pr1 Q.s ≤ 1 / 48 := by unfold qAp; rw [hs]; exact hn3
    have hq0 : 0 < qAp pr1 Q.s := Real.exp_pos _
    unfold test4
    rw [hclock, gaps_two (by norm_num)]
    have : logp (qAp pr1 Q.s / (1 / 2 + 1 / 4 - (1 / 2 + 1 / 12))) = 0 :=
      max_eq_left (Real.log_nonpos (by positivity) (by rw [div_le_one (by norm_num)]; linarith))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, this, add_zero]
    have : (0 : ℝ) ≤ (tol₀ pr1).mult := zero_le_one
    split <;> positivity
  · unfold test5
    show _ / _ ≤ (1 : ℝ)
    rw [div_le_one hTT0]
    refine le_trans ?_ hTT
    have key : ∀ T ∈ allTiles pr1.B Q, (Q.s / T.width Q) ^ pr1.σ * T.width Q ^ 3 * hfun (flux pr1 Q (gw n) T / T.width Q ^ 2) ≤ Q.s ^ pr1.σ := by
      intro T hT
      have w1 := hw T hT
      have w0 : 0 < T.width Q := by linarith
      have b1 : hfun (flux pr1 Q (gw n) T / T.width Q ^ 2) ≤ 16 / T.width Q ^ 4 := by
        refine (min_le_left _ _).trans ?_
        rw [div_pow, ← pow_mul]
        gcongr
        have := hfl T hT; rw [← sq_abs]; nlinarith [abs_nonneg (flux pr1 Q (gw n) T)]
      have b2 : (Q.s / T.width Q) ^ pr1.σ ≤ Q.s ^ pr1.σ := by
        refine Real.rpow_le_rpow (by positivity) (div_le_self s0.le (by linarith)) (by rw [eσ]; norm_num)
      have b0 : 0 ≤ hfun (flux pr1 Q (gw n) T / T.width Q ^ 2) := le_min (sq_nonneg _) (abs_nonneg _)
      calc _ ≤ Q.s ^ pr1.σ * T.width Q ^ 3 * (16 / T.width Q ^ 4) := by gcongr
        _ = Q.s ^ pr1.σ * (16 / T.width Q) := by field_simp
        _ ≤ Q.s ^ pr1.σ * 1 := by gcongr; rw [div_le_one w0]; linarith
        _ = _ := mul_one _
    calc _ ≤ ∑ T ∈ allTiles pr1.B Q, (fun _ : ℕ => Q.s ^ pr1.σ) T.j := Finset.sum_le_sum key
      _ ≤ ∑ j ∈ Finset.range (n + 1), 6 * 4 ^ j * Q.s ^ pr1.σ := by have := sum_allTiles_le (B := pr1.B) (Q := Q) (fun _ => Q.s ^ pr1.σ) fun _ => by positivity
                                                                    rwa [hlast] at this
      _ = 6 * (∑ j ∈ Finset.range (n + 1), (4 : ℝ) ^ j) * Q.s ^ pr1.σ := by rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ Q.s ^ 2 * Q.s ^ pr1.σ := by
          gcongr
          rw [geom_sum_eq (by norm_num), ← h4n, pow_succ]
          have : (0 : ℝ) < 4 ^ n := by positivity
          rw [show (4 : ℝ) - 1 = 3 by norm_num]; linarith
      _ = Q.s ^ (2 + pr1.σ) := by rw [Real.rpow_add s0]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [eσ]; norm_num)
  · classical
    refine le_trans (le_of_eq (Finset.sum_eq_zero fun T hT => ?_)) (mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg s0.le _)) hTT0.le)
    exact absurd (Finset.mem_filter.1 hT).2 (hgood T (Finset.mem_filter.1 hT).1)
  · unfold test7
    refine le_trans (le_of_eq (Finset.sum_eq_zero fun T hT => ?_)) (mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg s0.le _)) hTT0.le)
    have w1 := hw T (Finset.mem_filter.1 hT).1
    have k := hKP T
    have a1 : 1 ≤ Q.s ^ (2 * pr1.σ) := Real.one_le_rpow (by linarith) (by rw [eσ]; norm_num)
    have a2 : 2 ≤ T.width Q ^ 2 := by nlinarith
    have a3 : (tol₀ pr1).C = 1 := rfl
    rw [max_eq_left, mul_zero]
    rw [a3, one_mul]; nlinarith
/-- in the form used by Part F: `Adm`, and the record is not empty -/
theorem gw_adm : ∃ (Q : Box) (lam : Record), (∀ H : ℝ≥0∞, Adm pr1 H Q lam) ∧ lam.acts.length = 2 := by
  obtain ⟨n, h⟩ := gw_admitted.exists
  refine ⟨bx n, gw n, fun H => ⟨h H, fun a ha hk => ?_⟩, by simp [gw, recB, pins]⟩
  rcases mem_recB ha with rfl | rfl | ⟨h', -⟩ <;> first | exact absurd h' (by simp) | simp [ha0, ha1] at hk
#print axioms gw_admitted
#print axioms gw_adm
end FH.R3
