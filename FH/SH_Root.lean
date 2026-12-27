/-
FH.SH_Root: the adjusted record of Lemma D.20 (l. 3509 of v27), for one admitted record and fixed times of the pins: tests, (Q), added actions, bad tiles, visited sum (test 5 and the added trace cost), coarse fluxes. No axioms, no `sorry`.
-/
import FH.SH_Sum
import FH.X_D8
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH
open FH
/-- the data: integers `k` on the tiles of level `e`, the pins, their times -/
structure Pn (P : Params) (c : DConst) (H : ℝ≥0∞) (Q : Box) (lam : Record) (e : ℕ) (k : Tile → ℤ) (Csep : ℝ) {N : ℕ} (u : Fin N → Unit1) (f : Fin N → Face) (s t : Fin N → ℝ) : Prop where
  exp : ExpOk P
  d1 : D1 P c
  cube : Q.IsCube
  unscr : ¬ Screened P H Q.s
  adm : Adm P H Q lam
  sl : PinSlots P Csep Q lam u f s
  ht : t ∈ slotSet Csep Q s
  kF : ∀ A ∈ tilesAt e, |flux P Q lam A - k A| ≤ 1
  knet : ∑ i, (u i).dn = netCount Q lam
  sgn : ∀ T ∈ allTiles P.B Q, |(sumDn (pinsOn u f t Q T) : ℝ) - dyad e (fun A => (k A : ℝ)) T| ≤ 1
  num : ∀ T ∈ allTiles P.B Q, ((pinsOn u f t Q T).length : ℝ) ≤ P.h₀ / 4 * T.width Q ^ 2 + 1
  big : 2 * (P.B : ℝ) ≤ Q.s / 2 ^ e
  bigζ : Q.s ^ P.ζ ≤ Q.s / 2 ^ e
  t2 : 6 * (P.h₀ / 4 * (2 * P.B) ^ 2 + 1) * Q.s ^ 2 ≤ Q.s ^ (2 + 3 * P.σ)
  t7 : P.h₀ ≤ P.C₀ * Q.s ^ (2 * P.σ)
variable {P : Params} {c : DConst} {H : ℝ≥0∞} {Q : Box} {lam : Record} {e : ℕ} {k : Tile → ℤ} {Csep : ℝ} {N : ℕ} {u : Fin N → Unit1} {f : Fin N → Face} {s t : Fin N → ℝ}
namespace Pn
variable (h : Pn P c H Q lam e k Csep u f s t)
include h
theorem b8 : (8192 : ℝ) ≤ P.B := B8 h.d1
theorem Dpos : 0 < Q.s := by
  by_contra hc; push_neg at hc
  have := h.big; have := h.b8
  have : Q.s / 2 ^ e ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc (by positivity)
  linarith
theorem Bs : 2 * (P.B : ℝ) ≤ Q.s := h.big.trans (div_le_self h.Dpos.le (one_le_pow₀ (by norm_num)))
theorem Bp : 0 < P.B := by have := h.b8; have : (0:ℝ) < P.B := by linarith
                           exact_mod_cast this
theorem D1' : 1 ≤ Q.s := by have := h.b8; have := h.Bs; linarith
theorem le_last : e ≤ lastLevel P.B Q.s := by
  have h1 := lt_two_pow_lastLevel (B := P.B) (Q := Q)
  have h2 := h.big; have hb : (0:ℝ) < P.B := by have := h.b8; linarith
  rw [le_div_iff₀ (by positivity)] at h2
  rw [div_lt_iff₀ hb] at h1
  have : (2 : ℝ) ^ e < 2 ^ lastLevel P.B Q.s := by
    by_contra hc; push_neg at hc
    have : 2 * (P.B : ℝ) * 2 ^ lastLevel P.B Q.s ≤ 2 * P.B * 2 ^ e := by gcongr
    linarith
  exact ((pow_lt_pow_iff_right₀ (by norm_num)).1 this).le
theorem memA {A : Tile} (hA : A ∈ tilesAt e) : A ∈ allTiles P.B Q := Finset.mem_biUnion.2 ⟨e, Finset.mem_range.2 (by have := h.le_last; omega), hA⟩
theorem w0 {T : Tile} (hT : T ∈ allTiles P.B Q) : (P.B : ℝ) ≤ T.width Q := width_ge h.Bp (by have := h.Bs; have := h.b8; linarith) hT
theorem num' {T : Tile} (hT : T ∈ allTiles P.B Q) : ((pinsOn u f t Q T).length : ℝ) ≤ P.h₀ * T.width Q ^ 2 := by
  have h1 := h.num T hT; have h2 := h.w0 hT; have h3 := h.b8
  have h4 := h.d1.cB; have h5 := h.d1.Cgen6
  have hp : (0 : ℝ) < (P.B : ℝ) ^ 2 := by positivity
  have : c.Cgen ≤ P.h₀ / 4 * (P.B : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h4 hp.le
    rwa [mul_assoc, inv_mul_cancel₀ hp.ne', mul_one] at this
  have hh := h.d1.h0pos
  have : P.h₀ / 4 * (P.B : ℝ) ^ 2 ≤ P.h₀ / 4 * T.width Q ^ 2 := by gcongr
  have : 0 ≤ P.h₀ / 4 * T.width Q ^ 2 := by positivity
  linarith
theorem bad {T : Tile} (hT : T ∈ allTiles P.B Q) (hb : Bad P (2 * P.h₀) Q (addPins lam u f t) T) : Bad P P.h₀ Q lam T := bad_addPins u f t h.sl.pin h.d1.h0pos.le T (h.num' hT) hb
theorem T0 : 0 < TT P H Q.s := by
  have := h.Dpos
  have : 0 < amp P H Q.s := lt_of_lt_of_le (by positivity) (FH.amp_ge H Q.s)
  unfold TT; positivity
theorem tests : test5 P (tol₀ P) H Q lam ∧ test6 P (tol₀ P) H Q lam ∧ test7 P (tol₀ P) H Q lam := h.adm.1.2.2.2.2.2.2 h.unscr
theorem badw {T : Tile} (hT : T ∈ allTiles P.B Q) (hb : Bad P (2 * P.h₀) Q (addPins lam u f t) T) : T.width Q < Q.s ^ P.ζ := h.tests.2.1.1 T hT (h.bad hT hb)
theorem pow9 (h9 : 2 ≤ Q.s ^ P.σ) : 2 * (Q.s ^ (-10 * P.σ) * TT P H Q.s) ≤ Q.s ^ (-(9 * P.σ)) * TT P H Q.s := by
  have := h.T0; have := h.Dpos
  have e1 : Q.s ^ (-(9 * P.σ)) = Q.s ^ P.σ * Q.s ^ (-10 * P.σ) := by rw [← Real.rpow_add h.Dpos]; congr 1; ring
  rw [e1, ← mul_assoc]; gcongr
open Classical in
theorem badv (h9 : 2 ≤ Q.s ^ P.σ) : ∑ T ∈ (allTiles P.B Q).filter (Bad P (2 * P.h₀) Q (addPins lam u f t)), T.width Q ^ 3 ≤ Q.s ^ (-(9 * P.σ)) * TT P H Q.s := by
  have h6 := h.tests.2.1.2
  rw [show (tol₀ P).h = P.h₀ from rfl, show (tol₀ P).mult = 1 from rfl, one_mul] at h6
  have hp := h.pow9 h9
  have : 0 ≤ Q.s ^ (-10 * P.σ) * TT P H Q.s := by have := h.T0; have := h.Dpos; positivity
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T hT _ => ?_).trans (h6.trans (by linarith))
  · rw [Finset.mem_filter] at hT ⊢; exact ⟨hT.1, h.bad hT.1 hT.2⟩
  · have := h.w0 (Finset.mem_filter.1 hT).1; have := h.b8
    have : 0 ≤ T.width Q := by linarith
    positivity
theorem wf : WellFormed Q (addPins lam u f t) := by
  intro a ha
  rw [addPins_acts, List.mem_append] at ha
  rcases ha with ha | ha
  · exact h.adm.1.1 a ha
  · obtain ⟨i, rfl⟩ := mem_pinList u f t ha
    have h1 := h.sl.inside i; have h2 := h.ht i
    exact ⟨h.sl.site i, by linarith [h2.1], by linarith [h2.2], fun h => by simp at h, fun h => absurd rfl h⟩
theorem net : netCount Q (addPins lam u f t) = 0 := by rw [netCount_addPins, h.knet, sub_self]
theorem par : netParity Q (addPins lam u f t) = 0 := by rw [netParity_addPins u f t h.sl.pin]; exact h.adm.1.2.2.1.2.2.1
theorem test2' : test2 P ⟨2, 0, 0, 0⟩ Q (addPins lam u f t) := by
  have ht2 := h.adm.1.2.2.2.1
  have hD0 := h.Dpos; have hBs := h.Bs; have hb8 := h.b8; have hBp := h.Bp; have hh := h.d1.h0pos
  unfold test2 at ht2 ⊢
  rw [show (tol₀ P).mult = 1 from rfl, one_mul] at ht2
  have hsum : ((∑ T ∈ tilesAt (lastLevel P.B Q.s), KP Q (addPins lam u f t) T : ℕ) : ℝ) = ((∑ T ∈ tilesAt (lastLevel P.B Q.s), KP Q lam T : ℕ) : ℝ) + ∑ T ∈ tilesAt (lastLevel P.B Q.s), ((pinsOn u f t Q T).length : ℝ) := by
    push_cast [KP_addPins]; rw [Finset.sum_add_distrib]
  have hp : ∑ T ∈ tilesAt (lastLevel P.B Q.s), ((pinsOn u f t Q T).length : ℝ) ≤ 6 * 4 ^ lastLevel P.B Q.s * (P.h₀ / 4 * (2 * P.B) ^ 2 + 1) := by
    refine (Finset.sum_le_card_nsmul _ _ (P.h₀ / 4 * (2 * P.B) ^ 2 + 1) fun T hT => ?_).trans ?_
    · have hmem : T ∈ allTiles P.B Q := by unfold allTiles; exact Finset.mem_biUnion.2 ⟨_, Finset.mem_range.2 (Nat.lt_succ_self _), hT⟩
      refine (h.num T hmem).trans ?_
      have hu : T.width Q ≤ 2 * P.B := by
        unfold Tile.width
        rw [(mem_tilesAt_D.1 hT).1, div_le_iff₀ (by positivity)]
        have := lt_two_pow_lastLevel (B := P.B) (Q := Q)
        rw [div_lt_iff₀ (by linarith)] at this
        linarith
      have hl : 0 ≤ T.width Q := by linarith [h.w0 hmem]
      gcongr
    · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (card_tilesAt _) (by positivity)
  have h4 : (4 : ℝ) ^ lastLevel P.B Q.s ≤ Q.s ^ 2 := by
    have := (two_pow_lastLevel_le (Q := Q) hBp (by linarith)).trans (div_le_self hD0.le (by linarith))
    calc (4 : ℝ) ^ lastLevel P.B Q.s = (2 ^ lastLevel P.B Q.s) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ _ := by gcongr
  have h5 : 6 * 4 ^ lastLevel P.B Q.s * (P.h₀ / 4 * (2 * P.B) ^ 2 + 1) ≤ Q.s ^ (2 + 3 * P.σ) := by
    refine le_trans ?_ h.t2
    have : 0 ≤ P.h₀ / 4 * (2 * P.B) ^ 2 + 1 := by positivity
    nlinarith
  rw [hsum]; simp only; linarith
theorem lenA : ((addPins lam u f t).acts.length : ℝ) ≤ 2 * Q.s ^ (2 + 3 * P.σ) := by
  have h1 := h.test2'; unfold test2 at h1
  refine le_trans (le_of_eq ?_) h1
  have hA := added_addPins u f t h.adm.1.2.1
  have hf := FH.Fin.feetOn_of_wf (addPins lam u f t) h.wf fun a ha => by rw [hA] at ha; obtain ⟨i, rfl⟩ := mem_pinList u f t ha; rfl
  have h2 := FH.Fin.onSum_level h.cube.1 (addPins lam u f t) hf (fun _ => (1 : ℕ)) (lastLevel P.B Q.s)
  have h3 : ∑ T ∈ tilesAt (lastLevel P.B Q.s), KP Q (addPins lam u f t) T = (addPins lam u f t).acts.length := by
    rw [Finset.sum_congr rfl fun T _ => FH.Fin.KP_eq Q (addPins lam u f t) T, h2]; simp
  exact_mod_cast h3.symm
theorem root : RootTests P 2 (2 * P.C₀) P.ζ (Q.s ^ (-(9 * P.σ)) * TT P H Q.s) (TT P H Q.s) Q (addPins lam u f t) := by
  have hD0 := h.Dpos; have hT0 := h.T0
  obtain ⟨hwf, hadd, ht1, ht2, ht3, ht4, -⟩ := h.adm.1
  have ht7 := h.tests.2.2
  refine ⟨h.test2', by unfold test3; rw [clock_addPins]; exact ⟨⟨ht3.1.1, capOrd_caps (caps_addPins u f t) ht3.1.2⟩, ht3.2⟩, ?_, ?_⟩
  · unfold test4 at ht4
    rw [if_neg h.unscr, show (tol₀ P).mult = 1 from rfl, one_mul] at ht4
    rw [clock_addPins]
    have : 0 ≤ Q.s ^ P.σ * TT P H Q.s / Q.s := by positivity
    rw [mul_assoc, mul_div_assoc]
    refine ht4.trans ?_; linarith
  · unfold test7 at ht7
    rw [show (tol₀ P).C = P.C₀ from rfl, show (tol₀ P).mult = 1 from rfl, one_mul] at ht7
    refine (Finset.sum_le_sum fun T hT => ?_).trans (ht7.trans ?_)
    · have hT' := (Finset.mem_filter.1 hT).1
      have hr : 0 ≤ T.width Q := by linarith [h.w0 hT', h.b8]
      refine mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) hr
      rw [KP_addPins]; push_cast
      have h1 := h.num' hT'
      have h2 : P.h₀ * T.width Q ^ 2 ≤ P.C₀ * Q.s ^ (2 * P.σ) * T.width Q ^ 2 := by have := h.t7; gcongr
      linarith
    · have : Q.s ^ (-10 * P.σ) ≤ Q.s ^ (-(9 * P.σ)) := Real.rpow_le_rpow_of_exponent_le h.D1' (by linarith [h.exp.σpos])
      gcongr
theorem added : AddedOk P Csep Q (addPins lam u f t) := by
  have hA := added_addPins u f t h.adm.1.2.1
  have hsl := h.sl; have ht := h.ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha; rw [hA] at ha; obtain ⟨i, rfl⟩ := mem_pinList u f t ha; exact hsl.pin i
  · intro a ha; rw [hA] at ha; obtain ⟨i, rfl⟩ := mem_pinList u f t ha; exact hsl.near i _ (ht i)
  · intro a ha; rw [hA] at ha; obtain ⟨i, rfl⟩ := mem_pinList u f t ha; rfl
  · rw [hA]; unfold pinList; rw [List.pairwise_ofFn]
    intro i j hij
    have h1 := hsl.self i j hij.ne
    have h4 := (ht i).1; have h5 := (ht i).2; have h6 := (ht j).1; have h7 := (ht j).2
    show Q.s ^ (-Csep) ≤ |t i - t j|
    rcases le_total 0 (s i - s j) with h | h
    · rw [abs_of_nonneg h] at h1; exact le_trans (by linarith) (le_abs_self _)
    · rw [abs_of_nonpos h] at h1; exact le_trans (by linarith) (neg_le_abs _)
  · intro a ha r hr; rw [hA] at ha; rw [clock_addPins] at hr
    obtain ⟨i, rfl⟩ := mem_pinList u f t ha; exact hsl.clock i _ (ht i) r hr
  · intro a ha k hk; rw [hA] at ha
    obtain ⟨i, rfl⟩ := mem_pinList u f t ha; exact hsl.plane i _ (ht i) k hk
  · intro T hT; rw [nAdded_addPins u f t h.adm.1.2.1]; exact h.num T hT
/-- fluxes of the tiles of level at most `e` -/
theorem coarse : ∀ i j, i + j = e → ∀ T ∈ tilesAt j, |flux P Q (addPins lam u f t) T| ≤ 2 * 4 ^ i := by
  intro i
  induction i with
  | zero =>
    intro j hj T hT; obtain rfl : j = e := by omega
    have h1 := h.kF T hT; have h2 := h.sgn T (h.memA hT)
    have hj := (mem_tilesAt_D.1 hT).1
    have : dyad j (fun A => (k A : ℝ)) T = k T := by
      unfold dyad; rw [if_pos hj.ge, hj]; obtain ⟨f, j', a, b⟩ := T; simp only at hj; subst hj; simp
    rw [this] at h2; rw [flux_addPins, pow_zero, mul_one]
    have := abs_sub_le (flux P Q lam T) (k T) (sumDn (pinsOn u f t Q T)); rw [abs_sub_comm (k T : ℝ)] at this; linarith
  | succ i ih =>
    intro j hj T hT
    obtain ⟨h0, h1, h2⟩ := mem_tilesAt_D.1 hT
    obtain ⟨g, j', a, b⟩ := T; simp only at h0 h1 h2; subst h0
    rw [FH.Fin.flux_kids h.cube.1 P (addPins lam u f t) g j' (a, b)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 * 4 ^ i : ℝ) fun c _ => ih (j' + 1) (by omega) _ (mem_tilesAt_D.2 ⟨rfl, ?_, ?_⟩)).trans (le_of_eq ?_)
    · have := c.2; simp only [FH.Fin.kid, pow_succ]; omega
    · have := c.2; simp only [FH.Fin.kid, pow_succ]; omega
    · simp; ring
theorem rp {T : Tile} (hj : e ≤ T.j) : ((2 : ℝ) ^ P.σ) ^ e ≤ (Q.s / T.width Q) ^ P.σ := by
  have := h.Dpos
  have e1 : Q.s / T.width Q = 2 ^ T.j := by unfold Tile.width; field_simp
  rw [e1, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) hj) h.exp.σpos.le
/-- the visited sum of the old record below level `e` (test 5) -/
theorem vis0 (S : Finset Tile) (hS : ∀ T ∈ S, T ∈ allTiles P.B Q ∧ e ≤ T.j ∧ |flux P Q lam T| ≤ T.width Q ^ 2) : ∑ T ∈ S, flux P Q lam T ^ 2 / T.width Q ≤ ((2 : ℝ) ^ (-P.σ)) ^ e * TT P H Q.s := by
  have h5 := h.tests.1
  unfold test5 at h5
  rw [show (tol₀ P).A5 = 1 from rfl, div_le_one h.T0] at h5
  have hD := h.Dpos
  have nn : ∀ T ∈ allTiles P.B Q, 0 ≤ (Q.s / T.width Q) ^ P.σ * T.width Q ^ 3 * hfun (flux P Q lam T / T.width Q ^ 2) := fun T hT => by
    have := h.w0 hT; have := h.b8; have : 0 < T.width Q := by linarith
    have := hfun_nonneg (flux P Q lam T / T.width Q ^ 2); positivity
  have h6 := (Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => (hS T hT).1) fun T hT _ => nn T hT).trans h5
  have e1 : ((2 : ℝ) ^ (-P.σ)) ^ e = (((2 : ℝ) ^ P.σ) ^ e)⁻¹ := by rw [Real.rpow_neg (by norm_num), inv_pow]
  rw [e1, inv_mul_eq_div, le_div_iff₀ (by positivity), Finset.sum_mul]
  refine (Finset.sum_le_sum fun T hT => ?_).trans h6
  obtain ⟨a1, a2, a3⟩ := hS T hT
  have := h.w0 a1; have := h.b8; have hw : 0 < T.width Q := by linarith
  rw [hfun_small (by rw [abs_div, abs_of_pos (by positivity : 0 < T.width Q ^ 2), div_le_one (by positivity)]; exact a3)]
  have := h.rp (T := T) a2
  calc _ ≤ flux P Q lam T ^ 2 / T.width Q * (Q.s / T.width Q) ^ P.σ := by gcongr
    _ = _ := by field_simp
open Classical in
/-- **the visited sum of the adjusted record**: test 5 and the added squared trace cost -/
theorem visited : ∑ T ∈ (allTiles P.B Q).filter (fun T => e ≤ T.j ∧ ¬ Bad P (2 * P.h₀) Q (addPins lam u f t) T), flux P Q (addPins lam u f t) T ^ 2 / T.width Q ≤ 10 * ((2 : ℝ) ^ (-P.σ)) ^ e * TT P H Q.s + 192 * Q.s ^ 2 := by
  have hD := h.Dpos; have hb8 := h.b8; have hh := h.d1.h0pos; have hh1 := h.d1.h0le
  set S := (allTiles P.B Q).filter (fun T => e ≤ T.j ∧ ¬ Bad P (2 * P.h₀) Q (addPins lam u f t) T) with hS
  have mS : ∀ T ∈ S, T ∈ allTiles P.B Q ∧ e ≤ T.j ∧ |flux P Q lam T| ≤ T.width Q ^ 2 := fun T hT => by
    obtain ⟨a1, a2, a3⟩ := Finset.mem_filter.1 hT
    refine ⟨a1, a2, ?_⟩
    have b1 := flux_le_of_good a3
    rw [flux_addPins] at b1
    have b2 := (pinsOn_dn (Q := Q) u f t h.sl.pin T).trans (h.num' a1)
    have b3 := abs_sub_abs_le_abs_sub (flux P Q lam T) (sumDn (pinsOn u f t Q T) : ℝ)
    have b4 : P.h₀ * T.width Q ^ 2 ≤ 1 / 400 * T.width Q ^ 2 := by gcongr
    nlinarith [sq_nonneg (T.width Q)]
  have mA : ∀ A ∈ tilesAt e, A ∈ allTiles P.B Q ∧ e ≤ A.j ∧ |flux P Q lam A| ≤ A.width Q ^ 2 := fun A hA => by
    have hj := (mem_tilesAt_D.1 hA).1
    refine ⟨h.memA hA, hj.ge, ?_⟩
    have g : ¬ Bad P P.h₀ Q lam A := fun hb => by
      have := h.tests.2.1.1 A (h.memA hA) hb
      unfold Tile.width at this; rw [hj] at this
      linarith [h.bigζ]
    refine (flux_le_of_good g).trans ?_
    have : P.h₀ * A.width Q ^ 2 ≤ 1 * A.width Q ^ 2 := by gcongr; linarith
    linarith
  have v1 := h.vis0 S mS
  have v2 := h.vis0 (tilesAt e) mA
  have v3 := split_cost (B := P.B) (Q := Q) (e := e) (F := fun A => flux P Q lam A) hD
  have v4 := unit_cost (Q := Q) h.Bp (by linarith [h.Bs])
  have term : ∀ T ∈ S, flux P Q (addPins lam u f t) T ^ 2 / T.width Q ≤ 2 * (flux P Q lam T ^ 2 / T.width Q) + 4 * (flux P Q lam (anc e T) ^ 2 / 16 ^ (T.j - e) / T.width Q) + 16 * (1 / T.width Q) := fun T hT => by
    obtain ⟨a1, a2, -⟩ := mS T hT
    have hw : 0 < T.width Q := by linarith [h.w0 a1]
    have b1 := h.sgn T a1
    have hA : anc e T ∈ tilesAt e := anc_mem (tileIdx_of_mem a1) a2
    have b2 := h.kF _ hA
    have hd : dyad e (fun A => (k A : ℝ)) T = k (anc e T) / 4 ^ (T.j - e) := by unfold dyad; rw [if_pos a2]; rfl
    rw [hd] at b1
    have h4 : (1 : ℝ) ≤ 4 ^ (T.j - e) := one_le_pow₀ (by norm_num)
    set x := flux P Q lam T; set y := (sumDn (pinsOn u f t Q T) : ℝ); set F := flux P Q lam (anc e T); set K := (k (anc e T) : ℝ)
    set q := (4 : ℝ) ^ (T.j - e)
    have b3 : |K / q - F / q| ≤ 1 := by
      rw [← sub_div, abs_div, abs_of_pos (by linarith : 0 < q), div_le_one (by linarith), abs_sub_comm]; linarith
    have b4 : |y - F / q| ≤ 2 := by have := abs_sub_le y (K / q) (F / q); linarith
    have e16 : (16 : ℝ) ^ (T.j - e) = q ^ 2 := by show _ = ((4:ℝ) ^ (T.j - e)) ^ 2; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [flux_addPins, e16]
    have b5 : (x - y) ^ 2 ≤ 2 * x ^ 2 + 4 * (F ^ 2 / q ^ 2) + 16 := by
      have : (F / q) ^ 2 = F ^ 2 / q ^ 2 := div_pow _ _ _
      rw [← this]
      obtain ⟨c1, c2⟩ := abs_le.1 b4
      nlinarith [sq_nonneg (x + y), sq_nonneg (F / q - (y - F / q))]
    calc (x - y) ^ 2 / T.width Q ≤ (2 * x ^ 2 + 4 * (F ^ 2 / q ^ 2) + 16) / T.width Q := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum term).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have nw : ∀ T : Tile, 0 ≤ T.width Q := fun T => by unfold Tile.width; positivity
  have w1 : ∑ T ∈ S, flux P Q lam (anc e T) ^ 2 / 16 ^ (T.j - e) / T.width Q ≤ ∑ T ∈ (allTiles P.B Q).filter (fun T => e ≤ T.j), flux P Q lam (anc e T) ^ 2 / 16 ^ (T.j - e) / T.width Q :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => Finset.mem_filter.2 ⟨(mS T hT).1, (mS T hT).2.1⟩) fun T _ _ => by have := nw T; positivity
  have w2 : ∑ T ∈ S, 1 / T.width Q ≤ ∑ T ∈ allTiles P.B Q, 1 / T.width Q := Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => (mS T hT).1) fun T _ _ => by have := nw T; positivity
  linarith
end Pn
end FH.QG.SH
