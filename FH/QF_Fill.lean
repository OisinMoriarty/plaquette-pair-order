/-
FH.QF_Fill: **the filling at one state** (Theorem D.14, Construction): integers, words and crossings on the common mesh such that, for all crossing times in the slots and away from the inherited times and the time planes of the cubes, the pure cubes have the ports of Operation B and the
exceptional ones inherited data. No axioms, no `sorry`.
-/
import FH.QF_Big
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin
/-- the times to be avoided -/
def Av (lam : Record) (Q : Box) (cP : ℝ) (qP m Jm n : ℕ) (θ : ℝ) (I : Finset Dq) : Finset ℝ :=
  (lam.acts.map fun b => b.t).toFinset ∪ I.biUnion fun q => (Finset.range (2 ^ ((Jm - q.1) + n) + 1)).image fun j => tplane (Vq Q cP qP m Jm n θ q) ((Jm - q.1) + n) j
abbrev ph0 (Q : Box) : Phase := ⟨Q.ph.o, false, false, false⟩
/-- the crossings -/
def DD (Q : Box) (cP : ℝ) (qP m Jm n : ℕ) (θ : ℝ) (I : Finset Dq) (F : Fin 3 → N3 → ℤ) (Fp : Fin 3 → N3 → ZMod 2) : Cx Dq := mkCx I (qlo Jm) (qhi Jm) (Gθ Q cP qP m Jm n θ) F Fp
theorem near4 {G : Gd} {Q : Box} {ℓ ν Fm : ℝ} {F : Fin 3 → N3 → ℤ} (hG : G.Ok Q ℓ) (hν : |ν - 1| ≤ 1 / 400) (F0 : 0 ≤ Fm) (hb : Fb2 G ν F Fm) (h1 : Fm / G.R ^ 2 ≤ 1) : Near4 G ν F := fun p p0 p1 a ha b hb' => by
  have T := tix (ν := ν) (F := F) hG p (Nat.le_succ a) ha (Nat.le_succ b) hb'
  simp only [Nat.succ_eq_add_one, Nat.Ico_succ_singleton, Finset.sum_singleton] at T
  have B := rd_bd hG.R0 (u2 G ν F p) F0 (Nat.le_succ a) (Nat.le_succ b) fun b' h c' h' => hb p p1.le _ (divR hG.R0 (h.trans_le ha)).1 _ (divR hG.R0 (h'.trans_le hb')).1
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel_left, Nat.cast_one, mul_one] at B
  have c : (256 : ℝ) ≤ (el G a b).card := by
    rw [el_card hG ha hb']
    have h0 := Xm hG 0 ha; have h1 := Xm hG 1 hb'
    have a1 : (16:ℝ) ≤ ((G.X 0 (a + 1) - G.X 0 a : ℤ) : ℝ) := by exact_mod_cast (by omega : (16:ℤ) ≤ _)
    have a2 : (16:ℝ) ≤ ((G.X 1 (b + 1) - G.X 1 b : ℤ) : ℝ) := by exact_mod_cast (by omega : (16:ℤ) ≤ _)
    nlinarith
  have e : (cn G ν F p a b : ℝ) - (el G a b).card = ((cn G ν F p a b : ℝ) - ν * (el G a b).card) + (ν - 1) * (el G a b).card := by ring
  have q1 := abs_add_le ((cn G ν F p a b : ℝ) - ν * (el G a b).card) ((ν - 1) * (el G a b).card)
  have q2 : |(ν - 1) * ((el G a b).card : ℝ)| ≤ 1 / 400 * (el G a b).card := by rw [abs_mul, Nat.abs_cast]; gcongr
  have q3 := abs_sub_le ((cn G ν F p a b : ℝ) - ν * (el G a b).card) (mx (gz G.R (u2 G ν F p)) a (a + 1) b (b + 1)) 0
  rw [sub_zero, sub_zero] at q3
  rw [e]; linarith
/-- conclusions for one choice of integers -/
structure Fl (Pal : Palette) (P : Params) (Q : Box) (lam : Record) (k cP a ω Hb Cm : ℝ) (qP m Jm : ℕ) (θ : ℝ) (pure exc : Finset Dq) (vel : Dq → V3_D) (F : Fin 3 → N3 → ℤ) (Fp : Fin 3 → N3 → ZMod 2) : Prop where
  ok : (Gθ Q cP qP m Jm (nn' P m) θ).Ok Q (m / 2 ^ nn' P m - 257)
  fam : Fam (pure ∪ exc) (2 ^ Jm) (qlo Jm) (qhi Jm)
  ro : Ro Q lam (Sm3 (Gθ Q cP qP m Jm (nn' P m) θ))
  fit : ∀ c < (Gθ Q cP qP m Jm (nn' P m) θ).N, (Gθ Q cP qP m Jm (nn' P m) θ).T c + Pal.lo Pal.N ≤ (Gθ Q cP qP m Jm (nn' P m) θ).T (c + 1)
  num : (∀ κ, (DD Q cP qP m Jm (nn' P m) θ (pure ∪ exc) F Fp).slot κ < 2 * 5) ∧ (Fintype.card (DD Q cP qP m Jm (nn' P m) θ (pure ∪ exc) F Fp).K : ℝ) ≤ 2 * (Gθ Q cP qP m Jm (nn' P m) θ).M * (Gθ Q cP qP m Jm (nn' P m) θ).N ^ 2 * (5 : ℕ)
  res : ∀ (s : (DD Q cP qP m Jm (nn' P m) θ (pure ∪ exc) F Fp).K → ℝ) (L : List Ev), (DD Q cP qP m Jm (nn' P m) θ (pure ∪ exc) F Fp).Tim Pal s → IsLx (DD Q cP qP m Jm (nn' P m) θ (pure ∪ exc) F Fp) s L →
    (∀ κ, ∀ y ∈ Av lam Q cP qP m Jm (nn' P m) θ (pure ∪ exc), (Q.s ^ 6)⁻¹ ≤ |s κ - y|) →
      (∀ q ∈ pure, PortsB Pal P a ω (Jm - q.1) (vel q) (Vq Q cP qP m Jm (nn' P m) θ q) (recP (Vq Q cP qP m Jm (nn' P m) θ q) lam L (WW (Gθ Q cP qP m Jm (nn' P m) θ) Q lam Pal P.ν F Fp (Vq Q cP qP m Jm (nn' P m) θ q).t0) (WW (Gθ Q cP qP m Jm (nn' P m) θ) Q lam Pal P.ν F Fp (Vq Q cP qP m Jm (nn' P m) θ q).t1))) ∧
      ∀ q ∈ exc, InhSharp P Cm (40 * Hb * a) (Vq Q cP qP m Jm (nn' P m) θ q) (recP (Vq Q cP qP m Jm (nn' P m) θ q) lam L (WW (Gθ Q cP qP m Jm (nn' P m) θ) Q lam Pal P.ν F Fp (Vq Q cP qP m Jm (nn' P m) θ q).t0) (WW (Gθ Q cP qP m Jm (nn' P m) θ) Q lam Pal P.ν F Fp (Vq Q cP qP m Jm (nn' P m) θ q).t1))
theorem ancN {m s M a Hb y f A Ke cP t ω as : ℝ} (hs : 1 ≤ s) (M1 : 1 ≤ M) (a0 : 0 < a) (a1 : a ≤ 1) (a2 : 1 / √s ≤ a) (hm : s / M / 2 ≤ m) (Hb0 : 0 ≤ Hb) (c0 : 0 ≤ cP) (K0 : 0 ≤ Ke) (ω0 : 0 < ω) (ht : 1 ≤ t)
    (hy : |y| ≤ Hb) (hA : A = y / M ^ 2) (has : as = a * s ^ 2) (h1 : |f - as * A| ≤ Ke * (s * t)) (h2 : |m ^ 2 - s ^ 2 / M ^ 2| ≤ 2 * cP * s) (h3 : (Ke + 2 * cP * Hb) * (4 * M ^ 2) * t ≤ ω * √s) :
    |f - a * y * m ^ 2| ≤ ω * a * m ^ 2 := by
  have s0 : 0 < s := by linarith
  have q0 : 0 < √s := Real.sqrt_pos.2 s0
  have qq : √s * √s = s := Real.mul_self_sqrt s0.le
  have M0 : 0 < M := by linarith
  have e1 : as * A = a * y * (s ^ 2 / M ^ 2) := by rw [has, hA]; ring
  have b1 : |as * A - a * y * m ^ 2| ≤ a * Hb * (2 * cP * s) := by
    rw [e1, ← mul_sub, abs_mul, abs_mul, abs_of_pos a0, abs_sub_comm (s ^ 2 / M ^ 2)]; gcongr
  have b2 := abs_sub_le f (as * A) (a * y * m ^ 2)
  have b3 : a * Hb * (2 * cP * s) ≤ 2 * cP * Hb * (s * t) := by
    have : a * (Hb * (2 * cP * s)) ≤ 1 * (Hb * (2 * cP * s) * t) := by
      have : 0 ≤ Hb * (2 * cP * s) := by positivity
      exact mul_le_mul a1 (le_mul_of_one_le_right this ht) this zero_le_one
    nlinarith
  have b4 : (Ke + 2 * cP * Hb) * (s * t) ≤ ω * a * m ^ 2 := by
    have c1 : s ^ 2 ≤ 4 * M ^ 2 * m ^ 2 := by
      rw [div_div, div_le_iff₀ (by positivity)] at hm
      calc s ^ 2 ≤ (m * (M * 2)) ^ 2 := by gcongr
        _ = _ := by ring
    have c2 : √s * s ≤ a * s ^ 2 := by
      rw [div_le_iff₀ q0] at a2
      calc √s * s = 1 * (√s * s) := by ring
        _ ≤ (a * √s) * (√s * s) := by gcongr
        _ = a * (√s * √s) * s := by ring
        _ = _ := by rw [qq]; ring
    have c3 : (Ke + 2 * cP * Hb) * (4 * M ^ 2) * t * s ≤ ω * √s * s := by gcongr
    have c4 : ω * (√s * s) ≤ ω * (a * (4 * M ^ 2 * m ^ 2)) := mul_le_mul_of_nonneg_left (c2.trans (mul_le_mul_of_nonneg_left c1 a0.le)) ω0.le
    have : (4 * M ^ 2) * ((Ke + 2 * cP * Hb) * (s * t)) ≤ (4 * M ^ 2) * (ω * a * m ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  linarith
theorem fbN {s M a Hb Fm R B Ke t : ℝ} (hs : 1 ≤ s) (M1 : 1 ≤ M) (B0 : 0 ≤ B) (hR : ∀ X : ℝ, 0 ≤ X → X / R ^ 2 ≤ 16 * B ^ 2 * M ^ 2 * (X / s ^ 2)) (Hb0 : 0 ≤ Hb) (a0 : 0 ≤ a) (K0 : 0 ≤ Ke) (ht : 1 ≤ t) (hF : Fm = Hb * (a * s ^ 2) / M ^ 2 + Ke * (s * t)) :
    Fm / R ^ 2 ≤ 16 * B ^ 2 * Hb * a + 16 * B ^ 2 * (M ^ 2 * Ke + 1) * t / s := by
  have s0 : 0 < s := by linarith
  have M0 : 0 < M := by linarith
  refine (hR _ (by rw [hF]; positivity)).trans ?_
  have : 16 * B ^ 2 * M ^ 2 * (Fm / s ^ 2) = 16 * B ^ 2 * Hb * a + 16 * B ^ 2 * (M ^ 2 * Ke) * t / s := by rw [hF]; field_simp
  rw [this]
  have : 16 * B ^ 2 * (M ^ 2 * Ke) * t / s ≤ 16 * B ^ 2 * (M ^ 2 * Ke + 1) * t / s := by gcongr; linarith
  linarith
set_option maxHeartbeats 2000000 in
theorem fill1 {Pal : Palette} {P : Params} {Q : Box} {lam : Record} {v : Face → ℝ} {k cP a ω Hb Cm θ : ℝ} {qP m Jm nw : ℕ} (H : Gn Pal P Q lam v k cP a qP m Jm) (hθ : θ ∈ Set.Ico 0 cP) (hbad : θ ∉ bad Q lam cP m Jm (Jm + nn' P m) (Q.s ^ 6)⁻¹)
    (hg1 : (Q.s ^ 6)⁻¹ ≤ Pal.gap) (a1 : a ≤ 1) (a2 : 1 / √Q.s ≤ a) (ω0 : 0 < ω) (Hb0 : 0 ≤ Hb) (ha : 16 * P.B ^ 2 * Hb * a ≤ 1 / 2) (l2 : (Ke P.B k cP (κG k cP Jm) (2 ^ Jm) + 2 * cP * Hb) * (4 * (2 ^ Jm) ^ 2) * (1 + Real.log Q.s) ≤ ω * √Q.s)
    (Bdy : b₀ ∣ P.B) (hCm : Cx0 P.B (κG k cP Jm) (Ku P.B k cP (κG k cP Jm) (2 ^ Jm)) + 12 ≤ Cm)
    (hCnt : Ccnt (256 + κG k cP Jm + k) (Ku P.B k cP (κG k cP Jm) (2 ^ Jm)) ≤ Cm)
    {pure exc : Finset Dq} (hI : Fc3 (pure ∪ exc) Jm) (hin : ∀ q ∈ pure, ∀ i, qlo Jm q i ≠ 0 ∧ qhi Jm q i ≠ 2 ^ Jm) {w : Fin nw → V3_D} {κ : Dq → Fin nw} (hw : ∀ i d, |w i d| ≤ Hb) {A : Fin 3 → N3 → ℝ} (hA : MeshF (meanNorm P a Q lam) w Hb pure κ (2 ^ Jm) A) :
    ∃ F Fp, Fl Pal P Q lam k cP a ω Hb Cm qP m Jm θ pure exc (fun q => w (κ q)) F Fp := by
  classical
  obtain ⟨k0, c0, κ0, m1, m2, m3, m4⟩ := H.basic
  have b8 := H.B8
  have s0 := H.s0
  have sp : 0 < Q.s := by linarith
  have lg := Real.log_nonneg s0
  set t := 1 + Real.log Q.s with ht
  have t1 : 1 ≤ t := by linarith
  have hB : 0 < P.B := by have : (0:ℝ) < P.B := by linarith
                          exact_mod_cast this
  have M1 : (1:ℝ) ≤ 2 ^ Jm := one_le_pow₀ (by norm_num)
  have M0 : (0:ℝ) < 2 ^ Jm := by linarith
  set n := nn' P m with hn
  set G := Gθ Q cP qP m Jm n θ with hGd
  have GM : G.M = 2 ^ Jm := rfl
  have GR : G.R = 2 ^ n := rfl
  have GMc : (G.M : ℝ) = 2 ^ Jm := by rw [GM]; push_cast; rfl
  have hG : G.Ok Q (m / 2 ^ n - 257) := H.hm.ok hθ
  obtain ⟨nq, r1, r2⟩ := H.nq
  obtain ⟨⟨lv1, lv2⟩, -⟩ := H.lv
  have pn0 : (0:ℝ) < 2 ^ n := by positivity
  have ll : (P.B : ℝ) - 257 ≤ m / 2 ^ n - 257 := by
    have : (P.B : ℝ) ≤ m / 2 ^ n := by rw [le_div_iff₀ pn0]; exact lv1
    linarith
  obtain ⟨hW, hW3⟩ := H.w hθ
  set KE := Ke P.B k cP (κG k cP Jm) (2 ^ Jm) with hKE
  have KE0 : 0 ≤ KE := by rw [hKE]; unfold Ke Kd; positivity
  have KU : Ku P.B k cP (κG k cP Jm) (2 ^ Jm) = 16 * P.B ^ 2 * ((2 ^ Jm) ^ 2 * KE + 1) := rfl
  set ul := Ku P.B k cP (κG k cP Jm) (2 ^ Jm) with hul
  have ul0 : 0 ≤ ul := by rw [KU]; positivity
  -- the bound `Hb` of the normals
  have hg : ∀ f, |meanNorm P a Q lam f| ≤ Hb := fun f => by
    have MM : (0:ℝ) < ((2 ^ Jm : ℕ) : ℝ) ^ 2 := by push_cast; positivity
    have Mn : 0 < 2 ^ Jm := by positivity
    have up : ∀ d : Fin 3, |meanNorm P a Q lam (fh d)| ≤ Hb ∧ |meanNorm P a Q lam (fl d)| ≤ Hb := fun d => by
      constructor
      · have := hA.bd d (Function.update (fun _ => 0) d (2 ^ Jm)) fun i hi => by rw [Function.update_of_ne hi]; exact Mn
        rw [hA.hi d _ (fun i hi => by rw [Function.update_of_ne hi]; exact Mn) (Function.update_self ..), abs_div, abs_of_pos MM, div_le_div_iff_of_pos_right MM] at this; exact this
      · have := hA.bd d (fun _ => 0) fun i hi => Mn
        rw [hA.lo d _ (fun i hi => Mn) rfl, abs_div, abs_of_pos MM, div_le_div_iff_of_pos_right MM, abs_neg] at this; exact this
    cases f
    exacts [(up 0).2, (up 0).1, (up 1).2, (up 1).1, (up 2).2, (up 2).1]
  set U := 16 * (P.B:ℝ) ^ 2 * Hb * a + ul * t / Q.s with hU
  have U3 : U ≤ 1 := by
    have : ul * t / Q.s ≤ 1 / 2 := by rw [div_le_iff₀ sp]; linarith [H.l1]
    linarith
  have U1 : ∀ f, |v f| * rQ P Q ^ 2 ≤ U := fun f => (H.vb hg f).trans (by
    rw [hU]; have : 16 * (P.B:ℝ) ^ 2 * t / Q.s ≤ ul * t / Q.s := by
      gcongr; rw [KU]; have : 0 ≤ (2 ^ Jm : ℝ) ^ 2 * KE := by positivity
      have := mul_nonneg (show (0:ℝ) ≤ 16 * P.B ^ 2 by positivity) this; linarith
    linarith)
  have rr1 : 100 ≤ rQ P Q ^ 2 := by nlinarith
  have v1 : ∀ f, |v f| ≤ 1 / 100 := fun f => by have := (U1 f).trans U3; have := abs_nonneg (v f); nlinarith
  have ro : Ro Q lam (Sm3 G) := ⟨H.reg.wf, H.reg.half, off_m H.hm hθ hbad (by positivity)⟩
  have hfit : Pal.lo Pal.N ≤ (P.B : ℝ) / 2 := H.fit
  have fit : ∀ c < G.N, G.T c + Pal.lo Pal.N ≤ G.T (c + 1) := fun c hc => by
    have := (hG.gr 2).gap c hc
    have : G.T c + (m / 2 ^ n - 257) ≤ G.T (c + 1) := this
    linarith
  have ap : 0 < a * Q.s ^ 2 := mul_pos H.a0 (by positivity)
  have an : ∀ f, a * Q.s ^ 2 * meanNorm P a Q lam f = flux P Q lam ⟨f, 0, 0, 0⟩ := fun f => by unfold meanNorm; exact mul_div_cancel₀ _ ap.ne'
  obtain ⟨F, Fp, f1, f2', f3, f4, f5⟩ := ints (m := (m:ℝ)) (κg := κG k cP Jm) (η := 2 * cP * Q.s) hG hW (Nat.cast_nonneg m) nq rfl H.reg H.nu (fun f => (v1 f).trans (by norm_num)) H.et ro fit (as := a * Q.s ^ 2) (A := A) (fun c hc => hA.bal c (mem_cel.1 hc))
    (fun d c hc h0 => by rw [hA.lo d c hc h0, mul_div_assoc', mul_neg, an, GM]) (fun d c hc h0 => by rw [hA.hi d c hc h0, mul_div_assoc', an, GM])
  have f5 : ∀ d c, (∀ i ≠ d, c i < G.M) → c d ≤ G.M → |F0 G P.ν F d c - (a * Q.s ^ 2) * A d c| ≤ KE * (Q.s * t) := fun d c h h' => by
    have := (f5 d c h h').trans H.er
    unfold Tg at this; unfold F0; rwa [sub_sub, add_comm (ite _ _ _)]
  set Fm := Hb * (a * Q.s ^ 2) / (2 ^ Jm) ^ 2 + KE * (Q.s * t) with hFm
  have Fm0 : 0 ≤ Fm := by have := H.a0; positivity
  have f6 : ∀ d c, (∀ i ≠ d, c i < G.M) → c d ≤ G.M → |F0 G P.ν F d c| ≤ Fm := fun d c h h' => by
    have b := hA.bd d c h
    have q := abs_sub_le (F0 G P.ν F d c) ((a * Q.s ^ 2) * A d c) 0
    rw [sub_zero, sub_zero] at q
    have : |(a * Q.s ^ 2) * A d c| ≤ Hb * (a * Q.s ^ 2) / (2 ^ Jm) ^ 2 := by
      rw [abs_mul, abs_of_pos ap]; push_cast at b
      calc _ ≤ a * Q.s ^ 2 * (Hb / (2 ^ Jm) ^ 2) := by gcongr
        _ = _ := by ring
    linarith [f5 d c h h']
  have b1 : Fb G.M F Fm := fun d p hp b hb c hc => by
    obtain ⟨v1, v2, v3⟩ := fv_v d p b c
    have := f6 (dE d) (fv d p b c) ((all3 d _).2 ⟨fun h => absurd rfl h, fun _ => by rw [v2]; exact hb, fun _ => by rw [v3]; exact hc⟩) (by rw [v1]; exact hp)
    unfold F0 at this; rwa [if_neg (dF_dE d).2, sub_zero] at this
  have b2 : Fb2 G P.ν F Fm := fun p hp a' ha' b' hb' => by
    have := f6 2 ![a', b', p] (fun i hi => by fin_cases i; exacts [ha', hb', absurd rfl hi]) hp
    unfold F0 at this; rw [if_pos rfl] at this; exact this
  have U2 : Fm / G.R ^ 2 ≤ U := by
    rw [hU, KU]; exact fbN (Fm := Fm) (R := ((2 ^ n : ℕ) : ℝ)) (t := t) (Ke := KE) s0 M1 (Nat.cast_nonneg _) H.rr.2 Hb0 H.a0.le KE0 t1 hFm
  have N4 : Near4 G P.ν F := near4 hG H.nu Fm0 b2 (U2.trans U3)
  have fam := hI.fam
  set D := DD Q cP qP m Jm n θ (pure ∪ exc) F Fp with hD
  have lets := cardF D (n := 5) (lets_len D (F := F) (Fp := Fp) (fun _ _ _ _ => rfl) hG.R0 Fm0 b1 (U2.trans U3))
  refine ⟨F, Fp, hG, fam, ro, fit, lets, fun s L hT hL hav => ?_⟩
  set W := WW G Q lam Pal P.ν F Fp with hWW
  have S : Sup Pal P D Q (m / 2 ^ n - 257) (ph0 Q) (qs Jm m) s lam W L F Fp v k (rQ P Q) (JQ P Q) :=
    ⟨hG, fam, hT, hL, ro, fun _ _ _ _ => rfl, H.reg, nq, rfl, H.nu, by show W (G.T 0) = _; rw [hG.t0]; exact WW_0, by show W (G.T G.N) = _; rw [hG.t1]; exact WW_1, fun p p0 p1 => WW_p hG p0 p1, N4⟩
  have Cz : Con Letter.n D lam W (fnF G.R F) F := con_z hG N4 f1
  have C2 := con_2 (I := pure ∪ exc) (lo := qlo Jm) (hi := qhi Jm) (Pal := Pal) (F := F) hG N4 f2'
  have jq := fun q (hq : q ∈ pure ∪ exc) => hI.j q hq
  have qm : ∀ q, (m : ℝ) ≤ qs Jm m q := fun q => by unfold qs; exact le_mul_of_one_le_left (Nat.cast_nonneg m) (one_le_pow₀ (by norm_num))
  have lst : ∀ q, lastLevel P.B (qs Jm m q) = (Jm - q.1) + n := fun q => last_e hB (by exact_mod_cast m3) _
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · have hqI : q ∈ pure ∪ exc := Finset.mem_union_left _ hq
    have O : Own D (ph0 Q) (qs Jm m) q ((Jm - q.1) + n) := own_q H.hm hθ hI hqI rfl rfl rfl (hin q hq)
    have m0' : 0 < m := by have : (0:ℝ) < m := by linarith
                           exact_mod_cast this
    have hhi : ∀ i, qhi Jm q i = qlo Jm q i + 2 ^ (Jm - q.1) := fun i => by unfold qhi qlo; ring
    refine pure_ok S hqI Cz C2 f3 f4 (N := (Jm - q.1) + n) (e := Jm - q.1) (m := m) O (by rw [Nat.add_sub_cancel_left]; rfl) (Nat.le_add_right _ _) (hin q hq) hhi (lst q) rfl m0' (a := a) (ω := ω) (w := w (κ q)) fun d c hc hd => ?_
    have l := fam.lt q hqI
    have cM : ∀ i ≠ d, c i < G.M := fun i hi => (hc i hi).2.trans_le (l i).2
    have cd : c d ≤ G.M := by rcases hd with h | h; exacts [by rw [h]; exact (l d).1.le.trans (l d).2, by rw [h]; exact (l d).2]
    have val := hA.val q hq (2 ^ (Jm - q.1)) (by rw [← pow_add]; congr 1; have := (jq q hqI).2; omega) d c (fun i hi => hc i hi) (by rcases hd with h | h; exacts [h.ge, by rw [h]; exact (l d).1.le]) (by rcases hd with h | h; exacts [by rw [h]; exact (l d).1.le, h.le])
    have e := f5 d c cM cd
    have et := H.et
    push_cast at val et
    exact ancN (M := (2:ℝ) ^ Jm) (Hb := Hb) (cP := cP) (Ke := KE) (t := t) s0 M1 H.a0 a1 a2 m2 Hb0 c0.le KE0 ω0 t1 (hw _ _) val rfl e et l2
  · have hqI : q ∈ pure ∪ exc := Finset.mem_union_right _ hq
    obtain ⟨sO, sd1, sd2, sd3, -⟩ := sides H.hm hθ hI hqI
    have avA : ∀ κ', ∀ b ∈ lam.acts, (Q.s ^ 6)⁻¹ ≤ |s κ' - b.t| := fun κ' b hb => hav κ' b.t (Finset.mem_union_left _ (List.mem_toFinset.2 (List.mem_map.2 ⟨b, hb, rfl⟩)))
    have sQ : qs Jm m q ≤ Q.s := by
      have j1 := jq q hqI
      have e : (2:ℝ) ^ (Jm - q.1) ≤ 2 ^ Jm / 2 := by
        rw [le_div_iff₀ (by norm_num), ← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      unfold qs
      have h1 : (m:ℝ) ≤ Q.s / 2 ^ Jm + cP / 2 := by linarith [(abs_le.1 H.ms).2]
      calc _ ≤ (2:ℝ) ^ Jm / 2 * (Q.s / 2 ^ Jm + cP / 2) := by gcongr
        _ = Q.s / 2 + cP * 2 ^ Jm / 4 := by field_simp; ring
        _ ≤ _ := by linarith [H.s2]
    have rho : (qs Jm m q) ^ (-Cm) ≤ (Q.s ^ 6)⁻¹ := by
      have x1 : √Q.s ≤ qs Jm m q := by
        refine le_trans ?_ ((m2).trans (qm q))
        rw [div_div, le_div_iff₀ (by positivity)]
        have : 2 * 2 ^ Jm ≤ √Q.s := Real.le_sqrt_of_sq_le (by nlinarith [H.s1])
        have q := Real.mul_self_sqrt sp.le
        nlinarith [Real.sqrt_nonneg Q.s]
      have x0 : 1 ≤ √Q.s := by rw [Real.one_le_sqrt]; exact s0
      have C12 : (12:ℝ) ≤ Cm := by
        have : 0 ≤ Cx0 P.B (κG k cP Jm) ul := by unfold Cx0; positivity
        linarith
      rw [Real.rpow_neg (by linarith)]
      refine inv_anti₀ (by positivity) ?_
      calc Q.s ^ 6 = (√Q.s) ^ (12 : ℕ) := by rw [show 12 = 2 * 6 by norm_num, pow_mul, Real.sq_sqrt sp.le]
        _ = (√Q.s) ^ ((12 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (√Q.s) ^ Cm := Real.rpow_le_rpow_of_exponent_le x0 (by push_cast; exact C12)
        _ ≤ _ := Real.rpow_le_rpow (by linarith) x1 (by linarith)
    refine exc_ok S (Fm := Fm) (U := U) ⟨b8, ll, r1, r2, hW3, Fm0, b1, b2, U1, U2, U3, v1⟩ hqI Cz C2 f3 f4 (κ' := κG k cP Jm) (ua := 16 * P.B ^ 2 * Hb * a) (ul := ul) sO sd1 sd2 sd3 (m3.trans (qm q)) sQ ul0 le_rfl ?_ Bdy (by linarith) hCnt rho hg1 avA fun j hj => ?_
    · rw [div_le_iff₀ (by have : (0:ℝ) < P.B - 257 := by linarith
                          positivity)]
      have h1 : 32 * (P.B:ℝ) ^ 2 ≤ 40 * (P.B - 257) ^ 2 := by nlinarith
      have h2 : 0 ≤ Hb * a := mul_nonneg Hb0 H.a0.le
      nlinarith [mul_le_mul_of_nonneg_left h1 h2]
    · rw [lst] at hj ⊢
      refine ⟨fun κ' => hav κ' _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨q, hqI, Finset.mem_image.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hj), rfl⟩⟩)), ?_⟩
      exact off_q H.hm hθ hbad hI hqI hg1 (fun b hb => edge nq rfl H.reg (by linarith) hb) hj
end FH.QF
#print axioms FH.QF.fill1
