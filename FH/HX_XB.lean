/-
FH.HX_XB: (H31), (H32) for one wedge of momenta and the sum over dyadic shells, for an abstract system (`wedge_core`, `Wd`, `mode_sum`); port of FH.HX_TG, FH.HX_TH.
-/
import FH.HX_XA

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX
open FH.HX.Pm (chI moI char_inj sumI cG cJ cG_le log_small wedge_num KW KW_nn)

section W
variable {L : ℕ} [NeZero L] {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Sys L n]
lemma opN_G (g : Matrix n n ℂ) (g1 : opN g ≤ 1) (W : Finset (Site L)) (l : ℝ) : opN (fam (Xg g) (Yg g) (cG W l)) ≤ 1 + 2 * Nn L * |l| := by
  refine le_trans ?_ (cG_le W l)
  unfold fam; refine (opN_sum _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (opN_smul' _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  refine (opN_kron _ _).trans (mul_le_one₀ ?_ (opN_nonneg _) ?_)
  · exact (opN_mul _ _).trans (mul_le_one₀ (Af_le i) (opN_nonneg _) g1)
  · exact (opN_mul _ _).trans (mul_le_one₀ (Af_le' i) (opN_nonneg _) g1)
/-- difference of the two densities -/
lemma d_diff {β : ℝ} {g : Matrix n n ℂ} (q : Site L) : |dG β (Hs L n) (bp (bs L n) q * g) - dG β (Hs L n) ((bp (bs L n) q)ᴴ * g)| ≤ 2 / Nn L * dG β (Hs L n) g := by
  have st := rG_state (Hs_h (L := L) (n := n)) β
  set b := bp (bs L n) q
  have e : dG β (Hs L n) (b * g) - dG β (Hs L n) (bᴴ * g) = (ex (rG β (Hs L n)) (gᴴ * (brk bᴴ b) * g)).re := by
    unfold dG; rw [gib_rG, gib_rG, ← Complex.sub_re, ← ex_sub']; congr 2
    unfold brk; simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_sub, sub_mul, mul_assoc]
  rw [e]
  refine (Complex.abs_re_le_norm _).trans ((sn_cs3 st g _ g).trans ?_)
  have c : opN (brk bᴴ b) ≤ 2 / Nn L := bp_cm q
  have s2 : sn (rG β (Hs L n)) g * sn (rG β (Hs L n)) g = dG β (Hs L n) g := by rw [← pow_two, sn_sq st]; unfold dG; rw [gib_rG]
  rw [s2]; exact mul_le_mul_of_nonneg_right c (dG_nn _)

set_option maxHeartbeats 2000000 in
/-- **one wedge** (Steps 4 and 5) -/
theorem wedge_core {C0 : ℝ} (hC0 : 1 ≤ C0) (hL : 4 ≤ L) {β M u s : ℝ} (hM : 0 < M) (hML : M^4 = L) (hβ : Nn L ≤ β) {g : Matrix n n ℂ} (g1 : opN g ≤ 1) (gc : Chg L 0 g) (gm : Mom (0 : Site L) g)
    (hp : ((Nn L)⁻¹)^4 ≤ dG β (Hs L n) g) (hE : EG β (Hs L n) g ≤ dG β (Hs L n) g * (C0 * (M⁻¹)^7)) {J : Site L → ℝ} (hJ0 : ∀ q, 0 ≤ J q) (hJ : ∑ q, J q ≤ 2)
    (hA : ∀ q, EG β (Hs L n) (bp (bs L n) q * g) ≤ dG β (Hs L n) g * (2 * C0 * (M⁻¹)^8 + C0 * (M⁻¹)^7 * Real.sqrt (J q)))
    (hA' : ∀ q, EG β (Hs L n) ((bp (bs L n) q)ᴴ * g) ≤ dG β (Hs L n) g * (2 * C0 * (M⁻¹)^8 + C0 * (M⁻¹)^7 * Real.sqrt (J q)))
    (hz : ∀ j, ∀ h : ℝ, (h = (M⁻¹)^6 ∨ h = -(M⁻¹)^6) → pf β (two (Hs L n) - (h:ℂ) • Jj (bs L n) j) ≤ Real.exp (β * (C0 * (M⁻¹)^4)) * pf β (two (Hs L n)))
    (hu : 0 < u) (hu2 : u ≤ 1/2) (hs : s = 1 ∨ s = -1) (j : Bool) (W : Finset (Site L))
    (hW : ∀ q ∈ W, (u/2 < pinf q ∧ pinf q ≤ u) ∧ u/2 < s * pj q j ∧ s * pj q j ≤ u) (thr : ∀ q ∈ W, 4 / Nn L * dG β (Hs L n) g ≤ dG β (Hs L n) (bp (bs L n) q * g)) :
    ∑ q ∈ W, dG β (Hs L n) (bp (bs L n) q * g) ≤ 3 * (40 * (3 * C0 + 32)^2) * Real.sqrt u * dG β (Hs L n) g := by
  classical
  have hN := Nn_pos (L := L)
  have hNM : Nn L = M^8 := by unfold Nn; rw [← hML]; ring
  set H := Hs L n with hH
  set p := dG β H g with hpd
  obtain ⟨a, ha⟩ : ∃ a : Site L → ℝ, a = fun q => dG β H (bp (bs L n) q * g) := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : Site L → ℝ, a' = fun q => dG β H ((bp (bs L n) q)ᴴ * g) := ⟨_, rfl⟩
  have haq : ∀ q, dG β H (bp (bs L n) q * g) = a q := fun q => by rw [ha]
  have haq' : ∀ q, dG β H ((bp (bs L n) q)ᴴ * g) = a' q := fun q => by rw [ha']
  have a'n : ∀ q, 0 ≤ a' q := fun q => by rw [← haq']; exact dG_nn _
  simp only [haq] at thr ⊢
  set m := M⁻¹ with hm
  have m0 : 0 < m := inv_pos.mpr hM
  have mM : m * M = 1 := inv_mul_cancel₀ hM.ne'
  have L4 : (4:ℝ) ≤ L := by exact_mod_cast hL
  have M1 : 1 ≤ M := by
    by_contra h; push_neg at h
    have : M^4 < 1 := pow_lt_one₀ hM.le h (by norm_num)
    linarith
  have m1 : m ≤ 1 := inv_le_one_of_one_le₀ M1
  have p0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have βp : 0 < β := hN.trans_le hβ
  rcases W.eq_empty_or_nonempty with rfl | ⟨q0, hq0⟩
  · rw [Finset.sum_empty]; have := Real.sqrt_nonneg u; positivity
  have uM : 1 ≤ u * M^4 := by
    have := pinf_grid (lt_trans (by positivity) (hW q0 hq0).1.1)
    have h2 := this.trans (hW q0 hq0).1.2
    rw [div_le_iff₀ (by linarith)] at h2
    rw [hML]; linarith [Real.two_le_pi]
  have a4 : ∀ q ∈ W, 4 / Nn L * p ≤ a q := thr
  have ap : ∀ q ∈ W, 0 < a q := fun q hq => lt_of_lt_of_le (by positivity) (a4 q hq)
  have a'l : ∀ q ∈ W, a q / 2 ≤ a' q ∧ a' q ≤ 3 / 2 * a q := fun q hq => by
    have d := abs_le.mp (d_diff (β := β) (g := g) q)
    rw [← hH, haq, haq', ← hpd] at d
    have t := a4 q hq
    have e : 4 / Nn L * p = 2 * (2 / Nn L * p) := by ring
    rw [e] at t
    exact ⟨by linarith [d.1, d.2], by linarith [d.1, d.2]⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ q ∈ W, 2 * (a q * a' q) := ⟨_, rfl⟩
  set η := fun q => 2 * C0 * m^8 + C0 * m^7 * Real.sqrt (J q) with hη
  have η0 : ∀ q, 0 ≤ η q := fun q => by have := Real.sqrt_nonneg (J q); simp only [hη]; positivity
  obtain ⟨E2, hE2⟩ : ∃ E2, E2 = ∑ q ∈ W, 2 * (p * η q * a q + a' q * (p * η q)) := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = (C0 + 32) * m^4 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = m^6 * ∑ q ∈ W, 4 * Nn L * (s * Real.sin (pj q j)) * (a q * a' q) := ⟨_, rfl⟩
  have dg : ∀ l : ℝ, dG β (two H) (fam (Xg g) (Yg g) (cG W l)) = p^2 + l^2 * D := fun l => by rw [hH, dG_G g gc gm W l, ← hH, hD]; simp only [haq, haq']; rfl
  have D1 : (Nn L)⁻¹^10 ≤ D := by
    have t := a4 q0 hq0; have t' := (a'l q0 hq0).1
    have o : (Nn L)⁻¹^5 ≤ a q0 := by
      refine le_trans ?_ t
      calc (Nn L)⁻¹^5 = (Nn L)⁻¹ * (Nn L)⁻¹^4 := by ring
        _ ≤ (Nn L)⁻¹ * p := mul_le_mul_of_nonneg_left hp (by positivity)
        _ ≤ _ := by rw [div_eq_mul_inv]; nlinarith [mul_pos (inv_pos.mpr hN) p0]
    have o' : (Nn L)⁻¹^5 ≤ 2 * a' q0 := by linarith
    have nn : ∀ r ∈ W, 0 ≤ 2 * (a r * a' r) := fun r hr => by
      have h1 := ap r hr
      have h2 := a'n r
      positivity
    have f := Finset.single_le_sum (f := fun r => 2 * (a r * a' r)) nn hq0
    rw [hD]; refine le_trans ?_ f
    calc (Nn L)⁻¹^10 = (Nn L)⁻¹^5 * (Nn L)⁻¹^5 := by ring
      _ ≤ a q0 * (2 * a' q0) := mul_le_mul o o' (by positivity) (ap q0 hq0).le
      _ = _ := by ring
  have N1 : 1 ≤ Nn L := by rw [hNM]; exact one_le_pow₀ M1
  have p2 : (Nn L)⁻¹^10 ≤ p^2 := by
    calc (Nn L)⁻¹^10 ≤ (Nn L)⁻¹^8 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ N1) (by norm_num)
      _ = ((Nn L)⁻¹^4)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hp 2
  have D0 : 0 ≤ D := le_trans (by positivity) D1
  -- the trial inequality
  have key : ∀ l : ℝ, 0 ≤ (p^2 * ℓ + 2 * p * (p * (C0 * m^7))) - 2 * l * b + l^2 * (D * ℓ + E2) := fun l => by
    have dpos : 0 < dG β (two H) (fam (Xg g) (Yg g) (cG W l)) := by rw [dg]; positivity
    have h' : (-s * m^6 = m^6 ∨ -s * m^6 = -m^6) := by rcases hs with h | h <;> rw [h] <;> simp
    have t := trial (two_he Hs_h) (Jj_herm (bs L n) j) βp dpos (hz j (-s * m^6) h')
    have eg := EG_G (β := β) g gc gm W l
    have jg := J_G (β := β) g gc gm W l j
    rw [← hH] at eg jg
    simp only [haq, haq'] at eg jg
    have lg := log_small (N := Nn L) (R := opN (fam (Xg g) (Yg g) (cG W l))) (d := dG β (two H) (fam (Xg g) (Yg g) (cG W l))) (l := l) (β := β) (Lr := L) (by linarith) rfl hβ (opN_nonneg _) (opN_G g g1 W l) (by
      rw [dg]; have := mul_le_mul_of_nonneg_left D1 (sq_nonneg l); linarith)
    have Lm : (L:ℝ)⁻¹ = m^4 := by rw [← hML, hm, inv_pow]
    rw [Lm] at lg
    rw [jg, eg, dg] at t
    rw [dg] at lg
    have q1 : (p^2 + l^2 * D) * (C0 * m^4 + β⁻¹ * Real.log (opN (fam (Xg g) (Yg g) (cG W l))^2 / (p^2 + l^2 * D))) ≤ (p^2 + l^2 * D) * ℓ :=
      mul_le_mul_of_nonneg_left (by rw [hℓ]; linarith) (by positivity)
    have q2 : 2 * (p * EG β H g) ≤ 2 * p * (p * (C0 * m^7)) := by have := mul_le_mul_of_nonneg_left hE p0.le; linarith
    have q3 : ∑ q ∈ W, 2 * (EG β H ((bp (bs L n) q)ᴴ * g) * a q + a' q * EG β H (bp (bs L n) q * g)) ≤ E2 := by
      rw [hE2]; refine Finset.sum_le_sum fun q hq => ?_
      have r1 := mul_le_mul_of_nonneg_right (hA' q) (ap q hq).le
      have r2 := mul_le_mul_of_nonneg_left (hA q) (a'n q)
      exact mul_le_mul_of_nonneg_left (add_le_add r1 r2) (by norm_num)
    have q4 := mul_le_mul_of_nonneg_left q3 (sq_nonneg l)
    have q5 : -s * m^6 * -(l * ∑ q ∈ W, 8 * Nn L * Real.sin (pj q j) * (a q * a' q)) = 2 * l * b := by
      rw [hb, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [q5] at t
    linarith
  have hsn : ∀ q ∈ W, u / 4 ≤ s * Real.sin (pj q j) := fun q hq => by
    have e : s * Real.sin (pj q j) = Real.sin (s * pj q j) := by rcases hs with h | h <;> rw [h] <;> simp
    rw [e]
    have h1 := (hW q hq).2
    have x0 : 0 < s * pj q j := by linarith [h1.1]
    have x1 := sin_lb hu (x := s * pj q j) (by rw [abs_of_pos x0]; exact h1.1) (by rw [abs_of_pos x0]; linarith [h1.2])
    rwa [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi x0.le (by linarith [h1.2, Real.two_le_pi]))] at x1
  exact wedge_num W a a' J (fun q => s * Real.sin (pj q j)) hC0 p0 M1 m0 m1 mM hNM hN hu hu2 uM hJ0 ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => hJ0 q).trans hJ) ap a'l hsn (shell_card hu W fun q hq => (hW q hq).1) hD hE2 hℓ hb key
/-- the hypotheses of the wedge for one filter -/
structure Wd (C0 β M : ℝ) (g : Matrix n n ℂ) (J : Site L → ℝ) : Prop where
  C1 : 1 ≤ C0
  L4 : 4 ≤ L
  M0 : 0 < M
  ML : M^4 = L
  bN : Nn L ≤ β
  g1 : opN g ≤ 1
  gc : Chg L 0 g
  gm : Mom (0 : Site L) g
  hp : ((Nn L)⁻¹)^4 ≤ dG β (Hs L n) g
  hE : EG β (Hs L n) g ≤ dG β (Hs L n) g * (C0 * (M⁻¹)^7)
  J0 : ∀ q, 0 ≤ J q
  J2 : ∑ q, J q ≤ 2
  hA : ∀ q, EG β (Hs L n) (bp (bs L n) q * g) ≤ dG β (Hs L n) g * (2 * C0 * (M⁻¹)^8 + C0 * (M⁻¹)^7 * Real.sqrt (J q))
  hA' : ∀ q, EG β (Hs L n) ((bp (bs L n) q)ᴴ * g) ≤ dG β (Hs L n) g * (2 * C0 * (M⁻¹)^8 + C0 * (M⁻¹)^7 * Real.sqrt (J q))
  hz : ∀ j, ∀ h : ℝ, (h = (M⁻¹)^6 ∨ h = -(M⁻¹)^6) → pf β (two (Hs L n) - (h:ℂ) • Jj (bs L n) j) ≤ Real.exp (β * (C0 * (M⁻¹)^4)) * pf β (two (Hs L n))
variable {C0 β M : ℝ} {g : Matrix n n ℂ} {J : Site L → ℝ}
theorem shell_sum (w : Wd C0 β M g J) {u : ℝ} (hu : 0 < u) (hu2 : u ≤ 1/2) :
    ∑ q ∈ Finset.univ.filter (fun q : Site L => u/2 < pinf q ∧ pinf q ≤ u), dG β (Hs L n) (bp (bs L n) q * g) ≤ KW C0 * Real.sqrt u * dG β (Hs L n) g := by
  classical
  set p := dG β (Hs L n) g with hp
  have hN := Nn_pos (L := L)
  have p0 : 0 ≤ p := dG_nn _
  set a : Site L → ℝ := fun q => dG β (Hs L n) (bp (bs L n) q * g) with ha
  have a0 : ∀ q, 0 ≤ a q := fun q => dG_nn _
  set Sh := Finset.univ.filter (fun q : Site L => u/2 < pinf q ∧ pinf q ≤ u)
  let W : ℝ → Bool → Finset (Site L) := fun s j => Sh.filter fun q => (u/2 < s * pj q j ∧ s * pj q j ≤ u) ∧ 4 / Nn L * p ≤ a q
  set X := 3 * (40 * (3 * C0 + 32)^2) * Real.sqrt u * p with hX
  have wb : ∀ s j, (s = 1 ∨ s = -1) → ∑ q ∈ W s j, a q ≤ X := fun s j hs =>
    wedge_core w.C1 w.L4 w.M0 w.ML w.bN w.g1 w.gc w.gm w.hp w.hE w.J0 w.J2 w.hA w.hA' w.hz hu hu2 hs j (W s j)
      (fun q hq => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2, (Finset.mem_filter.mp hq).2.1⟩) (fun q hq => (Finset.mem_filter.mp hq).2.2)
  have pt : ∀ q ∈ Sh, a q ≤ 4 / Nn L * p + ((if q ∈ W 1 false then a q else 0) + (if q ∈ W 1 true then a q else 0) + (if q ∈ W (-1) false then a q else 0) + (if q ∈ W (-1) true then a q else 0)) := fun q hq => by
    have nn : ∀ s j, 0 ≤ (if q ∈ W s j then a q else 0) := fun s j => by split_ifs; exacts [a0 q, le_rfl]
    have n1 := nn 1 false; have n2 := nn 1 true; have n3 := nn (-1) false; have n4 := nn (-1) true
    have p4 : 0 ≤ 4 / Nn L * p := by positivity
    by_cases hc : 4 / Nn L * p ≤ a q
    swap
    · push_neg at hc; linarith
    have hs := (Finset.mem_filter.mp hq).2
    have m : ∀ s j, (u/2 < s * pj q j ∧ s * pj q j ≤ u) → (if q ∈ W s j then a q else 0) = a q := fun s j h => if_pos (Finset.mem_filter.mpr ⟨hq, h, hc⟩)
    have key : ∀ j, pinf q = |pj q j| → a q ≤ (if q ∈ W 1 j then a q else 0) + (if q ∈ W (-1) j then a q else 0) := fun j hj => by
      rw [hj] at hs
      rcases abs_cases (pj q j) with ⟨e, _⟩ | ⟨e, _⟩
      · rw [m 1 j (by rw [one_mul, ← e]; exact hs)]; linarith [nn (-1) j]
      · rw [m (-1) j (by rw [neg_one_mul, ← e]; exact hs)]; linarith [nn 1 j]
    rcases max_choice |pj q false| |pj q true| with h | h
    · have := key false h; linarith
    · have := key true h; linarith
  refine (Finset.sum_le_sum pt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have fl : ∀ s j, (s = 1 ∨ s = -1) → ∑ q ∈ Sh, (if q ∈ W s j then a q else 0) ≤ X := fun s j hs => by
    rw [← Finset.sum_filter]
    have : Sh.filter (fun q => q ∈ W s j) = W s j := by
      ext q; simp only [Finset.mem_filter, W]; tauto
    rw [this]; exact wb s j hs
  have c := shell_card hu Sh fun q hq => (Finset.mem_filter.mp hq).2
  have c' : (Sh.card : ℝ) * (4 / Nn L * p) ≤ 4 * Real.sqrt u * p := by
    have su : u^2 ≤ Real.sqrt u := by
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt hu.le]
      calc (u^2)^2 = u^4 := by ring
        _ ≤ u := pow_le_of_le_one hu.le (by linarith) (by norm_num)
    calc (Sh.card : ℝ) * (4 / Nn L * p) ≤ (u^2 * Nn L) * (4 / Nn L * p) := mul_le_mul_of_nonneg_right c (by positivity)
      _ = 4 * u^2 * p := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) p0
  have f1 := fl 1 false (Or.inl rfl); have f2 := fl 1 true (Or.inl rfl); have f3 := fl (-1) false (Or.inr rfl); have f4 := fl (-1) true (Or.inr rfl)
  have : KW C0 * Real.sqrt u * p = 4 * X + 4 * Real.sqrt u * p := by rw [hX]; unfold KW; ring
  rw [this]; linarith
theorem mode_sum (w : Wd C0 β M g J) {u : ℝ} (hu : 0 < u) (hu2 : u ≤ 1/2) :
    ∑ q ∈ Finset.univ.filter (fun q : Site L => 0 < pinf q ∧ pinf q ≤ u), dG β (Hs L n) (bp (bs L n) q * g) ≤ 4 * KW C0 * Real.sqrt u * dG β (Hs L n) g := by
  classical
  have p0 : 0 ≤ dG β (Hs L n) g := dG_nn _
  have K0 := KW_nn C0
  have L0 : (0:ℝ) < L := Lpos
  have hπ := Real.pi_pos
  have ind : ∀ k : ℕ, ∀ u : ℝ, 0 < u → u ≤ 1/2 → u ≤ 2^k * (Real.pi / L) → ∑ q ∈ Finset.univ.filter (fun q : Site L => 0 < pinf q ∧ pinf q ≤ u), dG β (Hs L n) (bp (bs L n) q * g) ≤ 4 * KW C0 * Real.sqrt u * dG β (Hs L n) g := by
    intro k; induction k with
    | zero =>
      intro u hu hu2 h
      rw [Finset.filter_false_of_mem, Finset.sum_empty]
      · have := Real.sqrt_nonneg u; positivity
      · rintro q _ ⟨h1, h2⟩
        have g := pinf_grid h1
        have : 0 < Real.pi / L := by positivity
        have e : 2 * Real.pi / L = 2 * (Real.pi / L) := by ring
        rw [e] at g; rw [pow_zero, one_mul] at h; linarith
    | succ k ih =>
      intro u hu hu2 h
      have h1 := ih (u/2) (by linarith) (by linarith) (by rw [pow_succ] at h; linarith)
      have h2 := shell_sum w hu hu2
      have e : Finset.univ.filter (fun q : Site L => 0 < pinf q ∧ pinf q ≤ u) = Finset.univ.filter (fun q : Site L => u/2 < pinf q ∧ pinf q ≤ u) ∪ Finset.univ.filter (fun q : Site L => 0 < pinf q ∧ pinf q ≤ u/2) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, b⟩; rcases lt_or_ge (u/2) (pinf q) with c | c
          · exact Or.inl ⟨c, b⟩
          · exact Or.inr ⟨a, c⟩
        · rintro (⟨a, b⟩ | ⟨a, b⟩)
          · exact ⟨by linarith, b⟩
          · exact ⟨a, by linarith⟩
      rw [e, Finset.sum_union]
      swap
      · rw [Finset.disjoint_filter]; rintro q _ ⟨a, _⟩ ⟨_, b⟩; linarith
      have s : Real.sqrt (u/2) ≤ 3/4 * Real.sqrt u := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hu.le]; linarith
      have s2 := mul_le_mul_of_nonneg_left s (show 0 ≤ 4 * KW C0 * dG β (Hs L n) g by positivity)
      linarith
  obtain ⟨k, hn⟩ := pow_unbounded_of_one_lt (u / (Real.pi / L)) (show (1:ℝ) < 2 by norm_num)
  exact ind k u hu hu2 (by rw [div_lt_iff₀ (by positivity)] at hn; exact hn.le)
end W
end FH.HX.Pe
#print axioms FH.HX.Pe.wedge_core
#print axioms FH.HX.Pe.mode_sum
