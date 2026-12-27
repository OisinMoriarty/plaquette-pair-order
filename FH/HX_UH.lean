/-
FH.HX_UH: the pure model at slope `μ`, used for the small sides of Theorem G.5: Lemma H.18 without failures at every slope `|μ| ≤ 1` (`H18pm`), the pressure as a sum of
exponentials (`cum_up`), and the two-sided quadratic bound of `-e_X` around every small slope (`eX_two`).
-/
import FH.HX_UG
import FH.HX_TZD
import FH.HX_H18p

open Matrix Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.U
open FH.HI FH.HR FH.HX FH.HX.Pm FH.P

/-! ## Lemma H.18 for the pure model at a slope -/
section W
variable {D : Local} (hD : D.Good) {L : ℕ} [NeZero L]
include hD
lemma itw_Q : Itw D (Qop L) (nS L) := by
  rw [Qop_sum]; unfold nS; refine Itw.sum _ fun x => fun w => ?_
  have e1 : (nF x : FOp L) = emb x (diagonal fun s : Loc => ((((nup s : ℝ) + ndn s) / 2 - 1 : ℝ) : ℂ)) := by rw [← qq_nF]; rfl
  have e2 : (bS L x)ᴴ * bS L x = emb x fun a b => if a = true ∧ b = true then (1:ℂ) else 0 := by
    unfold bS; rw [emb_star, emb_mul]; congr 1; ext s s'; rw [mul_apply]; cases s <;> cases s' <;> simp [conjTranspose_apply]
  rw [e1, e2]; unfold emb; refine lft_int (fun y b t => ?_) w
  by_cases h : y = x
  · simp only [h, if_true]
    rw [Finset.sum_eq_single t (fun a _ ha => by rw [diagonal_apply_ne _ ha.symm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h), diagonal_apply_eq]
    cases b
    · simp only [Bool.false_eq_true, and_false, if_false, mul_zero, Finset.sum_const_zero]
      by_cases z : D.v2 t = 0
      · simp [vv, z]
      · have a := hD.two t z; rw [a.1, a.2]; norm_num
    · rw [Finset.sum_eq_single true (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_univ _) h)]
      by_cases z : D.v4 t = 0
      · simp [vv, z]
      · have a := hD.four t z; rw [a.1, a.2]; norm_num
  · simp only [h, if_false, one_apply]
    rw [Finset.sum_eq_single t, Finset.sum_eq_single b]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
end W

section M
variable {D : Local} (hD : D.Good)
include hD
lemma dblQ (C0 : ℝ) {𝒢 : Set (ℝ → ℝ)} (hf : 𝒢.Finite) (hs : ∀ g ∈ 𝒢, SmoothCpt g) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (_ : NeZero L) (μ : ℝ), |μ| ≤ 1 → ∀ (U U' : FOp L), (∃ i ≤ m, InN D C0 𝒢 i U) → (∃ i ≤ m, InN D C0 𝒢 i U') →
    opN (brk U (brk (Exch D.bF - (μ:ℂ) • Qop L) U')) ≤ C / Nn L := by
  obtain ⟨C1, c1, h1⟩ := dblE hD C0 hf hs m
  obtain ⟨C, c, hd⟩ := dblN hD C0 hf hs m
  refine ⟨C1 + 3 * C, by positivity, fun L nz μ hμ U U' hU hU' => ?_⟩
  have hN := Nn_pos (L := L)
  have loc : ∀ x : HI.Site L, Loc' {x} (nF x : FOp L) := fun x y hy O hO => by
    rw [← qq_nF]; unfold qq; exact emb_comm (fun h => hy (by rw [h]; exact Finset.mem_singleton_self _)) _ _
  have q : opN (brk U (brk (Qop L) U')) ≤ 3 * C / Nn L := by
    rw [Qop_sum, brk_suml, brk_sumr]
    refine (opN_sum _ _).trans ((Finset.sum_le_card_nsmul _ _ (C * (Nn L)⁻¹^2 * 3) fun x _ => ?_).trans (le_of_eq ?_))
    · refine (hd L nz U U' hU hU' {x} _ (loc x) (Finset.singleton_nonempty x)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [Finset.card_singleton, ← qq_nF]; have := qqg_le hD (S := HI.Site L) x; norm_num; exact this
    · rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, ZMod.card]; push_cast
      rw [show (L:ℝ) * L = Nn L by unfold Nn; ring]; field_simp
  have e : brk U (brk (Exch D.bF - (μ:ℂ) • Qop L) U') = brk U (brk (Exch D.bF) U') + (-(μ:ℂ)) • brk U (brk (Qop L) U') := by
    unfold brk; simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, neg_smul, smul_sub]; abel
  rw [e, add_div]; refine (opN_add _ _).trans (add_le_add (h1 L nz U U' hU hU') ((opN_smul' _ _).trans ?_))
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; exact (mul_le_of_le_one_left (opN_nonneg _) hμ).trans q
set_option maxHeartbeats 1000000 in
/-- **Lemma H.18 without failures at every slope** (the text uses it on small sides in Theorem G.5) -/
theorem H18pm (m0 : ℝ) (hm : 0 < m0) (C1 : ℝ) : ∃ C cm : ℝ, 0 ≤ C ∧ 0 < cm ∧ ∀ L : ℕ, ∀ _ : NeZero L, 4 ≤ L → ∀ μ : ℝ, |μ| ≤ 1 → ∀ (ψ : Vec (Spin L)) (E : ℝ) (k0 : ℤ), ‖ψ‖ = 1 →
    act (Hm L μ) ψ = (E:ℂ) • ψ → (∀ s, ψ s ≠ 0 → (occ s : ℤ) = k0) → m0 ≤ (ev ψ (Pop (bS L))).re →
      ∃ ζ : ℤ → Vec (Spin L), ∀ r : ℤ, |(r:ℝ)| ≤ cm * Nn L → ‖ζ r‖ = 1 ∧ (∀ s, ζ r s ≠ 0 → (occ s : ℤ) = k0 + r) ∧
        (ev (ζ r) (Hm L μ)).re - eX L μ ≤ 2 * (E - eX L μ) + C * (1 + (r:ℝ)^2) / Nn L := by
  obtain ⟨C5, c5, h5⟩ := dblQ hD 1 (𝒢 := {ff m0, ll m0}) (Set.toFinite _) (by rintro g (rfl | rfl); exacts [ff_s hm, ll_s hm]) 2
  refine ⟨(2 / m0 + 6) * C5, m0 / 300, by positivity, by positivity, fun L nz hL4 μ hμ ψ E k0 h1 hE hc hP => ?_⟩
  have hN := Nn_pos (L := L)
  obtain ⟨i1, i2, i3⟩ := InF hD m0 (L := L)
  have iB := itw_B hD (L := L)
  have hK0 : (Exch D.bF : FOp L)ᴴ = Exch D.bF := by
    unfold Exch; rw [conjTranspose_neg, conjTranspose_smul, conjTranspose_sum]
    congr 2
    · norm_num
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose, add_comm]
  have hQ0 : (Qop L)ᴴ = Qop L := by unfold Qop; exact herm_diag _
  have hK : (Exch D.bF - (μ:ℂ) • Qop L : FOp L)ᴴ = Exch D.bF - (μ:ℂ) • Qop L := by rw [conjTranspose_sub, conjTranspose_smul, hK0, hQ0, Complex.star_def, Complex.conj_ofReal]
  have iK : Itw D (Exch D.bF - (μ:ℂ) • Qop L : FOp L) (Hm L μ) := by
    unfold Hm; rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul]; exact (itw_K hD).add ((itw_Q hD).smul _)
  have lE : ∀ w : Vec (Spin L), ev (lft D w) (Exch D.bF - (μ:ℂ) • Qop L) = ev w (Hm L μ) := fun w => by
    unfold Hm; rw [ev_sub', ev_sub', ev_smul, ev_smul, lft_Exch hD, lft_Qop hD]
  have evl : ∀ (T : FOp L) (τ : SOp L), Itw D T τ → ∀ w, ev (lft D w) (Tᴴ * T) = ev w (τᴴ * τ) := fun T τ h w => by
    have a : ev (lft D w) (Tᴴ * T) = ((‖act T (lft D w)‖^2 : ℝ):ℂ) := by unfold ev; rw [act_mul, ← inner_act, conjTranspose_conjTranspose, inner_self_eq_norm_sq_to_K]; norm_cast
    have b : ev w (τᴴ * τ) = ((‖act τ w‖^2 : ℝ):ℂ) := by unfold ev; rw [act_mul, ← inner_act, conjTranspose_conjTranspose, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [a, b, h, lft_norm hD]
  have oB : ∀ s s' : Spin L, bp (bS L) 0 s s' ≠ 0 → (occ s' : ℤ) = occ s + 1 := fun s s' h => by
    unfold bp at h; rw [Matrix.smul_apply, Matrix.sum_apply] at h
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    rw [Matrix.smul_apply] at hx; exact_mod_cast bS_occ (right_ne_zero_of_mul hx)
  have an : ∀ {A : SOp L} {v : Vec (Spin L)} {s : Spin L}, act A v s ≠ 0 → ∃ s', A s s' ≠ 0 ∧ v s' ≠ 0 := fun h => by
    rw [act_apply] at h; obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨t, left_ne_zero_of_mul ht, right_ne_zero_of_mul ht⟩
  have hPs := P_he (bp (bS L) 0)
  have cP : CD (fun s : Spin L => (occ s : ℂ)) ((bp (bS L) 0)ᴴ * bp (bS L) 0) := CD.of_entry fun s s' h => by
    rw [mul_apply] at h; obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := left_ne_zero_of_mul hu; rw [conjTranspose_apply] at h1
    have a := oB _ _ (star_ne_zero.mp h1); have b := oB _ _ (right_ne_zero_of_mul hu)
    have : (occ s : ℤ) = occ s' := by omega
    exact_mod_cast this
  obtain ⟨ζ, hζ⟩ := polLad (pol hD (N1 hL4)) hm (K := (Exch D.bF - (μ:ℂ) • Qop L : FOp L)) (ψ := lft D ψ) (E := E) (g := eX L μ) (k := C5 / Nn L)
    (by rw [lft_norm hD]; exact h1) (by rw [iK, hE, lft_smul]) hK (by rw [evl _ _ iB.1]; exact hP)
    (fun r v => ∃ w, v = lft D w ∧ ∀ s, w s ≠ 0 → (occ s : ℤ) = k0 + r) ⟨ψ, rfl, by simpa using hc⟩
    (fun r v f ⟨w, e, h⟩ => ⟨act (HI.fcal ((bp (bS L) 0)ᴴ * bp (bS L) 0) f) w, by rw [e]; exact (iB.2.mul iB.1).fn (P_he _) hPs f w, fun s hs => by
      obtain ⟨t, h1, h2⟩ := an hs
      have := (cP.fcal f).entry h1
      have : (occ s : ℤ) = occ t := by exact_mod_cast this
      rw [this]; exact h t h2⟩)
    (fun r v ⟨w, e, h⟩ => ⟨act (bp (bS L) 0) w, by rw [e]; exact iB.1 w, fun s hs => by obtain ⟨t, h1, h2⟩ := an hs; have := oB _ _ h1; have := h t h2; omega⟩)
    (fun r v ⟨w, e, h⟩ => ⟨act (bp (bS L) 0)ᴴ w, by rw [e]; exact iB.2 w, fun s hs => by
      obtain ⟨t, h1, h2⟩ := an hs; rw [conjTranspose_apply] at h1; have := oB _ _ (star_ne_zero.mp h1); have := h t h2; omega⟩)
    (fun r v z ⟨w, e, h⟩ => ⟨z • w, by rw [e, lft_smul], fun s hs => h s (right_ne_zero_of_mul (by simpa using hs))⟩)
    (ι := Empty) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    (fun r v hv ⟨w, e, _⟩ => by rw [e, lE]; exact gs_le _ _ (by rw [← lft_norm hD, ← e]; exact hv))
    (fun r v hv _ _ => by
      have b := fun A : FOp L => ex_norm_le (vst_state hv) A
      simp only [ex_vstv] at b
      exact ⟨(b _).trans (h5 L nz μ hμ _ _ i1 i1), (b _).trans (h5 L nz μ hμ _ _ i3 i2)⟩)
  have ch : ∀ r : ℤ, ∃ w : Vec (Spin L), |(r:ℝ)| ≤ m0 / 300 * Nn L → ζ r = lft D w ∧ ∀ s, w s ≠ 0 → (occ s : ℤ) = k0 + r := fun r => by
    by_cases h : |(r:ℝ)| ≤ m0 / 300 * Nn L
    · obtain ⟨-, ⟨w, a, b⟩, -⟩ := hζ r (by rw [div_inv_eq_mul]; exact h); exact ⟨w, fun _ => ⟨a, b⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose w hw using ch
  refine ⟨w, fun r hr => ?_⟩
  obtain ⟨z1, -, z3⟩ := hζ r (by rw [div_inv_eq_mul]; exact hr)
  obtain ⟨a, b⟩ := hw r hr
  rw [a] at z1 z3
  rw [lft_norm hD] at z1; rw [lE] at z3
  refine ⟨z1, b, z3.trans (le_of_eq ?_)⟩
  field_simp
end M

/-! ## sums of exponentials -/
section cum
variable {ι : Type} [Fintype ι]
/-- second-order bound of the logarithm of a sum of exponentials -/
theorem cum_up {w o : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hp : 0 < ∑ i, w i) {K V : ℝ} (hV : 0 ≤ V)
    (h : ∀ v, |v| ≤ V → (∑ i, w i * Real.exp (v * o i) * o i^2) * (∑ i, w i * Real.exp (v * o i)) - (∑ i, w i * Real.exp (v * o i) * o i)^2 ≤ K * (∑ i, w i * Real.exp (v * o i))^2) :
    ∀ v, |v| ≤ V → Real.log (∑ i, w i * Real.exp (v * o i)) ≤ Real.log (∑ i, w i) + v * ((∑ i, w i * o i) / ∑ i, w i) + K * v^2 / 2 := by
  set F0 : ℝ → ℝ := fun v => ∑ i, w i * Real.exp (v * o i) with hF0
  set F1 : ℝ → ℝ := fun v => ∑ i, w i * Real.exp (v * o i) * o i with hF1
  set F2 : ℝ → ℝ := fun v => ∑ i, w i * Real.exp (v * o i) * o i^2 with hF2
  have pos : ∀ v, 0 < F0 v := fun v => by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le) ⟨i, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (hw i) (Ne.symm hi)) (Real.exp_pos _)⟩
  have de : ∀ (i : ι) (v : ℝ), HasDerivAt (fun v => Real.exp (v * o i)) (Real.exp (v * o i) * o i) v := fun i v => by
    simpa using ((hasDerivAt_id v).mul_const (o i)).exp
  have d0 : ∀ v, HasDerivAt F0 (F1 v) v := fun v => by
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (de i v).const_mul (w i)).congr_deriv (Finset.sum_congr rfl fun i _ => by ring)
  have d1 : ∀ v, HasDerivAt F1 (F2 v) v := fun v => by
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ((de i v).const_mul (w i)).mul_const (o i)).congr_deriv (Finset.sum_congr rfl fun i _ => by ring)
  set m := F1 0 / F0 0 with hm
  let G1 : ℝ → ℝ := fun v => F1 v / F0 v - m - K * v
  let G : ℝ → ℝ := fun v => Real.log (F0 v) - Real.log (F0 0) - v * m - K * v^2 / 2
  have dG1 : ∀ v, HasDerivAt G1 ((F2 v * F0 v - F1 v * F1 v) / F0 v^2 - K) v := fun v => by
    have a := ((d1 v).div (d0 v) (pos v).ne').sub_const m
    have b := (hasDerivAt_id v).const_mul K
    refine (a.sub b).congr_deriv (by simp)
  have dG : ∀ v, HasDerivAt G (G1 v) v := fun v => by
    have a := ((d0 v).log (pos v).ne').sub_const (Real.log (F0 0))
    have b := (hasDerivAt_id v).mul_const m
    have c := (((hasDerivAt_id v).pow 2).const_mul K).div_const 2
    refine ((a.sub b).sub c).congr_deriv ?_
    show _ = F1 v / F0 v - m - K * v; simp; ring
  have an : AntitoneOn G1 (Set.Icc (-V) V) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun v _ => (dG1 v).continuousAt.continuousWithinAt) (fun v _ => (dG1 v).differentiableAt.differentiableWithinAt) fun v hv => ?_
    rw [interior_Icc] at hv
    rw [(dG1 v).deriv, sub_nonpos, div_le_iff₀ (by have := pos v; positivity)]
    have := h v (abs_le.mpr ⟨hv.1.le, hv.2.le⟩); rw [← pow_two]; exact this
  have z1 : G1 0 = 0 := by show F1 0 / F0 0 - m - K * 0 = 0; rw [← hm]; ring
  have z : G 0 = 0 := by show Real.log (F0 0) - Real.log (F0 0) - 0 * m - K * 0^2/2 = 0; ring
  have fin : ∀ v, |v| ≤ V → G v ≤ 0 := fun v hv => by
    obtain ⟨v1, v2⟩ := abs_le.mp hv
    rcases le_total 0 v with p | p
    · have : AntitoneOn G (Set.Icc 0 v) := antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun v _ => (dG v).continuousAt.continuousWithinAt) (fun v _ => (dG v).differentiableAt.differentiableWithinAt) fun x hx => by
        rw [interior_Icc] at hx; rw [(dG x).deriv, ← z1]; exact an ⟨by linarith, hV⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx.1.le
      have := this (Set.left_mem_Icc.mpr p) (Set.right_mem_Icc.mpr p) p; rwa [z] at this
    · have : MonotoneOn G (Set.Icc v 0) := monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun v _ => (dG v).continuousAt.continuousWithinAt) (fun v _ => (dG v).differentiableAt.differentiableWithinAt) fun x hx => by
        rw [interior_Icc] at hx; rw [(dG x).deriv, ← z1]; exact an ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith, hV⟩ hx.2.le
      have := this (Set.left_mem_Icc.mpr p) (Set.right_mem_Icc.mpr p) p; rwa [z] at this
  intro v hv
  have a := fin v hv
  have e0 : F0 0 = ∑ i, w i := Finset.sum_congr rfl fun i _ => by simp
  have e1 : F1 0 = ∑ i, w i * o i := Finset.sum_congr rfl fun i _ => by simp
  have : G v = Real.log (F0 v) - Real.log (∑ i, w i) - v * ((∑ i, w i * o i) / ∑ i, w i) - K * v^2 / 2 := by show Real.log (F0 v) - Real.log (F0 0) - v * m - K * v^2/2 = _; rw [hm, e0, e1]
  rw [this] at a; show Real.log (F0 v) ≤ _; linarith
end cum

/-! ## traces with a commuting diagonal field -/
section dg
variable {n : Type} [Fintype n] [DecidableEq n]
lemma E_diag (d : n → ℝ) : E (diagonal fun i => (d i : ℂ)) = diagonal fun i => ((Real.exp (d i) : ℝ) : ℂ) := by
  have p : ∀ k : ℕ, (diagonal fun i => (d i : ℂ) : Matrix n n ℂ)^k = diagonal fun i => (d i : ℂ)^k := fun k => by
    rw [diagonal_pow]; rfl
  ext i j; refine (Pm.E_sum _ i j).unique ?_
  by_cases h : i = j
  · subst h; rw [diagonal_apply_eq]
    have := NormedSpace.expSeries_div_hasSum_exp ℂ (d i : ℂ)
    rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp] at this
    convert this using 2 with k; rw [p, diagonal_apply_eq, div_eq_inv_mul]; push_cast; rfl
  · rw [diagonal_apply_ne _ h]; convert hasSum_zero using 2 with k; rw [p, diagonal_apply_ne _ h, mul_zero]
lemma E_dg_nn {A : Matrix n n ℂ} (hA : Herm A) (i : n) : 0 ≤ (E A i i).re := by
  have e : A = (1/2:ℂ) • A + (1/2:ℂ) • A := by rw [← add_smul]; norm_num
  have h : E A = (E ((1/2:ℂ) • A))ᴴ * E ((1/2:ℂ) • A) := by
    nth_rewrite 1 [e]; rw [FH.P.E_add rfl, E_star, conjTranspose_smul, show Aᴴ = A from hA]; congr 3; simp
  rw [h, mul_apply, Complex.re_sum]; refine Finset.sum_nonneg fun k _ => ?_
  rw [conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]; exact Complex.normSq_nonneg _
/-- the trace with a commuting diagonal field is a sum of exponentials -/
lemma tr_dg {A : Matrix n n ℂ} {d : n → ℝ} (h : A * diagonal (fun i => (d i : ℂ)) = diagonal (fun i => (d i : ℂ)) * A) (t : ℝ) (f : n → ℝ) :
    (E (A + (t:ℂ) • diagonal (fun i => (d i : ℂ))) * diagonal fun i => (f i : ℂ)).trace.re = ∑ i, (E A i i).re * Real.exp (t * d i) * f i := by
  have e : (t:ℂ) • diagonal (fun i => (d i : ℂ)) = diagonal fun i => ((t * d i : ℝ) : ℂ) := by ext i j; by_cases h : i = j <;> simp [h]
  rw [FH.P.E_add (by rw [mul_smul_comm, smul_mul_assoc, h]), e, E_diag]; unfold Matrix.trace; rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_diagonal, mul_diagonal, Complex.re_mul_ofReal, Complex.re_mul_ofReal]
end dg

/-! ## the two-sided bound for `e_X` -/
section two
variable {L : ℕ} [NeZero L]
lemma nS_act {ζ : Vec (Spin L)} {k : ℤ} (h2 : ∀ s, ζ s ≠ 0 → (occ s : ℤ) = k) : act (nS L) ζ = ((k:ℝ):ℂ) • ζ := by
  rw [nS_diag]; ext s; rw [act_apply]
  rw [Finset.sum_eq_single s (fun b _ hb => by rw [diagonal_apply_ne _ (Ne.symm hb), zero_mul]) (by simp), diagonal_apply_eq]
  by_cases hz : ζ s = 0
  · simp [hz]
  · have : (occ s : ℝ) = k := by exact_mod_cast h2 s hz
    rw [this]; simp
lemma pf_sum (β μ v : ℝ) (f : Spin L → ℝ) : (HI.gexp β (Hm L (μ + v)) * diagonal fun s => (f s : ℂ)).trace.re = ∑ s, (E ((-β) • Hm L μ) s s).re * Real.exp (v * (β * occ s)) * f s := by
  rw [Pm.gexp_exp (Hm_h _)]
  have e : (-β) • Hm L (μ + v) = (-β) • Hm L μ + ((β * v : ℝ):ℂ) • diagonal (fun s : Spin L => ((occ s : ℝ):ℂ)) := by
    unfold Hm; rw [nS_diag]; ext s t; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul]; push_cast; ring
  have c : (-β) • Hm L μ * diagonal (fun s : Spin L => ((occ s : ℝ):ℂ)) = diagonal (fun s : Spin L => ((occ s : ℝ):ℂ)) * (-β) • Hm L μ := by
    rw [← nS_diag, smul_mul_assoc, mul_smul_comm, (chg0.mp (Hm_chg (L := L) μ)).symm]
  rw [e, tr_dg c]; exact Finset.sum_congr rfl fun s _ => by congr 2; ring_nf
lemma card_S : Real.log (Fintype.card (Spin L)) ≤ Nn L := by
  rw [show Fintype.card (Spin L) = 2 ^ (L * L) by simp [Spin, HI.Site, ZMod.card]]
  push_cast; rw [Real.log_pow]; push_cast
  have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have h : (0:ℝ) ≤ (L:ℝ) * L := by positivity
  unfold Nn; rw [pow_two]; nlinarith
end two
set_option maxHeartbeats 2000000 in
/-- **the pure model at small slopes**: the ground energy is quadratic around each slope, from above and from below -/
theorem eX_two {D : Local} (hD : D.Good) : ∃ μ1 : ℝ, 0 < μ1 ∧ μ1 ≤ 1 ∧ ∃ c > 0, ∃ C > 0, ∃ LX : ℕ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → LX ≤ L → ∀ μ : ℝ, |μ| ≤ μ1 → ∃ k : ℝ, ∀ v : ℝ, |v| ≤ μ1 →
    c * v^2 * Nn L - C ≤ -eX L (μ + v) + eX L μ - k * v ∧ -eX L (μ + v) + eX L μ - k * v ≤ C * v^2 * Nn L + C := by
  obtain ⟨μ1, m1, m2, C, hC, L1, H⟩ := H16p
  obtain ⟨μ3, m3, L3, C3, hC3, H3⟩ := G_3_proof
  obtain ⟨Cl, cm, hCl, hcm, HL⟩ := H18pm hD (mOrd/8) (by unfold mOrd; norm_num) 0
  set c0 := min (cm / 2) (1 / (4 * (Cl + 1))) with hc0
  have cp : 0 < c0 := lt_min (by positivity) (by positivity)
  have c01 : c0 ≤ cm / 2 := min_le_left _ _
  have c02 : c0 * (4 * (Cl + 1)) ≤ 1 := by have := min_le_right (cm/2) (1 / (4 * (Cl + 1))); rw [← hc0, le_div_iff₀ (by positivity)] at this; exact this
  refine ⟨min (min μ1 μ3) 1 / 2, by positivity, by have := min_le_right (min μ1 μ3) 1; linarith, c0 / 2, by positivity, C3 + 1 + (22 + 10 * (C + 1) + 2 * Cl), by positivity, max (max L1 L3) (4 + ⌈1/cm⌉₊), fun L nz hev hL μ hμ => ?_⟩
  have mm1 : min (min μ1 μ3) 1 ≤ μ1 := (min_le_left _ _).trans (min_le_left _ _)
  have mm3 : min (min μ1 μ3) 1 ≤ μ3 := (min_le_left _ _).trans (min_le_right _ _)
  have mm0 : min (min μ1 μ3) 1 ≤ 1 := min_le_right _ _
  set M := min (min μ1 μ3) 1
  have hL4 : 4 ≤ L := by have := (le_max_right _ _).trans hL; omega
  have hN := Nn_pos (L := L)
  have hN1 := N1 hL4
  have Lr : (4:ℝ) ≤ L := by exact_mod_cast hL4
  have nL : (L:ℝ)^2 = Nn L := rfl
  have hNL : (L:ℝ) ≤ Nn L := by rw [← nL]; nlinarith
  have hcN : 1 ≤ cm * Nn L := by
    have h1 : 1 / cm ≤ (⌈1 / cm⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / cm⌉₊ : ℝ) ≤ L := by exact_mod_cast (by have := (le_max_right _ _).trans hL; omega)
    have := (h1.trans h2).trans hNL
    rw [div_le_iff₀ hcm] at this; linarith
  haveI : Nonempty (Spin L) := ⟨fun _ => false⟩
  set β := Nn L with hβ
  set k := (HI.gib β (Hm L μ) (nS L)).re with hk
  refine ⟨k, fun v hv => ?_⟩
  have M0 : 0 < M := by positivity
  have v1 : |v| ≤ 1 := by linarith
  constructor
  · -- ladder
    obtain ⟨hh, -, hvv⟩ := H L nz hev ((le_max_left _ _).trans ((le_max_left _ _).trans hL)) β μ (by linarith) le_rfl
    obtain ⟨ψ, En, y, b1, b2, b3, b4, b5, b6⟩ := h46p (V := C + 1) (by linarith) (show 2 ≤ Nn L by nlinarith) hN (h24_lo hh) (hvv.trans (by linarith))
    rw [← gib_rG] at b4
    obtain ⟨s0, hs0⟩ : ∃ s, ψ s ≠ 0 := by by_contra h; push_neg at h; have : ψ = 0 := by ext s; exact h s
                                          rw [this, norm_zero] at b1; norm_num at b1
    have ys : ∀ s, ψ s ≠ 0 → (occ s : ℝ) = y := fun s hs => by
      have := congrArg (fun w : Vec (Spin L) => w s) b3
      rw [nS_diag] at this; simp only [act_apply, PiLp.smul_apply, smul_eq_mul] at this
      rw [Finset.sum_eq_single s (fun b _ hb => by rw [diagonal_apply_ne _ (Ne.symm hb), zero_mul]) (by simp), diagonal_apply_eq] at this
      exact Complex.ofReal_injective (mul_right_cancel₀ hs this)
    have yk : y = ((occ s0 : ℤ) : ℝ) := by rw [← ys s0 hs0]; push_cast; rfl
    have sup : ∀ s, ψ s ≠ 0 → (occ s : ℤ) = (occ s0 : ℤ) := fun s hs => by have := (ys s hs).trans (ys s0 hs0).symm; exact_mod_cast this
    obtain ⟨ζ, hζ⟩ := HL L nz hL4 μ (by linarith) ψ En _ b1 b2 sup b6
    set r := round (c0 * v * Nn L) with hr
    have ar := abs_sub_round (c0 * v * Nn L); rw [← hr] at ar
    have ar' := abs_le.mp ar
    have rb : |(r:ℝ)| ≤ cm * Nn L := by
      have a1 : |c0 * v * Nn L| ≤ cm / 2 * Nn L := by
        rw [abs_mul, abs_mul, abs_of_pos cp, abs_of_pos hN]; exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right cp.le v1).trans c01) hN.le
      have a2 := abs_le.mp a1
      rw [abs_le]; constructor <;> linarith [ar'.1, ar'.2]
    obtain ⟨z1, z2, z3⟩ := hζ r rb
    have za := nS_act z2
    have zn : ev (ζ r) (nS L) = ((((occ s0 : ℤ) + r : ℤ) : ℝ) : ℂ) := by unfold ev; rw [za, inner_smul_right, inner_self_eq_norm_sq_to_K, z1]; simp
    have low : eX L (μ + v) ≤ (ev (ζ r) (Hm L μ)).re - v * (y + r) := by
      have := gs_le (Hm L (μ + v)) (ζ r) z1
      refine le_trans (show eX L (μ + v) ≤ _ from this) (le_of_eq ?_)
      have : Hm L (μ + v) = Hm L μ - (v:ℂ) • nS L := by unfold Hm; push_cast; rw [add_smul]; abel
      rw [this, ev_sub', ev_smul, zn, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re, yk]; push_cast; ring
    have e10 : En - eX L μ ≤ 10 := by have := b5; rw [mul_div_assoc, div_self hN.ne', mul_one] at this; exact this
    have vk : k * v ≤ v * y + 10 * (C + 1) := by
      have : |v * (y - k)| ≤ 1 * (10 * (C + 1)) := by rw [abs_mul]; exact mul_le_mul v1 b4 (abs_nonneg _) zero_le_one
      have := (abs_le.mp this).1; linarith
    have vr : c0 * v^2 * Nn L - 1 ≤ v * r := by
      have : |v * (c0 * v * Nn L - r)| ≤ 1 * (1/2) := by rw [abs_mul]; exact mul_le_mul v1 ar (abs_nonneg _) zero_le_one
      have := (abs_le.mp this).2; nlinarith
    have r2 : (r:ℝ)^2 ≤ 2 * (c0 * v * Nn L)^2 + 1/2 := by nlinarith [sq_nonneg (c0 * v * Nn L + (r - c0 * v * Nn L) - 2 * (c0 * v * Nn L)), sq_nonneg ((r:ℝ) - 2 * (c0 * v * Nn L))]
    have rr : Cl * (1 + (r:ℝ)^2) / Nn L ≤ c0 / 2 * v^2 * Nn L + 2 * Cl := by
      rw [div_le_iff₀ hN]
      have a1 : Cl * (1 + (r:ℝ)^2) ≤ Cl * (3/2 + 2 * (c0 * v * Nn L)^2) := mul_le_mul_of_nonneg_left (by linarith) hCl
      have a2 : 2 * Cl * c0 ≤ 1/2 := by nlinarith
      have a3 := mul_le_mul_of_nonneg_right a2 (show 0 ≤ c0 * (v * Nn L)^2 by positivity)
      nlinarith [mul_nonneg hCl (sub_nonneg.mpr hN1)]
    have t : v * (y + r) = v * y + v * r := by ring
    rw [t] at low
    linarith
  · -- variance
    have pfe : ∀ v, pf β (Hm L (μ + v)) = ∑ s, (E ((-β) • Hm L μ) s s).re * Real.exp (v * (β * occ s)) := fun v => by
      have := pf_sum β μ v (fun _ : Spin L => 1)
      simp only [mul_one, Complex.ofReal_one, diagonal_one] at this; exact this
    have p0 : 0 < ∑ s, (E ((-β) • Hm L μ) s s).re := by have := pfe 0; simp only [zero_mul, Real.exp_zero, mul_one] at this; rw [← this]; exact pf_pos (Hm_h _) β
    have hA : Herm ((-β) • Hm L μ) := by have := (Hm_h (L := L) μ).rsmul (-β); rwa [show ((-β : ℝ):ℂ) • Hm L μ = (-β) • Hm L μ by ext i j; simp] at this
    have mean : ∀ v (f : Spin L → ℝ), (HI.gib β (Hm L (μ+v)) (diagonal fun s => (f s : ℂ))).re * pf β (Hm L (μ + v)) = ∑ s, (E ((-β) • Hm L μ) s s).re * Real.exp (v * (β * occ s)) * f s := fun v f => by
      have P := pf_pos (Hm_h (L := L) (μ+v)) β
      rw [← pf_sum β μ v f]; unfold HI.gib; rw [Complex.div_ofReal_re, div_mul_cancel₀ _ P.ne']
    have cu := cum_up (w := fun s : Spin L => (E ((-β) • Hm L μ) s s).re) (o := fun s => β * occ s) (fun s => E_dg_nn hA s) p0 (K := β^2 * C3) (V := M/2) (by linarith) (fun v hv => by
      have P := pf_pos (Hm_h (L := L) (μ+v)) β
      have g := (H3 L hev ((le_max_right _ _).trans ((le_max_left _ _).trans hL)) β (μ+v) (by rw [nL]) (by rw [nL]; linarith) ((abs_add_le _ _).trans (by linarith))).1
      have L2 : 2 ≤ L := by omega
      have g' : (HI.gib β (Hm L (μ+v)) (nS L * nS L)).re - (HI.gib β (Hm L (μ+v)) (nS L)).re^2 ≤ C3 := by
        have := g
        rw [show FHG.gib β ((FHG.pureL (FHG.tor L)).K (μ+v) 0 0) _ = _ from gib_ts' L2 β (μ+v) _, show FHG.gib β ((FHG.pureL (FHG.tor L)).K (μ+v) 0 0) (FHG.pureL (FHG.tor L)).Q = _ from gib_ts' L2 β (μ+v) _, ts_mul, ts_Q] at this
        exact this
      have a1 := mean v (fun s => (occ s : ℝ)); have a2 := mean v (fun s => (occ s : ℝ)^2)
      rw [← nS_diag] at a1
      have q : (diagonal fun s : Spin L => (((occ s : ℝ)^2 : ℝ) : ℂ)) = nS L * nS L := by rw [nS_diag, diagonal_mul_diagonal]; congr 1; funext s; push_cast; ring
      rw [q] at a2
      set P0 := pf β (Hm L (μ + v)); set x1 := (HI.gib β (Hm L (μ+v)) (nS L)).re; set x2 := (HI.gib β (Hm L (μ+v)) (nS L * nS L)).re
      rw [← pfe v]
      rw [show ∑ s, (E ((-β) • Hm L μ) s s).re * Real.exp (v * (β * occ s)) * (β * occ s)^2 = β^2 * (x2 * P0) by rw [a2, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring,
        show ∑ s, (E ((-β) • Hm L μ) s s).re * Real.exp (v * (β * occ s)) * (β * occ s) = β * (x1 * P0) by rw [a1, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring]
      have := mul_le_mul_of_nonneg_left g' (show 0 ≤ β^2 * P0^2 by positivity)
      nlinarith) v hv
    have k0 : (∑ s, (E ((-β) • Hm L μ) s s).re * (β * occ s)) / ∑ s, (E ((-β) • Hm L μ) s s).re = β * k := by
      have a := mean 0 (fun s => (occ s : ℝ)); have b := pfe 0
      rw [← nS_diag] at a; simp only [zero_mul, Real.exp_zero, mul_one, add_zero] at a b
      rw [← b, div_eq_iff (pf_pos (Hm_h _) β).ne', hk, mul_assoc, a, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    have b0 := pfe 0; simp only [zero_mul, Real.exp_zero, mul_one, add_zero] at b0
    rw [k0, ← pfe v, ← b0] at cu
    have l1 := (pf_bd (Hm_h (L := L) (μ+v)) hN).1; have l2 := (pf_bd (Hm_h (L := L) μ) hN).2
    have cs := card_S (L := L)
    have g1 : gs (Hm L (μ+v)) = eX L (μ+v) := rfl
    have g2 : gs (Hm L μ) = eX L μ := rfl
    rw [g1] at l1; rw [g2] at l2
    have fin : β * (-eX L (μ + v) + eX L μ - k * v) ≤ β * (1 + C3 * v^2 * β / 2) := by nlinarith
    have := le_of_mul_le_mul_left fin hN
    nlinarith [mul_nonneg (mul_nonneg hC3.le (sq_nonneg v)) hN.le, mul_nonneg (show 0 ≤ 1 + (22 + 10 * (C + 1) + 2 * Cl) by positivity) (mul_nonneg (sq_nonneg v) hN.le)]
end FH.HX.U
#print axioms FH.HX.U.H18pm
#print axioms FH.HX.U.eX_two
