/-
FH.E_Conv: proofs of Lemma E.1 (`E_1_holds`) and Lemma E.4 (`E_4_holds`).
-/
import FH.E_Stmt1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE

/-! ## Algebra of `dot`, `sq`, `nE` -/
theorem sq_nn (v : V) : 0 ≤ sq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem nE_nn (v : V) : 0 ≤ nE v := Real.sqrt_nonneg _
theorem nE_sq (v : V) : nE v ^ 2 = sq v := Real.sq_sqrt (sq_nn v)
theorem sq_zero' : sq (0 : V) = 0 := by simp [sq]
theorem nE_zero : nE (0 : V) = 0 := by simp [nE, sq_zero']
theorem sq_smul (t : ℝ) (v : V) : sq (t • v) = t ^ 2 * sq v := by simp [sq, mul_pow, Finset.mul_sum]
theorem dot_smul (t : ℝ) (v w : V) : dot v (t • w) = t * dot v w := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem dot_add (v w z : V) : dot v (w + z) = dot v w + dot v z := by simp [dot, mul_add, Finset.sum_add_distrib]
theorem dot_sub (v w z : V) : dot v (w - z) = dot v w - dot v z := by simp [dot, mul_sub, Finset.sum_sub_distrib]
theorem dot_add_left (v w z : V) : dot (v + w) z = dot v z + dot w z := by simp [dot, add_mul, Finset.sum_add_distrib]
theorem dot_smul_left (t : ℝ) (v w : V) : dot (t • v) w = t * dot v w := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem dot_zero (v : V) : dot v 0 = 0 := by simp [dot]
theorem dot_self (v : V) : dot v v = sq v := by simp [dot, sq, pow_two]
theorem dot_le (v w : V) : dot v w ≤ nE v * nE w := by
  have h : dot v w ^ 2 ≤ sq v * sq w := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [← nE_sq, ← nE_sq, ← mul_pow] at h
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq h (mul_nonneg (nE_nn _) (nE_nn _)))
theorem sq_eq_zero' {v : V} (h : nE v ≤ 0) : v = 0 := by
  have h0 : sq v = 0 := by rw [← nE_sq, le_antisymm h (nE_nn v)]; ring
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))).1 h0 i (Finset.mem_univ i)
  simpa using this
theorem nE_smul (t : ℝ) (v : V) : nE (t • v) = |t| * nE v := by
  unfold nE; rw [sq_smul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
theorem nE_add (v w : V) : nE (v + w) ≤ nE v + nE w := by
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (nE_nn _) (nE_nn _), ?_⟩
  have h1 : sq (v + w) = sq v + 2 * dot v w + sq w := by
    simp only [sq, dot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have := dot_le v w
  have h2 := nE_sq v; have h3 := nE_sq w
  rw [h1]; nlinarith
theorem nE_single (i : Fin 3) (s : ℝ) : nE (Pi.single i s) = |s| := by
  have : sq (Pi.single i s) = s ^ 2 := by
    unfold sq; rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  rw [nE, this, Real.sqrt_sq_eq_abs]
theorem dot_single (i : Fin 3) (s : ℝ) (v : V) : dot (Pi.single i s) v = s * v i := by
  unfold dot; rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

/-! ## E.1 -/
section
variable {F : V → ℝ} {c C : ℝ} (h : E1 F c C)
include h
theorem E1.F0 : F 0 = 0 := by
  have h1 := h.lo 0; have h2 := h.hi 0; rw [sq_zero'] at h1 h2; linarith
theorem E1.cC : c ≤ C := by
  have h1 := h.lo (Pi.single 0 1); have h2 := h.hi (Pi.single 0 1)
  have h3 : sq (Pi.single (0 : Fin 3) (1 : ℝ)) = 1 := by rw [← nE_sq, nE_single]; norm_num
  rw [h3] at h1 h2; linarith
theorem E1.Cpos : 0 < C := h.pos.trans_le h.cC
theorem conj_term (J z : V) : dot J z - F z ≤ sq J / (4 * c) := by
  have hc := h.pos
  have h1 : 0 ≤ ∑ i, (J i - 2 * c * z i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ∑ i, (J i - 2 * c * z i) ^ 2 = sq J - 4 * c * dot J z + 4 * c ^ 2 * sq z := by
    simp only [sq, dot, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h3 := h.lo z
  rw [le_div_iff₀ (by positivity)]
  nlinarith
/-- `q*` is finite -/
theorem conj_bdd (J : V) : BddAbove (Set.range fun z => dot J z - F z) := ⟨sq J / (4 * c), by rintro _ ⟨z, rfl⟩; exact conj_term h J z⟩
theorem le_conj (J z : V) : dot J z - F z ≤ conj F J := le_ciSup (conj_bdd h J) z
theorem conj_hi (J : V) : conj F J ≤ sq J / (4 * c) := ciSup_le fun z => conj_term h J z
theorem conj_lo (J : V) : sq J / (4 * C) ≤ conj F J := by
  have hC := h.Cpos
  refine le_trans ?_ (le_conj h J ((1 / (2 * C)) • J))
  have h1 := h.hi ((1 / (2 * C)) • J)
  rw [sq_smul] at h1
  rw [dot_smul, dot_self]
  have : sq J / (4 * C) = 1 / (2 * C) * sq J - C * ((1 / (2 * C)) ^ 2 * sq J) := by field_simp; ring
  linarith
theorem conj_convex : ConvexOn ℝ Set.univ (conj F) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ciSup_le fun z => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (le_conj h x z) hs
  have h2 := mul_le_mul_of_nonneg_left (le_conj h y z) ht
  rw [dot_add_left, dot_smul_left, dot_smul_left]
  have : F z = s * F z + t * F z := by rw [← add_mul, hst, one_mul]
  simp only [smul_eq_mul]
  linarith
/-- (E1) for `q*` -/
theorem E1_conj : E1 (conj F) (1 / (4 * C)) (1 / (4 * c)) :=
  ⟨by have := h.Cpos; positivity, conj_convex h, fun J => by have := conj_lo h J; rwa [div_mul_eq_mul_div, one_mul],
    fun J => by have := conj_hi h J; rwa [div_mul_eq_mul_div, one_mul]⟩
theorem fenchel {p ξ : V} (hs : Sub F p ξ) : dot ξ p - F p = conj F ξ := by
  refine le_antisymm (le_conj h ξ p) (ciSup_le fun z => ?_)
  have := hs z; rw [dot_sub] at this; linarith
theorem sub_bounds {p ξ : V} (hs : Sub F p ξ) : F p ≤ dot ξ p ∧ c * nE p ≤ nE ξ ∧ nE ξ ≤ 4 * C * nE p := by
  have hC := h.Cpos
  have h0 : F p ≤ dot ξ p := by have := hs 0; rw [h.F0, dot_sub, dot_zero] at this; linarith
  have h1 := conj_lo h ξ; rw [← fenchel h hs] at h1
  have h2 := h.lo p
  have h3 := dot_le ξ p
  have hp := nE_nn p; have hx := nE_nn ξ
  rw [← nE_sq] at h1 h2
  refine ⟨h0, ?_, ?_⟩
  · rcases hp.eq_or_lt with h4 | h4
    · rw [← h4]; simpa using hx
    · have : c * nE p * nE p ≤ nE ξ * nE p := by nlinarith
      exact le_of_mul_le_mul_right this h4
  · rcases hx.eq_or_lt with h4 | h4
    · rw [← h4]; positivity
    · have h5 : nE ξ ^ 2 / (4 * C) ≤ nE ξ * nE p := by nlinarith [h.pos, sq_nonneg (nE p)]
      rw [div_le_iff₀ (by positivity)] at h5
      have : nE ξ * nE ξ ≤ (4 * C * nE p) * nE ξ := by nlinarith
      exact le_of_mul_le_mul_right this h4
/-- item 4, proved without the existence of subgradients: the segment is prolonged beyond `p` by the length `max(|p|,|p'|)` -/
theorem lip_one (p p' : V) : F p - F p' ≤ 4 * C * max (nE p) (nE p') * nE (p - p') := by
  have hC := h.Cpos
  set m := max (nE p) (nE p') with hm
  set r := nE (p - p') with hr
  have hr0 : 0 ≤ r := nE_nn _
  have hm0 : 0 ≤ m := (nE_nn p).trans (le_max_left _ _)
  rcases hr0.eq_or_lt with h0 | h0
  · have : p - p' = 0 := sq_eq_zero' (by rw [← hr, ← h0])
    rw [sub_eq_zero.1 this, ← h0]; simp
  · have hm1 : 0 < m := by
      by_contra hcon
      have h1 : nE p ≤ 0 := (le_max_left _ _).trans (not_lt.1 hcon)
      have h2 : nE p' ≤ 0 := (le_max_right _ _).trans (not_lt.1 hcon)
      rw [hr, sq_eq_zero' h1, sq_eq_zero' h2] at h0; simp [nE_zero] at h0
    set y : V := p + (m / r) • (p - p') with hy
    have hy1 : nE y ≤ 2 * m := by
      refine (nE_add _ _).trans ?_
      rw [nE_smul, abs_of_pos (div_pos hm1 h0), ← hr, div_mul_cancel₀ _ h0.ne']
      linarith [le_max_left (nE p) (nE p')]
    have hs : 0 < r + m := by linarith
    have hc := h.conv.2 (Set.mem_univ p') (Set.mem_univ y) (by positivity : (0:ℝ) ≤ m / (r + m)) (by positivity : (0:ℝ) ≤ r / (r + m))
      (by field_simp; ring)
    have e1 : (m / (r + m)) • p' + (r / (r + m)) • y = p := by
      funext i
      simp only [hy, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp; ring
    rw [e1] at hc
    simp only [smul_eq_mul] at hc
    have h1 : F y ≤ C * (4 * m ^ 2) := by
      refine (h.hi y).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      rw [← nE_sq]; nlinarith [nE_nn y]
    have h2 : 0 ≤ F p' := (mul_nonneg h.pos.le (sq_nn _)).trans (h.lo p')
    have h3 : F p - F p' ≤ r / (r + m) * (C * (4 * m ^ 2)) := by
      have h4 : m / (r + m) * F p' ≤ F p' := by
        have : m / (r + m) ≤ 1 := by rw [div_le_one hs]; linarith
        nlinarith
      have h5 : r / (r + m) * F y ≤ r / (r + m) * (C * (4 * m ^ 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    refine h3.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]
    have : 0 ≤ C * m * r * r := by positivity
    nlinarith
theorem lip_two (p p' : V) : |F p - F p'| ≤ 4 * C * max (nE p) (nE p') * nE (p - p') := by
  refine abs_sub_le_iff.2 ⟨lip_one h p p', ?_⟩
  have := lip_one h p' p
  have e : nE (p' - p) = nE (p - p') := by
    have : p' - p = (-1 : ℝ) • (p - p') := by simp
    rw [this, nE_smul]; norm_num
  rwa [max_comm, e] at this
end

/-- **Lemma E.1 holds.** -/
theorem E_1_holds : E_1 := by
  intro F c C h
  have hC := h.Cpos
  refine ⟨fun J => ⟨conj_lo h J, conj_hi h J⟩, fun p ξ hs => ?_, fun ξ => ⟨fun hs => ?_, ?_⟩, lip_two h, fun J p => ?_, E1_conj h⟩
  · obtain ⟨h1, h2, h3⟩ := sub_bounds h hs
    exact ⟨⟨h1, h.lo p⟩, fenchel h hs, conj_lo h ξ, h2, h3⟩
  · have := (sub_bounds h hs).2.2; rw [nE_zero, mul_zero] at this; exact sq_eq_zero' this
  · rintro rfl z
    have : dot 0 (z - 0) = 0 := by simp [dot]
    rw [this, h.F0, add_zero]; exact (mul_nonneg h.pos.le (sq_nn _)).trans (h.lo z)
  · have h1 := le_conj h J p
    have h2 := conj_lo h J
    have h3 := dot_le J p
    have h4 : 0 ≤ F p := (mul_nonneg h.pos.le (sq_nn _)).trans (h.lo p)
    refine ⟨by linarith, ?_⟩
    rw [← nE_sq] at h2 ⊢; rw [← nE_sq p]
    rw [div_le_iff₀ (by positivity)] at h2
    nlinarith [sq_nonneg (nE J - 4 * C * nE p)]

/-! ## E.4 -/
theorem rem_bdd {q : V → ℝ} {cq Cq : ℝ} (h : E1 q cq Cq) (b v : V) (s : ℝ) :
    BddAbove (Set.range fun x : {h : V // nE h ≤ s} => (q (b + x) - q b - dot v x)) := by
  refine ⟨Cq * (nE b + s) ^ 2 - q b + nE v * s, ?_⟩
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  have h1 := h.hi (b + x)
  have h2 : nE (b + x) ≤ nE b + s := (nE_add _ _).trans (by linarith)
  have h3 : sq (b + x) ≤ (nE b + s) ^ 2 := by rw [← nE_sq]; exact pow_le_pow_left₀ (nE_nn _) h2 2
  have h4 : -dot v x ≤ nE v * nE x := by
    have := dot_le v ((-1 : ℝ) • x); rw [dot_smul, nE_smul] at this; norm_num at this; linarith
  have h5 := mul_le_mul_of_nonneg_left hx (nE_nn v)
  have h6 := mul_le_mul_of_nonneg_left h3 h.Cpos.le
  simp only
  linarith

theorem exp_line (t L : ℝ) : t ≤ L - 1 + Real.exp (-L) * Real.exp t := by
  rw [← Real.exp_add]; have := Real.add_one_le_exp (-L + t); linarith

/-- the estimate for one coordinate -/
theorem coord_bound {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : Measurable W) {T s K : ℝ}
    (hT : 0 < T) (hs : 0 < s) (hK : 1 ≤ Real.log 2 + T * K)
    (hp : ∫⁻ x, er (Real.exp (T * (s * W x))) ∂P ≤ er (Real.exp (T * K))) (hm : ∫⁻ x, er (Real.exp (T * (-s * W x))) ∂P ≤ er (Real.exp (T * K))) :
    ∫⁻ x, er |W x| ∂P ≤ er (Real.log 2 / (T * s) + K / s) := by
  set L := Real.log 2 + T * K with hL
  have hTs : 0 < T * s := mul_pos hT hs
  have key : ∀ x, er |W x| ≤ er ((L - 1) / (T * s)) + er (Real.exp (-L) / (T * s)) * (er (Real.exp (T * (s * W x))) + er (Real.exp (T * (-s * W x)))) := by
    intro x
    unfold er
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (div_nonneg (by linarith) hTs.le) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := exp_line (T * s * |W x|) L
    have h2 : Real.exp (T * s * |W x|) ≤ Real.exp (T * (s * W x)) + Real.exp (T * (-s * W x)) := by
      rcases abs_cases (W x) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · rw [show T * s * W x = T * (s * W x) by ring]; linarith [Real.exp_pos (T * (-s * W x))]
      · rw [show T * s * -W x = T * (-s * W x) by ring]; linarith [Real.exp_pos (T * (s * W x))]
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-L)).le
    rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hTs]
    linarith
  refine (lintegral_mono key).trans ?_
  have m1 : Measurable fun x => er (Real.exp (T * (s * W x))) := by unfold er; fun_prop
  have m2 : Measurable fun x => er (Real.exp (T * (-s * W x))) := by unfold er; fun_prop
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ (m1.add m2), lintegral_add_left m1]
  refine (add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add hp hm))).trans ?_
  unfold er
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (div_nonneg (by linarith) hTs.le) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h4 : Real.exp (-L) * (Real.exp (T * K) + Real.exp (T * K)) = 1 := by
    rw [hL, neg_add, Real.exp_add, Real.exp_neg, Real.exp_log two_pos, Real.exp_neg]; field_simp; ring
  rw [div_mul_eq_mul_div, h4, hL]; field_simp; ring

/-- **Lemma E.4 holds.** -/
theorem E_4_holds : E_4 := by
  intro q cq Cq hq b v _ h₀ ε hh₀ Ω mΩ P hP Vn T hV hT hyp s hs hsh δ hδ
  have hε : 0 ≤ ε := by
    by_contra hcon
    push_neg at hcon
    have h1 := hyp 0 (by rw [nE_zero]; exact hh₀.le) (-ε / 2) (by linarith)
    obtain ⟨n, hn, hTn⟩ := (h1.and (hT.eventually_gt_atTop 0)).exists
    have h2 : ∀ x, dot 0 (Vn n x) = 0 := fun x => by simp [dot]
    simp only [h2, mul_zero, Real.exp_zero, lintegral_const, measure_univ, mul_one, add_zero] at hn
    have h3 := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 hn
    rw [← Real.exp_zero, Real.exp_le_exp] at h3
    nlinarith
  set r := rem q b v s with hr
  have hrle : ∀ h : V, nE h ≤ s → q (b + h) - q b - dot v h ≤ r := fun h hh => le_ciSup (rem_bdd hq b v s) ⟨h, hh⟩
  have hr0 : 0 ≤ r := by have := hrle 0 (by rw [nE_zero]; exact hs.le); simpa [dot_zero] using this
  set d := δ * s / 6 with hd
  have hd0 : 0 < d := by positivity
  have hpm : ∀ (i : Fin 3) (z : ℝ), |z| = s → ∀ᶠ n in atTop,
      ∫⁻ x, er (Real.exp (T n * (z * (Vn n x - v) i))) ∂P n ≤ er (Real.exp (T n * (ε + r + d))) := by
    intro i z hz
    have hn : nE (Pi.single i z) = s := by rw [nE_single, hz]
    filter_upwards [hyp (Pi.single i z) (hn.trans_le hsh) d hd0, hT.eventually_gt_atTop 0] with n h1 hTn
    have e1 : ∀ x, er (Real.exp (T n * (z * (Vn n x - v) i))) = er (Real.exp (-(T n * (z * v i)))) * er (Real.exp (T n * dot (Pi.single i z) (Vn n x))) := by
      intro x; unfold er; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, dot_single]; congr 2; simp only [Pi.sub_apply]; ring
    have m1 : Measurable fun x => er (Real.exp (T n * dot (Pi.single i z) (Vn n x))) := by
      have := hV n; simp only [dot_single]; unfold er; fun_prop
    simp only [e1]
    rw [lintegral_const_mul _ m1]
    refine (mul_le_mul' le_rfl h1).trans ?_
    unfold er
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h2 := hrle _ hn.le
    have h3 : dot v (Pi.single i z) = z * v i := by
      rw [show dot v (Pi.single i z) = dot (Pi.single i z) v from Finset.sum_congr rfl fun _ _ => mul_comm _ _, dot_single]
    rw [h3] at h2
    nlinarith
  have hall : ∀ᶠ n in atTop, ∀ i : Fin 3, ∫⁻ x, er |(Vn n x - v) i| ∂P n ≤ er (Real.log 2 / (T n * s) + (ε + r + d) / s) := by
    rw [eventually_all]
    intro i
    filter_upwards [hpm i s (abs_of_pos hs), hpm i (-s) (by rw [abs_neg, abs_of_pos hs]), hT.eventually_gt_atTop 0,
      hT.eventually_ge_atTop (1 / d)] with n h1 h2 h3 h4
    have hm : Measurable fun x => (Vn n x - v) i := by have := hV n; fun_prop
    refine coord_bound (P n) hm h3 hs ?_ h1 h2
    have : 1 ≤ T n * d := by rwa [div_le_iff₀ hd0] at h4
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), mul_nonneg h3.le (add_nonneg hε hr0)]
  filter_upwards [hall, hT.eventually_gt_atTop 0, hT.eventually_ge_atTop (6 * Real.log 2 / (δ * s))] with n h1 h2 h3
  have h4 : ∀ x, er (nE (Vn n x - v)) ≤ ∑ i, er |(Vn n x - v) i| := by
    intro x
    unfold er
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩)
    simp only [sq, Fin.sum_univ_three]
    nlinarith [sq_abs ((Vn n x - v) 0), sq_abs ((Vn n x - v) 1), sq_abs ((Vn n x - v) 2), abs_nonneg ((Vn n x - v) 0), abs_nonneg ((Vn n x - v) 1),
      abs_nonneg ((Vn n x - v) 2), mul_nonneg (abs_nonneg ((Vn n x - v) 0)) (abs_nonneg ((Vn n x - v) 1)),
      mul_nonneg (abs_nonneg ((Vn n x - v) 0)) (abs_nonneg ((Vn n x - v) 2)), mul_nonneg (abs_nonneg ((Vn n x - v) 1)) (abs_nonneg ((Vn n x - v) 2))]
  refine (lintegral_mono h4).trans ?_
  have hm : ∀ i ∈ (Finset.univ : Finset (Fin 3)), Measurable fun x => er |(Vn n x - v) i| := by intro i _; have := hV n; unfold er; fun_prop
  rw [lintegral_finset_sum _ hm]
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h5 : ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  unfold er
  rw [h5, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 : Real.log 2 / (T n * s) ≤ δ / 6 := by
    rw [div_le_iff₀ (by positivity)] at h3 ⊢; linarith
  have h7 : (ε + r + d) / s = (ε + r) / s + δ / 6 := by rw [hd]; field_simp
  rw [h7]; linarith

#print axioms E_1_holds
#print axioms E_4_holds
end FHE
