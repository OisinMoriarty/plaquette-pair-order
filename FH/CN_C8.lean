/-
FH.CN_C8: copy of FH.R6_C8 for the corrected condition `LCrS` (FH.CN_Sep: marks separated from the flags) and the class `StartS`. The lower bound in C13 is used only for a realized exterior. No axioms, no `sorry`.
-/
import FH.CN_Sep
import FH.R6_C8
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.R6.CN
open FH.R5
open FH FH.C FH.PB FH.BR FH.B Classical

/-- In the term containing the lower price, retain the radius factor of the field disc.
This lets auxiliary zero-field estimates use a smaller disc without changing any stage. -/
structure ThU (c : Cst) (C₅ R₀ : ℝ) : Prop where
  h1 : 1 ≤ R₀
  h2 : 2 * c.C4 ≤ R₀
  h3 : 2 * |C₅| ≤ R₀
  h4 : c.Ok → 3 * (8 * |C₅| * (Csh c + 1) * c.cs + 16 * c.Cv) ≤ R₀

theorem ThU.ofTh {c : Cst} {C₅ R₀ : ℝ} (h : Th c C₅ R₀) : ThU c C₅ R₀ := by
  refine ⟨h.h1,h.h2,h.h3,fun hc => ?_⟩
  have h0 : 0 ≤ 8 * |C₅| * (Csh c + 1) := by
    have := hc.pos.1; have := hc.pos.2.1; have := hc.v; unfold Csh; positivity
  have hlo := mul_le_of_le_one_right h0 (show c.cs ≤ 1 by linarith [hc.s.2.1,hc.s.2.2])
  linarith [h.h4]

instance {c : Cst} {C₅ R₀ : ℝ} : Coe (Th c C₅ R₀) (ThU c C₅ R₀) where
  coe := ThU.ofTh

theorem gPow_ok' {g : ℝ} {m : ℤ} (h : 0 < g ∨ m = 0) : gPow g m ≠ 0 ∧ gPow g m ≠ ⊤ := by
  unfold gPow; split_ifs with h0
  · simp
  · have hg := h.resolve_right h0
    exact ⟨pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top), ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (ne_of_gt (ENNReal.ofReal_pos.2 hg)))⟩
section one
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M g}
  (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (th : ThU c C₅ R₀) (st : StartS mG ok agree c R₀ j U F)
  {a : M.Pt} {Q : M.Cb} (hQ : TC M a (c.Rj R₀ j) Q)
theorem tt0 (y : Fld) : 0 ≤ tt C₅ y := mul_nonneg (abs_nonneg _) (norm_nonneg _)
include hc th in
theorem nums {y : Fld} (hy : ‖y‖ ≤ c.del R₀ (j + 1)) : tt C₅ y ≤ 1 / 2 ∧ 0 ≤ et c C₅ (c.Rj R₀ j) y ∧ tt C₅ y * (Csh c * (8 * c.Rj R₀ j ^ 3)) + et c C₅ (c.Rj R₀ j) y ≤ 1 / 3 := by
  set R := c.Rj R₀ j
  have r1 : 1 ≤ R := Rj1 hc th.h1 j
  have r0 : R₀ ≤ R := Rj_ge0 hc th.h1 j
  have R0 : 0 < R := by linarith
  have cs0 := hc.s.1
  have cs1 : c.cs ≤ 1 := by linarith [hc.s.2.1, hc.s.2.2]
  have cv := hc.v
  have csh0 : 0 ≤ Csh c := by have := hc.pos.1; have := hc.pos.2.1; unfold Csh; linarith
  have hy' : ‖y‖ ≤ c.cs / R ^ 10 := hy
  have y0 := norm_nonneg y
  have c50 := abs_nonneg C₅
  have y1 : ‖y‖ ≤ 1 / R ^ 10 := hy'.trans (by gcongr)
  have p7 : 1 / R ^ 7 ≤ 1 / R := one_div_le_one_div_of_le R0 (le_self_pow₀ r1 (by norm_num))
  have p10 : 1 / R ^ 10 ≤ 1 / R := one_div_le_one_div_of_le R0 (le_self_pow₀ r1 (by norm_num))
  have y2 : ‖y‖ * R ^ 3 ≤ c.cs * (1 / R) := by
    calc _ ≤ c.cs / R ^ 10 * R ^ 3 := by gcongr
      _ = c.cs * (1 / R ^ 7) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left p7 cs0.le
  have y3 : ‖y‖ / c.cs * R ^ 3 ≤ 1 / R := by
    calc _ ≤ c.cs / R ^ 10 / c.cs * R ^ 3 := by gcongr
      _ = 1 / R ^ 7 := by field_simp
      _ ≤ _ := p7
  refine ⟨?_, by unfold et tt; positivity, ?_⟩
  · unfold tt
    calc |C₅| * ‖y‖ ≤ |C₅| * (1 / R) := by gcongr; exact y1.trans p10
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ R0]; linarith [th.h3]
  · have e : tt C₅ y * (Csh c * (8 * R ^ 3)) + et c C₅ R y = 8 * |C₅| * (Csh c + 1) * (‖y‖ * R ^ 3) + 16 * c.Cv * (‖y‖ / c.cs * R ^ 3) := by unfold et tt; field_simp; ring
    rw [e]
    calc _ ≤ 8 * |C₅| * (Csh c + 1) * (c.cs * (1 / R)) + 16 * c.Cv * (1 / R) := by gcongr
      _ = (8 * |C₅| * (Csh c + 1) * c.cs + 16 * c.Cv) / R := by ring
      _ ≤ 1 / 3 := by rw [div_le_iff₀ R0]; linarith [th.h4 hc]
include hM hc hQ in
theorem card_le (h1 : 1 ≤ R₀) : ((M.cells Q).card : ℝ) ≤ 8 * c.Cv * c.Rj R₀ j ^ 3 := by
  have r1 := Rj1 hc h1 j
  refine (Nat.cast_le.2 (Finset.card_le_card hQ.sub)).trans ((hM.geo.ball_card a _ (by linarith)).trans (le_of_eq (by ring)))
include hQ in
theorem side3 (h0 : 0 ≤ c.Rj R₀ j) : M.side Q ^ 3 ≤ 8 * c.Rj R₀ j ^ 3 := by
  refine (pow_le_pow_left₀ (h0.trans hQ.s1) hQ.s2 3).trans (le_of_eq (by ring))
include hc th hQ in
theorem s1Q : 1 ≤ M.side Q := (Rj1 hc th.h1 j).trans hQ.s1
include hM hc th st hQ
/-- `w^{in}_y e^{U_y[Q]} = e^{U_0[Q]} e^z` with `|z| ≤ t K_o + η` -/
theorem wt {y : Fld} (hy : ‖y‖ ≤ c.del R₀ (j + 1)) (ω : M.Hist) (G : ML M) : ∃ z : ℂ, M.wi Q y ω * Complex.exp (U.on (M.cells Q) y ω G) = Complex.exp (U.on (M.cells Q) 0 ω G) * Complex.exp z ∧
    ‖z‖ ≤ tt C₅ y * Ki Q ω + et c C₅ (c.Rj R₀ j) y := by
  obtain ⟨ζ, h1, h2⟩ := hM.den.wchg Q ω y (hy.trans (del8 hc th.h1 _)) (s1Q hc th hQ)
  have cs0 := hc.s.1
  refine ⟨ζ + (U.on (M.cells Q) y ω G - U.on (M.cells Q) 0 ω G), by rw [h1, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring, ?_⟩
  have h3 := on_lip hc th.h1 th.h2 st.c17 st.pot (M.cells Q) hy ω G
  have h4 := card_le hM hc hQ th.h1
  have h5 := side3 hQ (Rj0 hc th.h1 j).le
  have h6 : (0:ℝ) ≤ Ki Q ω := Nat.cast_nonneg _
  have h7 : 0 ≤ M.side Q ^ 3 := by have := s1Q hc th hQ; positivity
  have a1 : ‖ζ‖ ≤ tt C₅ y * Ki Q ω + tt C₅ y * (8 * c.Rj R₀ j ^ 3) := by
    refine h2.trans ?_
    have : C₅ * ‖y‖ ≤ tt C₅ y := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
    calc _ ≤ tt C₅ y * (Ki Q ω + M.side Q ^ 3) := mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ tt C₅ y * (Ki Q ω + 8 * c.Rj R₀ j ^ 3) := by have := tt0 (C₅ := C₅) y; gcongr
      _ = _ := by ring
  have a2 : ‖U.on (M.cells Q) y ω G - U.on (M.cells Q) 0 ω G‖ ≤ 2 / c.cs * ‖y‖ * (8 * c.Cv * c.Rj R₀ j ^ 3) := h3.trans (by gcongr)
  refine (norm_add_le _ _).trans ?_
  unfold et; linarith
theorem wt_norm {y : Fld} (hy : ‖y‖ ≤ c.del R₀ (j + 1)) (ω : M.Hist) (G : ML M) : er ‖M.wi Q y ω * Complex.exp (U.on (M.cells Q) y ω G)‖ ≤ E0 U Q G ω * er (Real.exp (tt C₅ y * Ki Q ω)) * er (Real.exp (et c C₅ (c.Rj R₀ j) y)) := by
  obtain ⟨z, h1, h2⟩ := wt hM hc th st hQ hy ω G
  unfold E0 er
  rw [h1, norm_mul, Complex.norm_exp, Complex.norm_exp, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc (Real.exp (U.on (M.cells Q) 0 ω G).re), ← Real.exp_add (tt C₅ y * Ki Q ω)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ((Complex.re_le_norm z).trans h2)) (Real.exp_pos _).le
omit hc th hQ in
theorem E0m (G : ML M) : Measurable (E0 U Q G) :=
  (Real.measurable_exp.comp (Complex.measurable_re.comp ((on_meas hM st.pot (M.cells Q) 0).comp (measurable_id.prodMk measurable_const)))).ennreal_ofReal
omit hc th hQ st in
theorem Km : Measurable fun ω => (Ki Q ω : ℝ) := (measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp (hM.ms.Kmeas Q)
/-- size of `U[Q]` at any field of the disc -/
theorem on_le {y : Fld} (hy : ‖y‖ ≤ c.del R₀ j) (ω : M.Hist) (G : ML M) : ‖U.on (M.cells Q) y ω G‖ ≤ 8 * c.Cv * c.Rj R₀ j ^ 3 :=
  (on_bd hc th.h1 th.h2 st.c17 st.pot (M.cells Q) hy ω G).trans (card_le hM hc hQ th.h1)
theorem E0_le (ω : M.Hist) (G : ML M) : E0 U Q G ω ≤ er (Real.exp (8 * c.Cv * c.Rj R₀ j ^ 3)) :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (on_le hM hc th st hQ (by rw [norm_zero]; exact (del0 hc th.h1 j).le) ω G)))
omit hc th hQ in
theorem wum (y : Fld) (G : ML M) : Measurable fun ω => M.wi Q y ω * Complex.exp (U.on (M.cells Q) y ω G) :=
  ((hM.ms.mwi y).comp (measurable_const.prodMk measurable_id)).mul (Complex.measurable_exp.comp ((on_meas hM st.pot (M.cells Q) y).comp (measurable_id.prodMk measurable_const)))
variable {e : M.Ext} (ha : M.adm g Q e) (hp : M.plain Q e) (hreal : Realized M Q e)
include ha hp
theorem gp : gPow g (M.net Q e) ≠ 0 ∧ gPow g (M.net Q e) ≠ ⊤ := gPow_ok' (by
  rcases hM.rate.1.lt_or_eq with h | h
  · exact .inl h
  · exact .inr ((st.lc.C13 Q e hQ.s1 hQ.s2 ha hp).1 h.symm))
include hreal in
/-- `D(e) > 0` -/
theorem D0pos : D0 g U Q e ≠ 0 := fun h => by
  have := (st.lc.C13 Q e hQ.s1 hQ.s2 ha hp).2 hreal
  have h' : ∫⁻ ω, er (Real.exp (U.on (M.cells Q) 0 ω ∅).re) ∂M.ker g Q ∅ e = 0 := h
  rw [h', mul_zero, nonpos_iff_eq_zero, er, ENNReal.ofReal_eq_zero] at this
  exact absurd this (not_le.2 (Real.exp_pos _))
theorem KKtop : KK c g Q e ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (gp hM hc th st hQ ha hp).1) ENNReal.ofReal_ne_top
theorem intK (G : ML M) (oG : G = ∅ ∨ ok (M.cells Q) G) (m1 : ∀ z ∈ G, M.mcell z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q (M.mcell z)) : ∫⁻ ω, er (Real.exp (Ki Q ω)) ∂M.ker g Q G e ≤ KK c g Q e := by
  obtain ⟨g0, gt⟩ := gp hM hc th st hQ ha hp
  have := hM.crude Q e G 0 oG m1 (by rw [norm_zero]; exact hc.s.1.le.trans hc.s.2.1) (s1Q hc th hQ) (st.lc.C13 Q e hQ.s1 hQ.s2 ha hp).1
  simp only [hM.balg.wi0, norm_one, one_mul] at this
  unfold KK
  rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl g0) (.inl gt), mul_comm]; exact this
theorem D0top : D0 g U Q e ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Real.exp (8 * c.Cv * c.Rj R₀ j ^ 3))) (KKtop hM hc th st hQ ha hp)) (le_trans ?_ (mul_le_mul_left' (intK hM hc th st hQ ha hp ∅ (.inl rfl) fun z hz => absurd hz (Finset.notMem_empty z)) _))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  calc E0 U Q ∅ ω ≤ er (Real.exp (8 * c.Cv * c.Rj R₀ j ^ 3)) * 1 := by rw [mul_one]; exact E0_le hM hc th st hQ ω ∅
    _ ≤ _ := mul_le_mul_left' (by rw [er, ENNReal.one_le_ofReal]; exact Real.one_le_exp (Nat.cast_nonneg _)) _
include hreal
/-- **(C14)** for the class, for `0 ≤ t ≤ 1`, from the abstract Lemma C.7 -/
theorem C14 {G : ML M} {nF : Type} [Fintype nF] {x : nF → M.Pt} {r : nF → ℝ} (oG : ok (M.cells Q) G)
    (m1 : ∀ z ∈ G, M.mcell z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q (M.mcell z)) (m2 : ∀ i, c.r₀ ≤ r i ∧ r i ≤ M.side Q / c.K)
    (m3 : ∀ i, ∀ z ∈ M.B (x i) (16 * r i), z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q z)
    (m4 : ∀ i i', i ≠ i' → Disjoint (M.B (x i) (16 * r i)) (M.B (x i') (16 * r i')))
    (ms : MSep M G x r)
    (pr : ∀ i, IsProbabilityMeasure (M.trLaw (x i) (r i) (M.nT g (r i)))) (mf : ∀ i, Measurable fun ω => ∫⁻ s, er (M.fail g s ω G) ∂M.trLaw (x i) (r i) (M.nT g (r i)))
    {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    ∫⁻ ω, E0 U Q G ω * (∏ i, ∫⁻ s, er (M.fail g s ω G) ∂M.trLaw (x i) (r i) (M.nT g (r i))) * er (Real.exp (t * Ki Q ω)) ∂M.ker g Q G e ≤
      D0 g U Q e * er (Real.exp ((1 - t) * (c.Ccl * M.kE G - c.ccl * ∑ i, r i ^ (3 / 2 : ℝ)) + t * (Csh c * (8 * c.Rj R₀ j ^ 3)))) := by
  obtain ⟨g0, gt⟩ := gp hM hc th st hQ ha hp
  have R0 := Rj0 hc th.h1 j
  obtain ⟨hn, he⟩ := st.lc.C13 Q e hQ.s1 hQ.s2 ha hp
  have low := he hreal
  have s3 := side3 hQ R0.le
  let fl : M.Hist → ℝ≥0∞ := fun ω => ∏ i, ∫⁻ s, er (M.fail g s ω G) ∂M.trLaw (x i) (r i) (M.nT g (r i))
  have hfl : Measurable fl := Finset.measurable_prod _ fun i _ => mf i
  have fl1 : ∀ ω, fl ω ≤ 1 := fun ω => Finset.prod_le_one' fun i _ => by
    haveI := pr i
    calc _ ≤ ∫⁻ _, 1 ∂M.trLaw (x i) (r i) (M.nT g (r i)) := lintegral_mono fun s => by unfold PM.fail; split <;> simp
      _ = 1 := by rw [lintegral_one, measure_univ]
  have hh := E0m hM st (Q := Q) G
  have hK := Km hM (Q := Q)
  have hE : Measurable fun ω => er (Real.exp (Ki Q ω)) := (Real.measurable_exp.comp hK).ennreal_ofReal
  let ν := (M.ker g Q G e).withDensity fun ω => E0 U Q G ω * fl ω
  have hm : Measurable fun ω => E0 U Q G ω * fl ω := hh.mul hfl
  have b0 : ν Set.univ ≤ D0 g U Q e * er (Real.exp (c.Ccl * M.kE G - c.ccl * ∑ i, r i ^ (3 / 2 : ℝ))) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    let q := (Fintype.equivFin nF).symm
    have := st.lc.C12 Q e hQ.s1 hQ.s2 ha hp G _ (fun i => x (q i)) (fun i => r (q i)) oG m1 (fun i => m2 _) (fun i => m3 _) (fun i i' h => m4 _ _ fun h' => h (q.injective h')) fun i => ms _
    rw [q.sum_comp fun i => r i ^ (3 / 2 : ℝ)] at this
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) this
    show _ * ∏ i, _ = _ * _
    rw [← q.prod_comp]; rfl
  have b1 : ∫⁻ ω, er (Real.exp (Ki Q ω)) ∂ν ≤ D0 g U Q e * er (Real.exp (Csh c * (8 * c.Rj R₀ j ^ 3))) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hm hE]
    have a1 : gPow g (M.net Q e) * ∫⁻ ω, E0 U Q G ω * fl ω * er (Real.exp (Ki Q ω)) ∂M.ker g Q G e ≤ er (Real.exp ((c.Cn + 8 * c.Cv) * (8 * c.Rj R₀ j ^ 3))) := by
      have u : ∀ ω, E0 U Q G ω * fl ω ≤ er (Real.exp (8 * c.Cv * c.Rj R₀ j ^ 3)) := fun ω => (mul_le_of_le_one_right' (fl1 ω)).trans (E0_le hM hc th st hQ ω G)
      have cr := hM.crude Q e G 0 (.inr oG) m1 (by rw [norm_zero]; exact hc.s.1.le.trans hc.s.2.1) (s1Q hc th hQ) hn
      simp only [hM.balg.wi0, norm_one, one_mul] at cr
      calc _ ≤ gPow g (M.net Q e) * ∫⁻ ω, er (Real.exp (8 * c.Cv * c.Rj R₀ j ^ 3)) * er (Real.exp (Ki Q ω)) ∂M.ker g Q G e := by gcongr with ω; exact u ω
        _ = er (Real.exp (8 * c.Cv * c.Rj R₀ j ^ 3)) * (gPow g (M.net Q e) * ∫⁻ ω, er (Real.exp (Ki Q ω)) ∂M.ker g Q G e) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
        _ ≤ er (Real.exp (8 * c.Cv * c.Rj R₀ j ^ 3)) * er (Real.exp (c.Cn * M.side Q ^ 3)) := mul_le_mul_left' cr _
        _ ≤ _ := by
            rw [er, er, er, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
            have := mul_le_mul_of_nonneg_left s3 hc.pos.1
            have := hc.v
            have : 0 ≤ c.Cv * c.Rj R₀ j ^ 3 := by positivity
            nlinarith
    have a2 : er (Real.exp ((c.Cn + 8 * c.Cv) * (8 * c.Rj R₀ j ^ 3))) ≤ gPow g (M.net Q e) * (D0 g U Q e * er (Real.exp (Csh c * (8 * c.Rj R₀ j ^ 3)))) := by
      calc _ = er (Real.exp (-(c.Clow * (8 * c.Rj R₀ j ^ 3)))) * er (Real.exp (Csh c * (8 * c.Rj R₀ j ^ 3))) := by
            rw [er, er, er, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; unfold Csh; ring
        _ ≤ (gPow g (M.net Q e) * D0 g U Q e) * er (Real.exp (Csh c * (8 * c.Rj R₀ j ^ 3))) := by
            refine mul_le_mul_right' (le_trans ?_ low) _
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left s3 hc.pos.2.1)))
        _ = _ := by ring
    exact (ENNReal.mul_le_mul_left g0 gt).1 (a1.trans a2)
  have := C_7 ν hK b0 b1 t0 t1
  have hEt : Measurable fun ω => er (Real.exp (t * Ki Q ω)) := (Real.measurable_exp.comp (hK.const_mul t)).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hEt] at this
  exact this
omit hM hc th st hQ ha hp hreal in
theorem e13 : Real.exp (1 / 3) ≤ 3 / 2 := by
  have h := Real.add_one_le_exp (-(1 / 3 : ℝ))
  rw [Real.exp_neg] at h
  have p := Real.exp_pos (1 / 3)
  have := mul_le_mul_of_nonneg_right h p.le
  rw [inv_mul_cancel₀ p.ne'] at this
  linarith
/-- the denominator with the change of weight -/
theorem Dwt (hk : OkC ok) {y : Fld} (hy : ‖y‖ ≤ c.del R₀ (j + 1)) :
    ∫⁻ ω, E0 U Q ∅ ω * er (Real.exp (tt C₅ y * Ki Q ω)) * er (Real.exp (et c C₅ (c.Rj R₀ j) y)) ∂M.ker g Q ∅ e ≤ D0 g U Q e * er (3 / 2) := by
  obtain ⟨n1, n2, n3⟩ := nums hc th hy
  have h := C14 hM hc th st hQ ha hp hreal (nF := Empty) (x := Empty.elim) (r := Empty.elim) (G := ∅) (hk.mono _ _ _ (Finset.empty_subset _) hk.empty) (by simp) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    (fun i => i.elim) (fun i => i.elim) (tt0 (C₅ := C₅) y) (n1.trans (by norm_num))
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Finset.sum_empty, hM.balg.k0, Nat.cast_zero, mul_zero, sub_zero, zero_add] at h
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  calc _ ≤ D0 g U Q e * er (Real.exp (tt C₅ y * (Csh c * (8 * c.Rj R₀ j ^ 3)))) * er (Real.exp (et c C₅ (c.Rj R₀ j) y)) := mul_le_mul_right' h _
    _ = D0 g U Q e * er (Real.exp (tt C₅ y * (Csh c * (8 * c.Rj R₀ j ^ 3)) + et c C₅ (c.Rj R₀ j) y)) := by
        unfold er; rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    _ ≤ _ := mul_le_mul_left' (ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.2 n3).trans e13)) _
/-- **first estimate of C.8**: `|D_y/D_0 - 1| ≤ 1/2`, `D_0` = `D0` -/
theorem D_ratio (hk : OkC ok) {y : Fld} (hy : ‖y‖ ≤ c.del R₀ (j + 1)) : ‖Dint (g := g) U y Q e / ((D0 g U Q e).toReal : ℂ) - 1‖ ≤ 1 / 2 := by
  have D0t := D0top hM hc th st hQ ha hp
  have D0p := ENNReal.toReal_pos (D0pos hM hc th st hQ ha hp hreal) D0t
  let μ := M.ker g Q ∅ e
  let f0 : M.Hist → ℝ := fun ω => Real.exp (U.on (M.cells Q) 0 ω ∅).re
  let f1 : M.Hist → ℝ := fun ω => f0 ω * Real.exp (tt C₅ y * Ki Q ω) * Real.exp (et c C₅ (c.Rj R₀ j) y)
  have f0m : Measurable f0 := Real.measurable_exp.comp (Complex.measurable_re.comp ((on_meas hM st.pot (M.cells Q) 0).comp (measurable_id.prodMk measurable_const)))
  have f1m : Measurable f1 := (f0m.mul (Real.measurable_exp.comp ((Km hM).const_mul _))).mul_const _
  have p0 : ∀ ω, 0 ≤ f0 ω := fun ω => (Real.exp_pos _).le
  have p1 : ∀ ω, 0 ≤ f1 ω := fun ω => by positivity
  have l1 : ∫⁻ ω, er (f1 ω) ∂μ ≤ D0 g U Q e * er (3 / 2) := by
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (Dwt hM hc th st hQ ha hp hreal hk hy)
    show ENNReal.ofReal (f0 ω * Real.exp (tt C₅ y * Ki Q ω) * Real.exp (et c C₅ (c.Rj R₀ j) y)) = _
    rw [ENNReal.ofReal_mul (mul_nonneg (p0 ω) (Real.exp_pos _).le), ENNReal.ofReal_mul (p0 ω)]; rfl
  have l1t : ∫⁻ ω, er (f1 ω) ∂μ ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top D0t ENNReal.ofReal_ne_top) l1
  have i0 : Integrable f0 μ := ⟨f0m.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ p0)).2 (lt_top_iff_ne_top.2 D0t)⟩
  have i1 : Integrable f1 μ := ⟨f1m.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ p1)).2 (lt_top_iff_ne_top.2 l1t)⟩
  have e0 : ∫ ω, f0 ω ∂μ = (D0 g U Q e).toReal := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ p0) f0m.aestronglyMeasurable
  have e1 : ∫ ω, f1 ω ∂μ ≤ 3 / 2 * (D0 g U Q e).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ p1) f1m.aestronglyMeasurable]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top D0t ENNReal.ofReal_ne_top) l1).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, show (er (3 / 2)).toReal = 3 / 2 from ENNReal.toReal_ofReal (by norm_num), mul_comm]
  have dif : ∀ ω, ‖M.wi Q y ω * Complex.exp (U.on (M.cells Q) y ω ∅) - ((f0 ω : ℝ) : ℂ)‖ ≤ f1 ω - f0 ω := fun ω => by
    obtain ⟨z, h1, h2⟩ := wt hM hc th st hQ hy ω ∅
    have im0 : (U.on (M.cells Q) 0 ω ∅).im = 0 := by
      have := on_real st.pot (M.cells Q) ω ∅ 0
      have e : (fun i => (((0 : Fin 4 → ℝ) i : ℝ) : ℂ)) = (0 : Fld) := by funext i; simp
      rwa [e] at this
    have e2 : Complex.exp (U.on (M.cells Q) 0 ω ∅) = ((f0 ω : ℝ) : ℂ) := by
      rw [show U.on (M.cells Q) 0 ω ∅ = (((U.on (M.cells Q) 0 ω ∅).re : ℝ) : ℂ) from Complex.ext rfl (by rw [im0]; rfl), ← Complex.ofReal_exp]
    rw [h1, e2, show ((f0 ω : ℝ) : ℂ) * Complex.exp z - ((f0 ω : ℝ) : ℂ) = ((f0 ω : ℝ) : ℂ) * (Complex.exp z - 1) by ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p0 ω)]
    have e3 : ‖Complex.exp z - 1‖ ≤ Real.exp ‖z‖ - 1 := by
      have := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z 1
      simpa using this
    have e4 : f1 ω - f0 ω = f0 ω * (Real.exp (tt C₅ y * Ki Q ω + et c C₅ (c.Rj R₀ j) y) - 1) := by simp only [f1]; rw [Real.exp_add]; ring
    rw [e4]
    exact mul_le_mul_of_nonneg_left (e3.trans (sub_le_sub_right (Real.exp_le_exp.2 h2) _)) (p0 ω)
  have iy : Integrable (fun ω => M.wi Q y ω * Complex.exp (U.on (M.cells Q) y ω ∅)) μ := by
    refine i1.mono' (wum hM st y ∅).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have h3 := norm_sub_norm_le (M.wi Q y ω * Complex.exp (U.on (M.cells Q) y ω ∅)) ((f0 ω : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p0 ω)] at h3
    linarith [dif ω]
  have key : ‖Dint (g := g) U y Q e - ((D0 g U Q e).toReal : ℂ)‖ ≤ 1 / 2 * (D0 g U Q e).toReal := by
    show ‖∫ ω, M.wi Q y ω * Complex.exp (U.on (M.cells Q) y ω ∅) ∂μ - _‖ ≤ _
    rw [← e0, ← integral_complex_ofReal, show (∫ ω, M.wi Q y ω * Complex.exp (U.on (M.cells Q) y ω ∅) ∂μ) - ∫ ω, ((f0 ω : ℝ) : ℂ) ∂μ =
      ∫ ω, (M.wi Q y ω * Complex.exp (U.on (M.cells Q) y ω ∅) - ((f0 ω : ℝ) : ℂ)) ∂μ from (integral_sub iy i0.ofReal).symm]
    refine (norm_integral_le_of_norm_le (i1.sub i0) (ae_of_all _ dif)).trans ?_
    show ∫ ω, f1 ω - f0 ω ∂μ ≤ _
    rw [integral_sub i1 i0, e0]; linarith
  have ne : ((D0 g U Q e).toReal : ℂ) ≠ 0 := by exact_mod_cast D0p.ne'
  rw [div_sub_one ne, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos D0p, div_le_iff₀ D0p]
  exact key
end one
end FH.R6.CN
#print axioms FH.R6.CN.D_ratio
#print axioms FH.R6.CN.C14
