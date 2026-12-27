/-
FH.HX_WK: Lemma E.14 (dyadic approximation in `H^{-1/2}`), **`FHE.E_14_proof : FHE.E_14`** outright. Another route than the text (no sphere, no trace norm): with a
partition of unity `φ_P` at scale `2^{-j}` near `∂Q`, `ζ_j := ∑_P 4^j ζ(φ_P) 1_P`, so `ζ_j(f) = ζ(∑_P f̄_P φ_P)`; the difference `f - ∑ f̄_P φ_P` is cut off to a layer of width
`3·2^{-j}` with `H¹` norm `≤ C ‖f‖`, and `ζ(v) = ∫ J·∇v + m ∫ v` is small there. No axioms, no `sorry`.
-/
import FH.HX_WJ
import FH.HX_WH
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open MeasureTheory Filter Topology
open scoped ENNReal Interval
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FHE

lemma erT {x : ℝ} : er x ≠ ⊤ := ENNReal.ofReal_ne_top
lemma gm' {f : V → ℝ} (hf : Smooth f) : Continuous fun x => er (sq (grad f x)) := gm hf
/-! ## kernels with the gradient bound -/
lemma Krs : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∃ ψ, Kr ψ h ∧ ∀ i, ∫ x, |grad ψ x i| ≤ C / h := by
  obtain ⟨ψ, K⟩ := Kr.ex one_pos
  refine ⟨∑ i, ∫ x, |grad ψ x i|, Finset.sum_nonneg fun i _ => integral_nonneg fun x => abs_nonneg _, fun h hh => ?_⟩
  have fr : Module.finrank ℝ V = 3 := by simp
  have sc : ∀ g : V → ℝ, ∫ x, g (h⁻¹ • x) = h ^ 3 * ∫ x, g x := fun g => by
    have := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V) g hh.le
    rwa [fr, smul_eq_mul] at this
  let φ : V → ℝ := fun x => (h ^ 3)⁻¹ * ψ (h⁻¹ • x)
  have sl : ContDiff ℝ (⊤ : ℕ∞) fun x : V => h⁻¹ • x := contDiff_const_smul _
  have sφ : Smooth φ := contDiff_const.mul (K.sm.comp sl)
  have gφ : ∀ x i, grad φ x i = (h ^ 3)⁻¹ * h⁻¹ * grad ψ (h⁻¹ • x) i := fun x i => by
    have h1 : HasFDerivAt (fun x : V => h⁻¹ • x) (h⁻¹ • ContinuousLinearMap.id ℝ V) x := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul h⁻¹
    have h2 := (((K.sm.differentiable (by simp)) (h⁻¹ • x)).hasFDerivAt.comp x h1).const_mul (h ^ 3)⁻¹
    unfold grad; rw [show φ = fun x => (h ^ 3)⁻¹ * (ψ ∘ fun x => h⁻¹ • x) x from rfl, h2.fderiv]; simp; ring
  have nr' : ∀ x : V, ‖h⁻¹ • x‖ = h⁻¹ * ‖x‖ := fun x => by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le)]
  have sp : ∀ x, φ x ≠ 0 → ‖x‖ < h := fun x hx => by
    have := K.sp (h⁻¹ • x) (right_ne_zero_of_mul hx)
    rw [nr', inv_mul_lt_iff₀ hh, mul_one] at this; exact this
  refine ⟨φ, ⟨sφ, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:V) h) fun x hx => by
    rw [mem_closedBall_zero_iff]; exact (sp x hx).le, fun x => mul_nonneg (by positivity) (K.nn _), ?_, sp⟩, fun i => ?_⟩
  · show ∫ x, (h ^ 3)⁻¹ * ψ (h⁻¹ • x) = 1
    rw [integral_const_mul, sc, K.one]; field_simp
  · simp only [gφ, abs_mul]
    rw [integral_const_mul, sc fun x => |grad ψ x i|, abs_of_pos (by positivity : 0 < (h ^ 3)⁻¹), abs_of_pos (by positivity : 0 < h⁻¹)]
    have := Finset.single_le_sum (f := fun i => ∫ x, |grad ψ x i|) (fun i _ => integral_nonneg fun x => abs_nonneg _) (Finset.mem_univ i)
    rw [show (h ^ 3)⁻¹ * h⁻¹ * (h ^ 3 * ∫ x, |grad ψ x i|) = (∫ x, |grad ψ x i|) / h by field_simp]
    gcongr
section
variable {ψ : V → ℝ} {h : ℝ} (K : Kr ψ h)
include K
lemma Kr.gsp (x : V) (i : Fin 3) (hx : grad ψ x i ≠ 0) : ‖x‖ ≤ h := by
  by_contra hc
  have ts : tsupport ψ ⊆ Metric.closedBall 0 h := closure_minimal (fun x hx => by rw [mem_closedBall_zero_iff]; exact (K.sp x hx).le) Metric.isClosed_closedBall
  refine hx (test_grad_out (U := Metric.closedBall 0 h) ⟨K.sm, K.cs, ts⟩ (fun h' => hc (by rwa [mem_closedBall_zero_iff] at h')) i)
lemma Kr.gint (i : Fin 3) : Integrable fun x => grad ψ x i :=
  (grad_cont K.sm i).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:V) h) fun x hx => by
    rw [mem_closedBall_zero_iff]; exact K.gsp x i hx)
/-- bounded measurable functions -/
lemma bm_loc {g : V → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ y, |g y| ≤ M) : LocallyIntegrable g :=
  (locallyIntegrable_const M).mono hg.aestronglyMeasurable (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hM y).trans (le_abs_self _))
lemma mo_gclose {w : V → ℝ} (hw : LocallyIntegrable w) {x : V} {δ c : ℝ} (hd : ∀ y, ‖x - y‖ ≤ h → |w y - c| ≤ δ) (i : Fin 3) : |grad (mo ψ w) x i| ≤ δ * ∫ x, |grad ψ x i| := by
  have i1 : ∀ {w : V → ℝ}, LocallyIntegrable w → Integrable fun t => w t * grad ψ (x - t) i := fun {w} hw => by
    have cc : HasCompactSupport fun x => grad ψ x i := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:V) h) fun x hx => by
      rw [mem_closedBall_zero_iff]; exact K.gsp x i hx
    simpa using (cc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hw (grad_cont K.sm i) x).integrable
  have z : ∫ t, c * grad ψ (x - t) i = 0 := by
    rw [← mo_grad K (locallyIntegrable_const c)]
    have : mo ψ (fun _ => c) = fun _ => c := by
      funext x; unfold mo; rw [integral_const_mul, integral_sub_left_eq_self (fun t => ψ t) volume x, K.one, mul_one]
    rw [this]; simp [grad]
  rw [mo_grad K hw, ← sub_zero (∫ t, w t * _), ← z, ← integral_sub (i1 hw) (i1 (locallyIntegrable_const c)), ← integral_const_mul]
  have e : ∫ t, δ * |grad ψ t i| = ∫ t, δ * |grad ψ (x - t) i| := (integral_sub_left_eq_self (fun t => δ * |grad ψ t i|) volume x).symm
  rw [e, ← Real.norm_eq_abs]
  have i2 : Integrable fun t => δ * |grad ψ (x - t) i| := (((K.gint i).abs).const_mul δ).comp_sub_left x
  refine norm_integral_le_of_norm_le i2 (Eventually.of_forall fun t => ?_)
  rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases h0 : grad ψ (x - t) i = 0
  · rw [h0]; simp
  · exact mul_le_mul_of_nonneg_right (hd _ (K.gsp _ i h0)) (abs_nonneg _)
lemma mo_sum {ι : Type} (s : Finset ι) (c : ι → ℝ) {g : ι → V → ℝ} (hg : ∀ i, LocallyIntegrable (g i)) (x : V) : mo ψ (fun y => ∑ i ∈ s, c i * g i y) x = ∑ i ∈ s, c i * mo ψ (g i) x := by
  unfold mo
  simp only [Finset.sum_mul, ← integral_const_mul]
  rw [integral_finset_sum _ fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun t => by ring)
  · have := ((K.cs.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) (hg i) K.sm.continuous x).integrable).const_mul (c i)
    refine this.congr (Eventually.of_forall fun t => ?_); simp; ring
end

/-! ## the nearest tile -/
section
open Classical
lemma fl_meas (n : ℕ) : MeasurableSet ((Nat.floor : ℝ → ℕ) ⁻¹' {n}) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (Nat.floor : ℝ → ℕ) ⁻¹' {0} = Set.Iio 1 := by ext z; simp [Nat.floor_eq_zero]
    rw [this]; exact measurableSet_Iio
  · have : (Nat.floor : ℝ → ℕ) ⁻¹' {n} = Set.Ico (n:ℝ) (n + 1) := by ext z; simp [Nat.floor_eq_iff' hn.ne']
    rw [this]; exact measurableSet_Ico
def pick (h : ℝ) (l : List Face) (y : V) : Face := l.foldr (fun a r => if |y a.1 - lev a.2| ≤ 4 * h then a else r) (0, true)
lemma pick_near {h : ℝ} {y : V} : ∀ l : List Face, (∃ a ∈ l, |y a.1 - lev a.2| ≤ 4 * h) → |y (pick h l y).1 - lev (pick h l y).2| ≤ 4 * h
  | [], hh => by obtain ⟨a, ha, _⟩ := hh; simp at ha
  | b :: l, hh => by
    by_cases hb : |y b.1 - lev b.2| ≤ 4 * h
    · have : pick h (b :: l) y = b := by unfold pick; rw [List.foldr_cons, if_pos hb]
      rw [this]; exact hb
    · have : pick h (b :: l) y = pick h l y := by unfold pick; rw [List.foldr_cons, if_neg hb]
      rw [this]; refine pick_near l ?_
      obtain ⟨a, ha, h'⟩ := hh
      rcases List.mem_cons.1 ha with rfl | ha
      · exact absurd h' hb
      · exact ⟨a, ha, h'⟩
lemma pick_meas (h : ℝ) (a : Face) : ∀ l : List Face, MeasurableSet {y | pick h l y = a}
  | [] => by simp [pick]
  | b :: l => by
    have mb : MeasurableSet {y : V | |y b.1 - lev b.2| ≤ 4 * h} := measurableSet_le (by fun_prop) measurable_const
    have : {y | pick h (b :: l) y = a} = ({y : V | |y b.1 - lev b.2| ≤ 4 * h} ∩ {_y | b = a}) ∪ ({y : V | |y b.1 - lev b.2| ≤ 4 * h}ᶜ ∩ {y | pick h l y = a}) := by
      ext y
      by_cases hb : |y b.1 - lev b.2| ≤ 4 * h
      · have : pick h (b :: l) y = b := by unfold pick; rw [List.foldr_cons, if_pos hb]
        simp [this, hb]
      · have : pick h (b :: l) y = pick h l y := by unfold pick; rw [List.foldr_cons, if_neg hb]
        simp [this, hb]
    rw [this]; exact (mb.inter (MeasurableSet.const _)).union (mb.compl.inter (pick_meas h a l))
def hsz (j : ℕ) : ℝ := (2 ^ j)⁻¹
lemma hsz_pos (j) : 0 < hsz j := by unfold hsz; positivity
def nt (j : ℕ) (y : V) : Dy j :=
  let a := pick (hsz j) Finset.univ.toList y
  (a, fun m => ⟨min ⌊(2:ℝ) ^ j * y (a.1.succAbove m)⌋₊ (2 ^ j - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (by positivity) one_pos)⟩)
lemma nt_meas (j : ℕ) (P : Dy j) : MeasurableSet {y | nt j y = P} := by
  have : {y | nt j y = P} = {y | pick (hsz j) Finset.univ.toList y = P.1} ∩ ⋂ m, {y | min ⌊(2:ℝ) ^ j * y (P.1.1.succAbove m)⌋₊ (2 ^ j - 1) = (P.2 m : ℕ)} := by
    ext y; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro rfl; exact ⟨rfl, fun m => rfl⟩
    · rintro ⟨h1, h2⟩
      refine Prod.ext h1 (funext fun m => Fin.ext ?_)
      rw [← h2 m, ← h1]; rfl
  rw [this]
  refine (pick_meas _ _ _).inter (MeasurableSet.iInter fun m => ?_)
  have : Measurable fun y : V => min ⌊(2:ℝ) ^ j * y (P.1.1.succAbove m)⌋₊ (2 ^ j - 1) := ((measurable_to_countable' fl_meas).comp (by fun_prop)).min measurable_const
  exact this (measurableSet_singleton _)
def Ly (d : ℝ) : Set V := {x | ∃ i, x i < d ∨ 1 - d < x i}
lemma nt_near {j : ℕ} {x y : V} (hx : x ∈ Q) (hl : x ∈ Ly (3 * hsz j)) (hy : ‖x - y‖ ≤ hsz j) {p : P2} (hp : p ∈ tile (nt j y)) : nr (nt j y).1.1 (lev (nt j y).1.2) (5 * hsz j) x p := by
  have h0 := hsz_pos j
  have c : ∀ i, |x i - y i| ≤ hsz j := fun i => by have := norm_le_pi_norm (x - y) i; rw [Pi.sub_apply, Real.norm_eq_abs] at this; exact this.trans hy
  have nf := pick_near (h := hsz j) (y := y) Finset.univ.toList (by
    obtain ⟨i, hi⟩ := hl
    have a := abs_le.1 (c i)
    rcases hi with hi | hi
    · exact ⟨(i, false), by simp, by rw [show lev (i, false).2 = 0 from rfl, abs_le]; have := (hx i).1; constructor <;> simp only <;> linarith⟩
    · exact ⟨(i, true), by simp, by rw [show lev (i, true).2 = 1 from rfl, abs_le]; have := (hx i).2; constructor <;> simp only <;> linarith⟩)
  refine ⟨?_, fun m => ?_⟩
  · have a := abs_le.1 (c (nt j y).1.1); have b := abs_le.1 (show |y (nt j y).1.1 - lev (nt j y).1.2| ≤ 4 * hsz j from nf)
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  · set i := (nt j y).1.1.succAbove m
    have a := abs_le.1 (c i); obtain ⟨x0, x1⟩ := hx i
    have q := hp m
    set k := min ⌊(2:ℝ) ^ j * y i⌋₊ (2 ^ j - 1) with hk
    have q1 : (k:ℝ) / 2 ^ j ≤ p m ∧ p m < ((k:ℝ) + 1) / 2 ^ j := q
    have pw : (0:ℝ) < 2 ^ j := by positivity
    have e : ∀ z : ℝ, z / 2 ^ j = z * hsz j := fun z => by unfold hsz; rw [div_eq_mul_inv]
    rw [e, e] at q1
    have hp1 : (2:ℝ) ^ j * hsz j = 1 := by unfold hsz; field_simp
    have N1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have r1 : (k:ℝ) * hsz j ≤ max (y i) 0 := by
      have : (k:ℝ) ≤ max ((2:ℝ) ^ j * y i) 0 := by
        refine le_trans (Nat.cast_le.2 (min_le_left _ _)) ?_
        rcases le_total 0 ((2:ℝ) ^ j * y i) with h | h
        · exact (Nat.floor_le h).trans (le_max_left _ _)
        · rw [Nat.floor_of_nonpos h]; simp
      refine (mul_le_mul_of_nonneg_right this h0.le).trans ?_
      rw [max_mul_of_nonneg _ _ h0.le, zero_mul]
      exact max_le_max (by rw [mul_comm ((2:ℝ) ^ j), mul_assoc, hp1, mul_one]) le_rfl
    have r2 : min (y i) 1 ≤ ((k:ℝ) + 1) * hsz j := by
      rcases min_cases ⌊(2:ℝ) ^ j * y i⌋₊ (2 ^ j - 1) with ⟨h, _⟩ | ⟨h, _⟩
      · have : (2:ℝ) ^ j * y i ≤ (k:ℝ) + 1 := by rw [hk, h]; exact (Nat.lt_floor_add_one _).le
        refine (min_le_left _ _).trans ?_
        have := mul_le_mul_of_nonneg_right this h0.le
        rwa [mul_comm ((2:ℝ) ^ j), mul_assoc, hp1, mul_one] at this
      · refine (min_le_right _ _).trans (le_of_eq ?_)
        rw [hk, h, Nat.cast_sub N1]; push_cast; rw [sub_add_cancel, hp1]
    have r3 : max (y i) 0 ≤ x i + hsz j := max_le (by linarith) (by linarith)
    have r4 : x i - hsz j ≤ min (y i) 1 := le_min (by linarith) (by linarith)
    have : ((k:ℝ) + 1) * hsz j = k * hsz j + hsz j := by ring
    rw [abs_le]; constructor <;> linarith

/-! ## the local oscillation -/
def Nr {j : ℕ} (x : V) (P : Dy j) : Prop := ∀ p ∈ tile P, nr P.1.1 (lev P.1.2) (5 * hsz j) x p
def Zs (f : V → ℝ) (j : ℕ) (x : V) : ℝ := ∑ P : Dy j, if Nr x P then (tme f P - f x) ^ 2 else 0
lemma Zs_nn (f j x) : 0 ≤ Zs f j x := Finset.sum_nonneg fun P _ => by split_ifs; exacts [sq_nonneg _, le_rfl]
lemma Zs_int {f : V → ℝ} (hf : Smooth f) (j : ℕ) : ∫⁻ x in Q, er (Zs f j x) ≤ er (120000 * hsz j ^ 2) * er (en Q (grad f)) := by
  have h0 := hsz_pos j
  have fc := hf.continuous
  let B : Face → V → ℝ≥0∞ := fun a x => ∫⁻ β in sq01, {β | nr a.1 (lev a.2) (5 * hsz j) x β}.indicator (fun β => er ((f x - f (ins a.1 (lev a.2) β)) ^ 2)) β
  have mB : ∀ a, Measurable (B a) := fun a => by
    have cv : Continuous fun p : P2 => ins a.1 (lev a.2) p := (ins_c a.1).comp (continuous_const.prodMk continuous_id)
    have mS : MeasurableSet {z : V × P2 | nr a.1 (lev a.2) (5 * hsz j) z.1 z.2} := by
      have : {z : V × P2 | nr a.1 (lev a.2) (5 * hsz j) z.1 z.2} = {z | |z.1 a.1 - lev a.2| ≤ 5 * hsz j} ∩ ⋂ m, {z | |z.1 (a.1.succAbove m) - z.2 m| ≤ 5 * hsz j} := by ext z; simp [nr]
      rw [this]
      exact (measurableSet_le (by fun_prop) measurable_const).inter (MeasurableSet.iInter fun m => measurableSet_le (by fun_prop) measurable_const)
    refine Measurable.lintegral_prod_right' (f := fun z : V × P2 => {β | nr a.1 (lev a.2) (5 * hsz j) z.1 β}.indicator (fun β => er ((f z.1 - f (ins a.1 (lev a.2) β)) ^ 2)) z.2) ?_
    have : (fun z : V × P2 => {β | nr a.1 (lev a.2) (5 * hsz j) z.1 β}.indicator (fun β => er ((f z.1 - f (ins a.1 (lev a.2) β)) ^ 2)) z.2) = {z : V × P2 | nr a.1 (lev a.2) (5 * hsz j) z.1 z.2}.indicator fun z => er ((f z.1 - f (ins a.1 (lev a.2) z.2)) ^ 2) := by
      funext z
      by_cases h : nr a.1 (lev a.2) (5 * hsz j) z.1 z.2
      · rw [Set.indicator_of_mem (show z.2 ∈ {β | nr a.1 (lev a.2) (5 * hsz j) z.1 β} from h), Set.indicator_of_mem (show z ∈ {z : V × P2 | nr a.1 (lev a.2) (5 * hsz j) z.1 z.2} from h)]
      · rw [Set.indicator_of_notMem (show z.2 ∉ {β | nr a.1 (lev a.2) (5 * hsz j) z.1 β} from h), Set.indicator_of_notMem (show z ∉ {z : V × P2 | nr a.1 (lev a.2) (5 * hsz j) z.1 z.2} from h)]
    rw [this]
    exact (ENNReal.measurable_ofReal.comp (((fc.measurable.comp measurable_fst).sub ((fc.measurable.comp cv.measurable).comp measurable_snd)).pow_const 2)).indicator mS
  have term : ∀ (x : V) (P : Dy j), er (if Nr x P then (tme f P - f x) ^ 2 else 0) ≤ er (4 ^ j) * ∫⁻ β in tile P, {β | nr P.1.1 (lev P.1.2) (5 * hsz j) x β}.indicator (fun β => er ((f x - f (ins P.1.1 (lev P.1.2) β)) ^ 2)) β := fun x P => by
    split_ifs with hN
    swap; · rw [show er 0 = 0 from ENNReal.ofReal_zero]; exact zero_le _
    have fi := face_int' fc P.1 (tile_sub P)
    have ci : IntegrableOn (fun _ : P2 => f x) (tile P) := integrableOn_const (vt_lt P).ne
    have e1 : tme f P - f x = 4 ^ j * ∫ p in tile P, (f (fpt P.1 p) - f x) := by
      rw [integral_sub fi ci, setIntegral_const, vol_real, smul_eq_mul]; unfold tme tint; field_simp
    have cf : Continuous fun p : P2 => f (fpt P.1 p) - f x := (fc.comp (fpt_cont P.1)).sub continuous_const
    have c1 := cauchy_er (volume.restrict (tile P)) (f := fun p => f (fpt P.1 p) - f x) cf.measurable.aemeasurable
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, vol_tile] at c1
    rw [e1, mul_pow, er, ENNReal.ofReal_mul (by positivity)]
    refine (mul_le_mul_left' c1 _).trans ?_
    rw [← mul_assoc]; unfold er; rw [← ENNReal.ofReal_mul (by positivity), show ((4:ℝ) ^ j) ^ 2 * (4 ^ j)⁻¹ = 4 ^ j by field_simp]
    refine mul_le_mul_left' (setLIntegral_mono' (meas_tile P) fun p hp => ?_) _
    rw [Set.indicator_of_mem (show p ∈ {β | nr P.1.1 (lev P.1.2) (5 * hsz j) x β} from hN p hp)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    show (f (ins P.1.1 (lev P.1.2) p) - f x) ^ 2 = _; ring
  have pt : ∀ x, er (Zs f j x) ≤ er (4 ^ j) * ∑ a, B a x := fun x => by
    unfold Zs er
    rw [ENNReal.ofReal_sum_of_nonneg fun P _ => by split_ifs; exacts [sq_nonneg _, le_rfl] ]
    refine (Finset.sum_le_sum fun P _ => term x P).trans ?_
    rw [← Finset.mul_sum]; refine mul_le_mul_left' (le_of_eq ?_) _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    show _ = ∫⁻ β in sq01, _
    rw [← tile_cover j a, lintegral_iUnion (fun k => meas_tile _) (fun k k' h => tile_disj h), tsum_fintype]
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_const_mul' _ _ erT, lintegral_finset_sum _ fun a _ => mB a]
  have ge : ∫⁻ x in Q, er (sq (grad f x)) = er (en Q (grad f)) := en_er (L2v_cont (grad_cont' hf))
  have s1 : ∀ a : Face, ∫⁻ x in Q, B a x ≤ er (32 * (5 * hsz j) ^ 4) * er (en Q (grad f)) := fun a => by
    rw [← ge]; refine strip3 hf a.1 ?_ (by positivity)
    unfold lev; split_ifs; exacts [Or.inr rfl, Or.inl rfl]
  refine (mul_le_mul_left' (Finset.sum_le_sum fun a _ => s1 a) _).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, show Fintype.card Face = 6 by decide, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]; congr 1
  unfold er
  rw [show ((6:ℕ):ℝ≥0∞) = ENNReal.ofReal 6 by simp, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1
  have : (4:ℝ) ^ j * hsz j ^ 2 = 1 := by unfold hsz; rw [show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 j, pow_mul]; field_simp
  calc _ = 120000 * hsz j ^ 2 * ((4:ℝ) ^ j * hsz j ^ 2) := by ring
    _ = _ := by rw [this, mul_one]

/-! ## the projection and the cut-off -/
theorem proj : ∃ K : ℝ, 0 ≤ K ∧ ∀ j : ℕ, ∃ φ : Dy j → V → ℝ, (∀ P, Smooth (φ P)) ∧ (∀ P x, 0 ≤ φ P x) ∧ (∀ x, ∑ P, φ P x = 1) ∧
    ∀ f, Smooth f → ∃ v, Smooth v ∧ (∀ x ∈ Ly (hsz j), v x = f x - ∑ P, tme f P * φ P x) ∧ (∀ x ∈ Q, x ∉ Ly (3 * hsz j) → grad v x = 0) ∧
      ∫ x in Q, v x ^ 2 ≤ K * hsz j ^ 2 * en Q (grad f) ∧ en Q (grad v) ≤ K * en Q (grad f) := by
  obtain ⟨C, C0, hC⟩ := Krs
  refine ⟨4 + 18 * C ^ 2 * 120000 + 120000, by positivity, fun j => ?_⟩
  have h0 := hsz_pos j
  obtain ⟨ψ, K, hK⟩ := hC (hsz j) h0
  let g : Dy j → V → ℝ := fun P => {y | nt j y = P}.indicator fun _ => 1
  have gm : ∀ P, Measurable (g P) := fun P => measurable_const.indicator (nt_meas j P)
  have gb : ∀ P y, 0 ≤ g P y ∧ g P y ≤ 1 := fun P y => by by_cases h : nt j y = P <;> simp [g, h]
  have gl : ∀ P, LocallyIntegrable (g P) := fun P => bm_loc K (gm P) (M := 1) fun y => by rw [abs_of_nonneg (gb P y).1]; exact (gb P y).2
  have gs : ∀ (c : Dy j → ℝ) y, ∑ P, c P * g P y = c (nt j y) := fun c y => by
    rw [Finset.sum_eq_single (nt j y) (fun P _ hP => by simp [g, Ne.symm hP]) fun h => absurd (Finset.mem_univ _) h]; simp [g]
  refine ⟨fun P => mo ψ (g P), fun P => mo_smooth K (gl P), fun P x => integral_nonneg fun t => mul_nonneg (gb P t).1 (K.nn _), fun x => ?_, fun f hf => ?_⟩
  · have := mo_sum K Finset.univ (fun _ => 1) gl x
    simp only [one_mul] at this
    rw [← this]
    have e : (fun y => ∑ P, g P y) = fun _ => 1 := funext fun y => by have := gs (fun _ => 1) y; simpa using this
    rw [e]; unfold mo; simp only [one_mul]; rw [integral_sub_left_eq_self (fun t => ψ t) volume x, K.one]
  let G : V → ℝ := fun y => ∑ P, tme f P * g P y
  have Gm : Measurable G := Finset.measurable_fun_sum _ fun P _ => (gm P).const_mul _
  have Gl : LocallyIntegrable G := bm_loc K Gm (M := ∑ P : Dy j, |tme f P|) fun y => by
    show |∑ P, tme f P * g P y| ≤ _
    rw [gs]; exact Finset.single_le_sum (f := fun P : Dy j => |tme f P|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  let S : V → ℝ := mo ψ G
  have sS : Smooth S := mo_smooth K Gl
  have eS : ∀ x, S x = ∑ P, tme f P * mo ψ (g P) x := fun x => mo_sum K Finset.univ _ gl x
  -- the cut-off
  let A : Set V := Ly (2 * hsz j)
  have mA : MeasurableSet A := by
    have : A = ⋃ i, ({x : V | x i < 2 * hsz j} ∪ {x | 1 - 2 * hsz j < x i}) := by ext x; simp [A, Ly]
    rw [this]; exact MeasurableSet.iUnion fun i => (measurableSet_lt (by fun_prop) measurable_const).union (measurableSet_lt measurable_const (by fun_prop))
  let a : V → ℝ := A.indicator fun _ => 1
  have ab : ∀ y, 0 ≤ a y ∧ a y ≤ 1 := fun y => by by_cases h : y ∈ A <;> simp [a, h]
  have al : LocallyIntegrable a := bm_loc K (measurable_const.indicator mA) (M := 1) fun y => by rw [abs_of_nonneg (ab y).1]; exact (ab y).2
  let χ : V → ℝ := mo ψ a
  have sχ : Smooth χ := mo_smooth K al
  have χ0 : ∀ x, 0 ≤ χ x := fun x => integral_nonneg fun t => mul_nonneg (ab t).1 (K.nn _)
  have half : ∀ y, |a y - 1/2| ≤ 1/2 := fun y => by rw [abs_le]; constructor <;> linarith [(ab y).1, (ab y).2]
  have χ1 : ∀ x, χ x ≤ 1 := fun x => by have := (abs_le.1 (mo_close K al (x := x) (δ := 1/2) (c := 1/2) fun y _ => half y)).2; linarith
  have χg : ∀ x i, |grad χ x i| ≤ C / hsz j := fun x i => by
    refine (mo_gclose K al (x := x) (δ := 1/2) (c := 1/2) (fun y _ => half y) i).trans ?_
    have := hK i; have : 0 ≤ C / hsz j := by positivity
    linarith
  have co : ∀ {x y : V}, ‖x - y‖ < hsz j → ∀ i, |x i - y i| < hsz j := fun {x y} h i => by
    have := norm_le_pi_norm (x - y) i; rw [Pi.sub_apply, Real.norm_eq_abs] at this; exact this.trans_lt h
  have χin : ∀ x ∈ Ly (hsz j), χ x = 1 := fun x hx => by
    have := mo_close K al (x := x) (δ := 0) (c := 1) fun y hy => by
      obtain ⟨i, hi⟩ := hx
      have c := abs_lt.1 (co hy i)
      have : y ∈ A := ⟨i, hi.imp (fun h => by linarith) fun h => by linarith⟩
      simp [a, this]
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have χout : ∀ x, x ∉ Ly (3 * hsz j) → χ x = 0 := fun x hx => by
    have := mo_close K al (x := x) (δ := 0) (c := 0) fun y hy => by
      have : y ∉ A := fun ⟨i, hi⟩ => hx ⟨i, by have c := abs_lt.1 (co hy i); exact hi.imp (fun h => by linarith) fun h => by linarith⟩
      simp [a, this]
    simpa using this
  let v : V → ℝ := fun x => χ x * (f x - S x)
  have sv : Smooth v := sχ.mul (hf.sub sS)
  have gv : ∀ x i, grad v x i = χ x * (grad f x i - grad S x i) + (f x - S x) * grad χ x i := fun x i => by
    have h1 := ((sχ.differentiable (by simp)) x).hasFDerivAt.mul (((hf.differentiable (by simp)) x).hasFDerivAt.sub ((sS.differentiable (by simp)) x).hasFDerivAt)
    unfold grad; rw [show v = χ * (f - S) from rfl, h1.fderiv]; simp
  have gz : ∀ x, x ∉ Ly (3 * hsz j) → grad v x = 0 := fun x hx => by
    have z : grad χ x = 0 := by
      have : IsLocalMin χ x := Eventually.of_forall fun y => by rw [χout x hx]; exact χ0 y
      funext i; unfold grad; rw [this.fderiv_eq_zero]; rfl
    funext i; rw [gv, χout x hx, z]; simp
  -- estimates on the layer
  have cl : ∀ x ∈ Q, x ∈ Ly (3 * hsz j) → ∀ y, ‖x - y‖ ≤ hsz j → |G y - f x| ≤ Real.sqrt (Zs f j x) := fun x hx hl y hy => by
    have : G y = tme f (nt j y) := gs _ y
    rw [this]; refine Real.abs_le_sqrt ?_
    have hN : Nr x (nt j y) := fun p hp => nt_near hx hl hy hp
    have := Finset.single_le_sum (f := fun P : Dy j => if Nr x P then (tme f P - f x) ^ 2 else 0) (fun P _ => by dsimp only; split_ifs; exacts [sq_nonneg _, le_rfl]) (Finset.mem_univ (nt j y))
    simp only [if_pos hN] at this; exact this
  have uZ : ∀ x ∈ Q, x ∈ Ly (3 * hsz j) → (f x - S x) ^ 2 ≤ Zs f j x := fun x hx hl => by
    have := mo_close K Gl (x := x) fun y hy => cl x hx hl y hy.le
    rw [← sq_abs, abs_sub_comm]
    exact (pow_le_pow_left₀ (abs_nonneg _) this 2).trans (le_of_eq (Real.sq_sqrt (Zs_nn _ _ _)))
  have SZ : ∀ x ∈ Q, x ∈ Ly (3 * hsz j) → ∀ i, grad S x i ^ 2 ≤ (C / hsz j) ^ 2 * Zs f j x := fun x hx hl i => by
    have := (mo_gclose K Gl (x := x) (cl x hx hl) i).trans (mul_le_mul_of_nonneg_left (hK i) (Real.sqrt_nonneg _))
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) this 2).trans (le_of_eq ?_)
    rw [mul_pow, Real.sq_sqrt (Zs_nn _ _ _)]; ring
  have en0 := en_nn Q (grad f)
  have I := Zs_int hf j
  refine ⟨v, sv, fun x hx => by show χ x * (f x - S x) = _; rw [χin x hx, one_mul, eS], fun x _ hx => gz x hx, ?_, ?_⟩
  · refine (int_N2 (L2s_cont sv.continuous) (a := 120000 * hsz j ^ 2 * en Q (grad f)) (by positivity) ?_).trans ?_
    · unfold N2; rw [er, ENNReal.ofReal_mul (by positivity)]
      refine le_trans (setLIntegral_mono' meas_Q fun x hx => ENNReal.ofReal_le_ofReal ?_) I
      show (χ x * (f x - S x)) ^ 2 ≤ _
      by_cases hl : x ∈ Ly (3 * hsz j)
      · rw [mul_pow]
        exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (χ0 x) (χ1 x))).trans (uZ x hx hl)
      · rw [χout x hl, zero_mul]; simpa using Zs_nn f j x
    · have : 0 ≤ (4 + 18 * C ^ 2 * 120000) * hsz j ^ 2 * en Q (grad f) := by positivity
      linarith
  · have Lf := L2v_cont (grad_cont' hf); have Lv := L2v_cont (grad_cont' sv)
    refine (ENNReal.ofReal_le_ofReal_iff (p := en Q (grad v)) (by positivity)).1 ?_
    have pt : ∀ x ∈ Q, er (sq (grad v x)) ≤ er 4 * er (sq (grad f x)) + er (18 * (C / hsz j) ^ 2) * er (Zs f j x) := fun x hx => by
      unfold er
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (sq_nn _)) (mul_nonneg (by positivity) (Zs_nn _ _ _))]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hl : x ∈ Ly (3 * hsz j)
      · have u := uZ x hx hl
        have c : ∀ i, grad v x i ^ 2 ≤ 4 * grad f x i ^ 2 + 6 * (C / hsz j) ^ 2 * Zs f j x := fun i => by
          rw [gv]
          have s := SZ x hx hl i
          have g2 : grad χ x i ^ 2 ≤ (C / hsz j) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (χg x i) 2
          have t1 : (χ x * (grad f x i - grad S x i)) ^ 2 ≤ (grad f x i - grad S x i) ^ 2 := by
            rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (χ0 x) (χ1 x))
          have t2 : ((f x - S x) * grad χ x i) ^ 2 ≤ Zs f j x * (C / hsz j) ^ 2 := by rw [mul_pow]; exact mul_le_mul u g2 (sq_nonneg _) (Zs_nn _ _ _)
          nlinarith [sq_nonneg (χ x * (grad f x i - grad S x i) - (f x - S x) * grad χ x i), sq_nonneg (grad f x i + grad S x i)]
        unfold sq; rw [Fin.sum_univ_three, Fin.sum_univ_three]; linarith [c 0, c 1, c 2]
      · rw [gz x hl]
        have : sq (0:V) = 0 := by simp [sq]
        rw [this]; have := sq_nn (grad f x); have := Zs_nn f j x; positivity
    calc er (en Q (grad v)) = ∫⁻ x in Q, er (sq (grad v x)) := (en_er Lv).symm
      _ ≤ ∫⁻ x in Q, (er 4 * er (sq (grad f x)) + er (18 * (C / hsz j) ^ 2) * er (Zs f j x)) := setLIntegral_mono' meas_Q pt
      _ = er 4 * er (en Q (grad f)) + er (18 * (C / hsz j) ^ 2) * ∫⁻ x in Q, er (Zs f j x) := by
          rw [lintegral_add_left (((gm' hf).measurable).const_mul _), lintegral_const_mul' _ _ erT, lintegral_const_mul' _ _ erT, en_er Lf]
      _ ≤ er 4 * er (en Q (grad f)) + er (18 * (C / hsz j) ^ 2) * (er (120000 * hsz j ^ 2) * er (en Q (grad f))) := add_le_add le_rfl (mul_le_mul_left' I _)
      _ = er ((4 + 18 * C ^ 2 * 120000) * en Q (grad f)) := by
          unfold er
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; field_simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by have : 0 ≤ 120000 * en Q (grad f) := by positivity
                                            linarith)
end

/-! ## a field for the functional -/
/-- every `ζ ∈ H^{-1/2}(∂Q)` is `v ↦ ∫ J·∇v + m ∫ v`, `m = ζ(1)` -/
theorem rep_field {ζ : (V → ℝ) → ℝ} {N : ℝ} (hζ : Hm ζ N) : ∃ J, L2v Q J ∧ ∀ v, Smooth v → ζ v = ip Q J (grad v) + ζ one * ∫ x in Q, v x := by
  set m := ζ one with hm
  -- the reference functional `∫ W·∇v + m ∫ v`, `W = m x_0 e_0`
  let W : V → V := fun x => (m * x 0) • (Pi.single 0 1 : V)
  have cW : Continuous W := by fun_prop
  have LW : L2v Q W := L2v_cont cW
  have wd : ∀ η, Test Q η → ip Q W (grad η) + ∫ x in Q, m * η x = 0 := fun η hη => by
    have e1 : ip Q W (grad η) = ∫ x in Q, (fun x : V => m * x 0) x * grad η x 0 := by
      unfold ip; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show dot ((m * x 0) • (Pi.single 0 1 : V)) _ = _
      rw [dot_smul_left, dot_single, one_mul]
    have sm : Smooth fun x : V => m * x 0 := contDiff_const.mul (contDiff_apply ℝ ℝ 0)
    rw [e1, (sob_smW _ sm).weak η hη 0]
    have : ∀ x : V, grad (fun x : V => m * x 0) x 0 = m := fun x => by
      have h : HasFDerivAt (fun x : V => m * x 0) (m • (ContinuousLinearMap.proj 0 : V →L[ℝ] ℝ)) x := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt).const_mul m
      unfold grad; rw [h.fderiv]; simp
    simp only [this]; ring
  have hτ := HmUD LW (L2s_cont (continuous_const (y := m))) wd
  set τ : (V → ℝ) → ℝ := fun u => ip Q W (gr u) + ∫ x in Q, m * u x
  have τf : ∀ v, Smooth v → τ v = ip Q W (grad v) + m * ∫ x in Q, v x := fun v hv => by
    show ip Q W (gr v) + _ = _; rw [ip_gr' (sob_smW v hv), integral_const_mul]
  have τ1 : τ one = m := by
    rw [τf one contDiff_const, ip_grad_one]
    have : ∫ x in Q, one x = 1 := by unfold one; rw [setIntegral_const, volQ]; simp
    rw [this]; ring
  obtain ⟨w, p, hw, hp, _, _⟩ := E_11_proof _ _ (hζ.plus (hτ.cmul (-1))) (by show ζ one + -1 * τ one = 0; rw [τ1]; ring)
  refine ⟨fun x => p x + W x, hw.gr.add LW, fun v hv => ?_⟩
  have h := hp v _ (sob_smW v hv)
  rw [τf v hv] at h
  have Lv := L2v_cont (grad_cont' hv)
  rw [ip_comm, ip_add Lv hw.gr LW, ip_comm Q _ p, ip_comm Q _ W, h]; ring
/-- the energy in the layer tends to zero -/
lemma layer {J : V → V} (hJ : L2v Q J) : Tendsto (fun j : ℕ => en Q ((Ly (3 * hsz j)).indicator J)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun j : ℕ => 3 * hsz j) atTop (𝓝 0) := by
    have : Tendsto (fun j : ℕ => ((2:ℝ) ^ j)⁻¹) atTop (𝓝 0) := by
      simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
    simpa using this.const_mul 3
  have mL : ∀ d, MeasurableSet (Ly d) := fun d => by
    have : Ly d = ⋃ i, ({x : V | x i < d} ∪ {x | 1 - d < x i}) := by ext x; simp [Ly]
    rw [this]; exact MeasurableSet.iUnion fun i => (measurableSet_lt (by fun_prop) measurable_const).union (measurableSet_lt measurable_const (by fun_prop))
  have := tendsto_integral_of_dominated_convergence (μ := volume.restrict Q) (F := fun j x => sq ((Ly (3 * hsz j)).indicator J x)) (f := fun _ => 0) (fun x => sq (J x))
    (fun j => (msq (hJ.1.indicator (mL _))).aestronglyMeasurable) hJ.isq (fun j => Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nn _)]
      by_cases h : x ∈ Ly (3 * hsz j)
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]; have := sq_nn (J x); simpa [sq] using this)
    ((ae_restrict_mem meas_Q).mono fun x hx => by
      have ev : ∀ i : Fin 3, ∀ᶠ j : ℕ in atTop, ¬(x i < 3 * hsz j ∨ 1 - 3 * hsz j < x i) := fun i => by
        filter_upwards [h0.eventually (gt_mem_nhds (hx i).1), h0.eventually (gt_mem_nhds (show 0 < 1 - x i by linarith [(hx i).2]))] with j a b
        rintro (h | h) <;> linarith
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_all.2 ev] with j hj
      rw [Set.indicator_of_notMem (show x ∉ Ly (3 * hsz j) from fun h => by obtain ⟨i, hi⟩ := h; exact hj i hi)]; simp [sq])
  simpa [en] using this
/-! ## the lemma -/
/-- **Lemma E.14** -/
theorem E_14_proof : E_14 := by
  classical
  obtain ⟨K, K0, hK⟩ := proj
  intro ζ N hζ e he
  obtain ⟨J, LJ, rep⟩ := rep_field hζ
  set m := ζ one with hm
  have h0 : Tendsto hsz atTop (𝓝 0) := by
    show Tendsto (fun j : ℕ => ((2:ℝ) ^ j)⁻¹) atTop (𝓝 0)
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
  have lim : Tendsto (fun j => Real.sqrt K * (Real.sqrt (en Q ((Ly (3 * hsz j)).indicator J)) + |m| * hsz j)) atTop (𝓝 0) := by
    have a := (Real.continuous_sqrt.tendsto 0).comp (layer LJ)
    rw [Real.sqrt_zero] at a
    simpa using (a.add (h0.const_mul |m|)).const_mul (Real.sqrt K)
  obtain ⟨j, hj⟩ := (lim.eventually (gt_mem_nhds he)).exists
  obtain ⟨φ, φs, φn, φ1, hφ⟩ := hK j
  have p4 : (0:ℝ) < 4 ^ j := by positivity
  have lin : ∀ (c : Dy j → ℝ) (s : Finset (Dy j)), W12 Q (fun x => ∑ P ∈ s, c P * φ P x) (grad fun x => ∑ P ∈ s, c P * φ P x) ∧ ζ (fun x => ∑ P ∈ s, c P * φ P x) = ∑ P ∈ s, c P * ζ (φ P) := fun c s => by
    refine ⟨sob_smW _ (ContDiff.sum fun P _ => contDiff_const.mul (φs P)), ?_⟩
    induction s using Finset.induction_on with
    | empty =>
      have := hζ.smul 0 one _ W12_one
      simp only [zero_mul] at this; simpa using this
    | insert P s hP ih =>
      rw [Finset.sum_insert hP, ← ih, ← hζ.smul _ _ _ (sob_smW _ (φs P)), ← hζ.add _ _ _ _ ((sob_smW _ (φs P)).smul (c P)) (sob_smW _ (ContDiff.sum fun P _ => contDiff_const.mul (φs P)))]
      congr 1; funext x; rw [Finset.sum_insert hP]
  have tc : ∀ f : V → ℝ, tcInt (fun P => 4 ^ j * ζ (φ P)) f = ζ fun x => ∑ P, tme f P * φ P x := fun f => by
    rw [(lin _ _).2]; unfold tcInt tme; exact Finset.sum_congr rfl fun P _ => by ring
  refine ⟨j, fun P => 4 ^ j * ζ (φ P), fun f hf => ?_, ?_, fun ν hν => ?_⟩
  · rw [tc]
    set S : V → ℝ := fun x => ∑ P, tme f P * φ P x
    have sS : Smooth S := ContDiff.sum fun P _ => contDiff_const.mul (φs P)
    obtain ⟨v, sv, v1, v2, v3, v4⟩ := hφ f hf
    have wf := sob_smW f hf; have wS := sob_smW S sS; have wv := sob_smW v sv
    -- `ζ(f - S) = ζ(v)`
    have oL : IsOpen (Ly (hsz j)) := by
      have : Ly (hsz j) = ⋃ i, ({x : V | x i < hsz j} ∪ {x | 1 - hsz j < x i}) := by ext x; simp [Ly]
      rw [this]; exact isOpen_iUnion fun i => (isOpen_lt (continuous_apply i) continuous_const).union (isOpen_lt continuous_const (continuous_apply i))
    have hp1 := hsz_pos j
    have t := near_test ((hf.sub sS).sub sv) oL (fun x hx => by
      obtain ⟨i, hi⟩ := hx.2
      exact ⟨i, hi.imp (fun h => by rw [h]; exact hp1) fun h => by rw [h]; linarith⟩) fun x hx => by
        show f x - S x - v x = 0; rw [v1 x hx, sub_self]
    have e0 := hζ.eqQ ((wf.sub wS).sub wv) (sob_smW _ t.1) fun x hx => (Set.indicator_of_mem hx (fun x => f x - S x - v x)).symm
    rw [hζ.sub' (wf.sub wS) wv, hζ.sub' wf wS, hζ.tr _ t, sub_eq_zero] at e0
    rw [e0, rep v sv]
    have H := h1_nn f (grad f)
    have eH : Real.sqrt (en Q (grad f)) ≤ h1 f (grad f) := en_le_h1 _ _
    have Lv := L2v_cont (grad_cont' sv)
    have mL : MeasurableSet (Ly (3 * hsz j)) := by
      have : Ly (3 * hsz j) = ⋃ i, ({x : V | x i < 3 * hsz j} ∪ {x | 1 - 3 * hsz j < x i}) := by ext x; simp [Ly]
      rw [this]; exact MeasurableSet.iUnion fun i => (measurableSet_lt (by fun_prop) measurable_const).union (measurableSet_lt measurable_const (by fun_prop))
    have LI : L2v Q ((Ly (3 * hsz j)).indicator J) := ⟨LJ.1.indicator mL, (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by
      by_cases h : x ∈ Ly (3 * hsz j)
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]; have := sq_nn (J x); simpa [sq] using this)).trans_lt LJ.2⟩
    have a1 : ip Q J (grad v) = ip Q ((Ly (3 * hsz j)).indicator J) (grad v) := setIntegral_congr_fun meas_Q fun x hx => by
      show dot (J x) (grad v x) = dot (Set.indicator _ J x) (grad v x)
      by_cases h : x ∈ Ly (3 * hsz j)
      · rw [Set.indicator_of_mem h]
      · rw [v2 x hx h, dot_zero, dot_zero]
    have a2 : |ip Q J (grad v)| ≤ Real.sqrt (en Q ((Ly (3 * hsz j)).indicator J)) * (Real.sqrt K * h1 f (grad f)) := by
      rw [a1]; refine (cs LI Lv).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      refine (Real.sqrt_le_sqrt v4).trans ?_
      rw [Real.sqrt_mul K0]; exact mul_le_mul_of_nonneg_left eH (Real.sqrt_nonneg _)
    have a3 : |∫ x in Q, v x| ≤ hsz j * (Real.sqrt K * h1 f (grad f)) := by
      have := css (L2s_cont (continuous_const (y := (1:ℝ)))) (L2s_cont sv.continuous)
      have o : ∫ x in Q, (1:ℝ) ^ 2 = 1 := by rw [setIntegral_const, volQ]; simp
      rw [o, Real.sqrt_one, one_mul] at this; simp only [one_mul] at this
      refine (this.trans (Real.sqrt_le_sqrt v3)).trans ?_
      rw [show K * hsz j ^ 2 * en Q (grad f) = hsz j ^ 2 * (K * en Q (grad f)) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp1.le, Real.sqrt_mul K0]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left eH (Real.sqrt_nonneg _)) hp1.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have a4 := mul_le_mul_of_nonneg_left a3 (abs_nonneg m)
    have a5 := mul_le_mul_of_nonneg_right hj.le H
    have : Real.sqrt K * (Real.sqrt (en Q ((Ly (3 * hsz j)).indicator J)) + |m| * hsz j) * h1 f (grad f) =
      Real.sqrt (en Q ((Ly (3 * hsz j)).indicator J)) * (Real.sqrt K * h1 f (grad f)) + |m| * (hsz j * (Real.sqrt K * h1 f (grad f))) := by ring
    linarith
  · rw [tc]; congr 1; funext x; simp only [tme_one, one_mul]; exact φ1 x
  · have := ν.fp; have := ν.fn
    have pos : ∀ (μ : Measure V) P, 0 ≤ ∫ x, φ P x ∂μ := fun μ P => integral_nonneg fun x => φn P x
    have tot : ∀ μ : Measure V, IsFiniteMeasure μ → μ bdryᶜ = 0 → ∑ P, ∫ x, φ P x ∂μ = (μ Set.univ).toReal := fun μ _ hμ => by
      rw [← integral_finset_sum _ fun P _ => sm_cont μ hμ (φs P).continuous]; simp only [φ1]; simp [Measure.real]
    refine ⟨?_, fun h P => mul_nonneg p4.le ?_, fun h P => mul_nonpos_of_nonneg_of_nonpos p4.le ?_⟩
    · unfold tcL1 SM.tv
      rw [← tot ν.p ν.fp ν.sp, ← tot ν.n ν.fn ν.sn, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun P _ => ?_
      rw [abs_mul, abs_of_pos p4, mul_div_cancel_left₀ _ p4.ne', hν _ (φs P)]
      have a := pos ν.p P; have b := pos ν.n P
      unfold SM.int; rw [abs_le]; constructor <;> linarith
    · rw [hν _ (φs P)]; unfold SM.int; rw [h]; simpa using pos ν.p P
    · rw [hν _ (φs P)]; unfold SM.int; rw [h]; simpa using pos ν.n P
end FHE
#print axioms FHE.E_14_proof
