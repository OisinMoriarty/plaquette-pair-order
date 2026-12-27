/-
FH.ER_CmpBase: tools for the comparison of the Part E statements with the versions used in Parts D and F:
tiles of `FH.Core` against the squares of `E_Defs`; the Jordan decomposition of a difference of two measures on `∂Q`; extension of a bounded
functional from smooth functions to `H¹(Q)`.
-/
import FH.Core
import FH.ER_Sob
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Analysis.Calculus.ContDiff.Operations
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE

/-! ## Tiles -/
def fc : Face → FH.Face
  | (0, false) => .x1lo | (0, true) => .x1hi | (1, false) => .x2lo | (1, true) => .x2hi | (2, false) => .tlo | (2, true) => .thi
def fc' : FH.Face → Face
  | .x1lo => (0, false) | .x1hi => (0, true) | .x2lo => (1, false) | .x2hi => (1, true) | .tlo => (2, false) | .thi => (2, true)
theorem fc_fc' (f : FH.Face) : fc (fc' f) = f := by cases f <;> rfl
theorem fc'_fc (a : Face) : fc' (fc a) = a := by
  obtain ⟨i, b⟩ := a; fin_cases i <;> cases b <;> rfl
/-- the tile of `Core` with the same face and indices -/
def tl {j : ℕ} (P : Dy j) : FH.Tile := ⟨fc P.1, j, P.2 0, P.2 1⟩
/-- valid indices -/
def Vld (T : FH.Tile) : Prop := T.k1 < 2 ^ T.j ∧ T.k2 < 2 ^ T.j
def ut (T : FH.Tile) (h : Vld T) : Dy T.j := (fc' T.f, ![⟨T.k1, h.1⟩, ⟨T.k2, h.2⟩])
theorem tl_ut (T : FH.Tile) (h : Vld T) : tl (ut T h) = T := by
  obtain ⟨f, j, a, b⟩ := T; simp [tl, ut, fc_fc']
theorem tl_vld {j : ℕ} (P : Dy j) : Vld (tl P) := ⟨(P.2 0).2, (P.2 1).2⟩
theorem ut_tl {j : ℕ} (P : Dy j) : ut (tl P) (tl_vld P) = P := by
  refine Prod.ext (fc'_fc _) (funext fun i => ?_)
  fin_cases i <;> rfl
theorem tl_inj {j : ℕ} : Function.Injective (tl : Dy j → FH.Tile) := fun P P' h => by
  have h1 : fc P.1 = fc P'.1 := congrArg FH.Tile.f h
  have h2 : (P.2 0 : ℕ) = P'.2 0 := congrArg FH.Tile.k1 h
  have h3 : (P.2 1 : ℕ) = P'.2 1 := congrArg FH.Tile.k2 h
  refine Prod.ext ?_ (funext fun i => ?_)
  · rw [← fc'_fc P.1, h1, fc'_fc]
  · fin_cases i
    · exact Fin.ext h2
    · exact Fin.ext h3
theorem mem_ta {j : ℕ} {T : FH.Tile} : T ∈ FH.tilesAt j ↔ T.j = j ∧ T.k1 < 2 ^ j ∧ T.k2 < 2 ^ j := by
  obtain ⟨f, i, a, b⟩ := T
  simp only [FH.tilesAt, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range, Prod.exists, FH.Tile.mk.injEq]
  constructor
  · rintro ⟨f, x, y, ⟨h1, h2⟩, rfl, rfl, rfl, rfl⟩; exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, h1, h2⟩; exact ⟨f, a, b, ⟨h1, h2⟩, rfl, rfl, rfl, rfl⟩
theorem sum_ta {M : Type} [AddCommMonoid M] (j : ℕ) (g : FH.Tile → M) : ∑ T ∈ FH.tilesAt j, g T = ∑ P : Dy j, g (tl P) := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) (g := tl) (f := g) fun P _ P' _ h => tl_inj h]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext T; rw [mem_ta, Finset.mem_image]; constructor
  · rintro ⟨rfl, h1, h2⟩; exact ⟨ut T ⟨h1, h2⟩, Finset.mem_univ _, tl_ut T _⟩
  · rintro ⟨P, _, rfl⟩; exact ⟨rfl, tl_vld P⟩
def toF (l : FH.Tile → ℝ) : Flux := fun _ P => l (tl P)
open Classical in
def fromF (l : Flux) : FH.Tile → ℝ := fun T => if h : Vld T then l T.j (ut T h) else 0
theorem toF_fromF (l : Flux) : toF (fromF l) = l := by
  funext j P; unfold toF fromF; rw [dif_pos (tl_vld P)]; exact congrArg (l j) (ut_tl P)
/-- the four children -/
theorem sum_children {j : ℕ} (P : Dy j) (g : FH.Tile → ℝ) : (∑ P' : Dy (j + 1), if par P' = P then g (tl P') else 0) =
    ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, g ⟨fc P.1, j + 1, 2 * P.2 0 + a, 2 * P.2 1 + b⟩ := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_product']
  have hlt : ∀ (i : Fin 2) (a : ℕ), a < 2 → 2 * (P.2 i : ℕ) + a < 2 ^ (j + 1) := fun i a ha => by have := (P.2 i).2; rw [pow_succ]; omega
  symm
  refine Finset.sum_bij (fun (x : ℕ × ℕ) hx => ((P.1, ![⟨2 * P.2 0 + x.1, hlt 0 _ (Finset.mem_range.1 (Finset.mem_product.1 hx).1)⟩,
    ⟨2 * P.2 1 + x.2, hlt 1 _ (Finset.mem_range.1 (Finset.mem_product.1 hx).2)⟩]) : Dy (j + 1))) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hx
    have ha := Finset.mem_range.1 (Finset.mem_product.1 hx).1; have hb := Finset.mem_range.1 (Finset.mem_product.1 hx).2
    simp only at ha hb
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Prod.ext rfl (funext fun i => Fin.ext ?_)⟩
    fin_cases i
    · change (2 * (P.2 0 : ℕ) + a) / 2 = P.2 0; omega
    · change (2 * (P.2 1 : ℕ) + b) / 2 = P.2 1; omega
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
    have h1 := congrArg Prod.snd h
    have h2 := congrArg Fin.val (congrFun h1 0); have h3 := congrArg Fin.val (congrFun h1 1)
    simp at h2 h3; simp [h2, h3]
  · intro P' hP'
    have h := (Finset.mem_filter.1 hP').2
    have h1 : P'.1 = P.1 := congrArg Prod.fst h
    have h2 : ∀ i, (P'.2 i : ℕ) / 2 = P.2 i := fun i => congrArg Fin.val (congrFun (congrArg Prod.snd h) i)
    refine ⟨((P'.2 0 : ℕ) % 2, (P'.2 1 : ℕ) % 2), Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ two_pos), Finset.mem_range.2 (Nat.mod_lt _ two_pos)⟩, ?_⟩
    refine Prod.ext h1.symm (funext fun i => Fin.ext ?_)
    fin_cases i
    · change 2 * (P.2 0 : ℕ) + (P'.2 0 : ℕ) % 2 = P'.2 0; have := h2 0; omega
    · change 2 * (P.2 1 : ℕ) + (P'.2 1 : ℕ) % 2 = P'.2 1; have := h2 1; omega
  · rintro ⟨a, b⟩ _; rfl

/-! ## Jordan decomposition -/
theorem sm_cont (μ : Measure V) [IsFiniteMeasure μ] (hs : μ bdryᶜ = 0) {f : V → ℝ} (h : Continuous f) : Integrable f μ := by
  have h1 : μ.restrict (Set.Icc 0 1) = μ := Measure.restrict_eq_self_of_ae_mem ((measure_eq_zero_iff_ae_notMem.1 hs).mono fun x hx => by
    have hx' := (not_not.1 hx).1; exact ⟨fun i => (hx' i).1, fun i => (hx' i).2⟩)
  rw [← h1]; exact h.integrableOn_Icc
/-- a difference of two finite measures on `∂Q` as an `SM`, with no larger variation -/
theorem jordan (μ₁ μ₂ : Measure V) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (h1 : μ₁ bdryᶜ = 0) (h2 : μ₂ bdryᶜ = 0) :
    ∃ ν : SM, (∀ f, Continuous f → ν.int f = (∫ x, f x ∂μ₁) - ∫ x, f x ∂μ₂) ∧ ν.tv ≤ (μ₁ Set.univ).toReal + (μ₂ Set.univ).toReal ∧
      (μ₂ = 0 → ν.n = 0) ∧ (μ₁ = 0 → ν.p = 0) := by
  obtain ⟨s, hs, hs1, hs2⟩ := hahn_decomposition μ₁ μ₂
  have le1 : μ₂.restrict s ≤ μ₁.restrict s := Measure.le_iff.2 fun A hA => by
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]; exact hs1 _ (hA.inter hs) Set.inter_subset_right
  have le2 : μ₁.restrict sᶜ ≤ μ₂.restrict sᶜ := Measure.le_iff.2 fun A hA => by
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]; exact hs2 _ (hA.inter hs.compl) Set.inter_subset_right
  set p := μ₁.restrict s - μ₂.restrict s with hp
  set n := μ₂.restrict sᶜ - μ₁.restrict sᶜ with hn
  have e1 : p + μ₂.restrict s = μ₁.restrict s := Measure.sub_add_cancel_of_le le1
  have e2 : n + μ₁.restrict sᶜ = μ₂.restrict sᶜ := Measure.sub_add_cancel_of_le le2
  have p1 : p ≤ μ₁.restrict s := Measure.sub_le
  have n1 : n ≤ μ₂.restrict sᶜ := Measure.sub_le
  have p2 : p ≤ μ₁ := p1.trans Measure.restrict_le_self
  have n2 : n ≤ μ₂ := n1.trans Measure.restrict_le_self
  have fp : IsFiniteMeasure p := isFiniteMeasure_of_le μ₁ p2
  have fn : IsFiniteMeasure n := isFiniteMeasure_of_le μ₂ n2
  have sp : p bdryᶜ = 0 := le_antisymm ((p2 _).trans h1.le) (zero_le _)
  have sn : n bdryᶜ = 0 := le_antisymm ((n2 _).trans h2.le) (zero_le _)
  have sing : p ⟂ₘ n := by
    refine ⟨sᶜ, hs.compl, ?_, ?_⟩
    · refine le_antisymm ((p1 _).trans ?_) (zero_le _); rw [Measure.restrict_apply hs.compl]; simp
    · rw [compl_compl]; refine le_antisymm ((n1 _).trans ?_) (zero_le _); rw [Measure.restrict_apply hs]; simp
  refine ⟨⟨p, n, fp, fn, sp, sn, sing⟩, fun f hf => ?_, ?_, fun h => ?_, fun h => ?_⟩
  · have i1 := sm_cont μ₁ h1 hf; have i2 := sm_cont μ₂ h2 hf
    have q1 : ∫ x, f x ∂μ₁ = (∫ x, f x ∂p) + (∫ x in s, f x ∂μ₂) + ∫ x in sᶜ, f x ∂μ₁ := by
      rw [← integral_add_measure (sm_cont p sp hf) i2.restrict, e1, integral_add_compl hs i1]
    have q2 : ∫ x, f x ∂μ₂ = (∫ x, f x ∂n) + (∫ x in sᶜ, f x ∂μ₁) + ∫ x in s, f x ∂μ₂ := by
      rw [← integral_add_measure (sm_cont n sn hf) i1.restrict, e2, add_comm, integral_add_compl hs i2]
    unfold SM.int; simp only; rw [q1, q2]; ring
  · unfold SM.tv; simp only
    exact add_le_add (ENNReal.toReal_mono (measure_ne_top _ _) (p2 _)) (ENNReal.toReal_mono (measure_ne_top _ _) (n2 _))
  · exact le_antisymm (n2.trans h.le) (Measure.zero_le _)
  · exact le_antisymm (p2.trans h.le) (Measure.zero_le _)

/-! ## Extension from smooth functions -/
theorem Smooth.add' {f g : V → ℝ} (h : Smooth f) (h' : Smooth g) : Smooth fun x => f x + g x := ContDiff.add h h'
theorem Smooth.cmul {f : V → ℝ} (h : Smooth f) (c : ℝ) : Smooth fun x => c * f x := contDiff_const.mul h
theorem Smooth.sub' {f g : V → ℝ} (h : Smooth f) (h' : Smooth g) : Smooth fun x => f x - g x := ContDiff.sub h h'
theorem h1_congr {u v : V → ℝ} {p r : V → V} (h : ∀ x ∈ Q, u x = v x) (h' : ∀ᵐ x ∂volume.restrict Q, p x = r x) : h1 u p = h1 v r := by
  unfold h1 en
  have e1 : ∫ x in Q, u x ^ 2 = ∫ x in Q, v x ^ 2 := setIntegral_congr_fun meas_Q fun x hx => by simp only [h x hx]
  have e2 : ∫ x in Q, sq (p x) = ∫ x in Q, sq (r x) := integral_congr_ae (h'.mono fun x hx => by simp only [hx])
  rw [e1, e2]
theorem h1_nn (u : V → ℝ) (p : V → V) : 0 ≤ h1 u p := Real.sqrt_nonneg _
theorem h1_smul {u : V → ℝ} {p : V → V} (c : ℝ) : h1 (fun x => c * u x) (fun x => c • p x) = |c| * h1 u p := by
  unfold h1 en
  simp only [mul_pow, sq_smul]
  rw [integral_const_mul, integral_const_mul, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
/-- triangle inequality for the `H¹` norm -/
theorem h1_tri {u v : V → ℝ} {p r : V → V} (hu : W12 Q u p) (hv : W12 Q v r) : h1 (fun x => u x + v x) (fun x => p x + r x) ≤ h1 u p + h1 v r := by
  have q : ∀ (w : V → ℝ) (s : V → V), 0 ≤ (∫ x in Q, w x ^ 2) + en Q s := fun w s => add_nonneg (integral_nonneg fun _ => sq_nonneg _) (en_nn _ _)
  -- for `t > 0`
  have key : ∀ t > 0, h1 (fun x => u x + v x) (fun x => p x + r x) ^ 2 ≤ (1 + t) * h1 u p ^ 2 + (1 + t⁻¹) * h1 v r ^ 2 := by
    intro t ht
    unfold h1
    rw [Real.sq_sqrt (q _ _), Real.sq_sqrt (q _ _), Real.sq_sqrt (q _ _)]
    have yg : ∀ a b : ℝ, (a + b) ^ 2 ≤ (1 + t) * a ^ 2 + (1 + t⁻¹) * b ^ 2 := fun a b => by
      have : (1 + t) * a ^ 2 + (1 + t⁻¹) * b ^ 2 - (a + b) ^ 2 = (t * a - b) ^ 2 / t := by field_simp; ring
      have h2 : 0 ≤ (t * a - b) ^ 2 / t := by positivity
      linarith
    have i1 : ∫ x in Q, (u x + v x) ^ 2 ≤ (1 + t) * (∫ x in Q, u x ^ 2) + (1 + t⁻¹) * ∫ x in Q, v x ^ 2 := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hu.fn.isq.const_mul _) (hv.fn.isq.const_mul _)]
      exact integral_mono (hu.fn.add hv.fn).isq ((hu.fn.isq.const_mul _).add (hv.fn.isq.const_mul _)) fun x => yg _ _
    have i2 : en Q (fun x => p x + r x) ≤ (1 + t) * en Q p + (1 + t⁻¹) * en Q r := by
      unfold en
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hu.gr.isq.const_mul _) (hv.gr.isq.const_mul _)]
      refine integral_mono (hu.gr.add hv.gr).isq ((hu.gr.isq.const_mul _).add (hv.gr.isq.const_mul _)) fun x => ?_
      unfold sq; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => yg _ _
    linarith
  set a := h1 u p; set b := h1 v r
  have ha : 0 ≤ a := h1_nn _ _
  have hb : 0 ≤ b := h1_nn _ _
  refine le_of_forall_pos_le_add fun ε hε => abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h1 := key ((b + ε / 2) / (a + ε / 2)) (by positivity)
  refine h1.trans ?_
  have e1 : (1 + (b + ε / 2) / (a + ε / 2)) * a ^ 2 ≤ (a + b + ε) * (a + ε / 2) := by
    have : 1 + (b + ε / 2) / (a + ε / 2) = (a + b + ε) / (a + ε / 2) := by field_simp; ring
    rw [this, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : a ^ 2 ≤ (a + ε / 2) * (a + ε / 2) := by nlinarith
    calc _ ≤ (a + b + ε) * ((a + ε / 2) * (a + ε / 2)) := by gcongr
      _ = _ := by ring
  have e2 : (1 + ((b + ε / 2) / (a + ε / 2))⁻¹) * b ^ 2 ≤ (a + b + ε) * (b + ε / 2) := by
    have : 1 + ((b + ε / 2) / (a + ε / 2))⁻¹ = (a + b + ε) / (b + ε / 2) := by field_simp; ring
    rw [this, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : b ^ 2 ≤ (b + ε / 2) * (b + ε / 2) := by nlinarith
    calc _ ≤ (a + b + ε) * ((b + ε / 2) * (b + ε / 2)) := by gcongr
      _ = _ := by ring
  nlinarith
/-- a bounded linear functional on smooth functions that vanishes on `C_c^∞(Q)` extends to `H^{-1/2}` with the same bound -/
theorem Hm_ext (S : Sob) {L : (V → ℝ) → ℝ} {N : ℝ} (hN : 0 ≤ N) (hadd : ∀ f g, Smooth f → Smooth g → L (fun x => f x + g x) = L f + L g)
    (hsm : ∀ c f, Smooth f → L (fun x => c * f x) = c * L f) (hb : ∀ f, Smooth f → |L f| ≤ N * h1 f (grad f)) (ht : ∀ η, Test Q η → L η = 0) :
    ∃ ℓ, Hm ℓ N ∧ ∀ f, Smooth f → ℓ f = L f := by
  classical
  have hsub : ∀ f g, Smooth f → Smooth g → L (fun x => f x - g x) = L f - L g := fun f g hf hg => by
    have h1 := hadd f (fun x => -1 * g x) hf (hg.cmul _)
    rw [hsm (-1) g hg] at h1
    have e : (fun x => f x - g x) = fun x => f x + -1 * g x := by funext x; ring
    rw [e, h1]; ring
  -- approximating sequences
  have happ : ∀ u, (∃ p, W12 Q u p) → ∃ f : ℕ → V → ℝ, (∀ n, Smooth (f n)) ∧ ∀ n : ℕ, h1 (fun x => f n x - u x) (fun x => grad (f n) x - gr u x) < 1 / ((n : ℝ) + 1) := by
    rintro u ⟨p, hu⟩
    choose f hf hf' using fun n : ℕ => S.dens u (gr u) (gr_ok hu) (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨f, hf, hf'⟩
  -- key estimate: a smooth `f` close to `u`, another `g` close to `v`
  have key : ∀ {u p f g} {a b : ℝ}, W12 Q u p → Smooth f → Smooth g → h1 (fun x => f x - u x) (fun x => grad f x - p x) ≤ a → h1 (fun x => g x - u x) (fun x => grad g x - p x) ≤ b →
      |L f - L g| ≤ N * (a + b) := by
    intro u p f g a b hu hf hg h1' h2'
    rw [← hsub f g hf hg]
    refine (hb _ (hf.sub' hg)).trans (mul_le_mul_of_nonneg_left ?_ hN)
    have t := h1_tri ((S.smW f hf).sub hu) (((S.smW g hg).sub hu).smul (-1))
    rw [h1_smul] at t
    have e : h1 (fun x => f x - g x) (grad fun x => f x - g x) = h1 (fun x => (f x - u x) + -1 * (g x - u x)) (fun x => (grad f x - p x) + (-1:ℝ) • (grad g x - p x)) := by
      refine h1_congr (fun x _ => by ring) ?_
      filter_upwards [S.uniq _ _ _ (S.smW _ (hf.sub' hg)) ((S.smW f hf).sub (S.smW g hg))] with x hx
      rw [hx]; funext i; simp
    rw [e]; refine t.trans ?_
    norm_num; exact add_le_add h1' h2'
  set ℓ : (V → ℝ) → ℝ := fun u => if h : ∃ p, W12 Q u p then limUnder atTop fun n => L ((happ u h).choose n) else 0 with hℓ
  have hlim : ∀ {u p}, W12 Q u p → ∀ {f a}, Smooth f → h1 (fun x => f x - u x) (fun x => grad f x - p x) ≤ a → |ℓ u - L f| ≤ N * a := by
    intro u p hu f a hf hfa
    have hex : ∃ p, W12 Q u p := ⟨p, hu⟩
    obtain ⟨s1, s2⟩ := (happ u hex).choose_spec
    set s := (happ u hex).choose
    have s2' : ∀ n : ℕ, h1 (fun x => s n x - u x) (fun x => grad (s n) x - p x) ≤ 1 / ((n : ℝ) + 1) := fun n => by
      refine le_of_eq_of_le (h1_congr (fun _ _ => rfl) ?_) (s2 n).le
      filter_upwards [S.uniq u _ _ (gr_ok hu) hu] with x hx; rw [hx]
    have hc : ∃ y, Tendsto (fun n => L (s n)) atTop (𝓝 y) := by
      refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 (fun n : ℕ => N * (1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1))) (fun n m k hn hm => ?_) ?_)
      · rw [Real.dist_eq]
        have m1 : ∀ i : ℕ, k ≤ i → 1 / ((i : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := fun i hi => by
          have : (k : ℝ) ≤ i := by exact_mod_cast hi
          gcongr
        exact key hu (s1 n) (s1 m) ((s2' n).trans (m1 n hn)) ((s2' m).trans (m1 m hm))
      · have := ((tendsto_one_div_add_atTop_nhds_zero_nat ).add (tendsto_one_div_add_atTop_nhds_zero_nat )).const_mul N
        simpa using this
    have h2 : Tendsto (fun n => L (s n)) atTop (𝓝 (ℓ u)) := by
      have : ℓ u = limUnder atTop fun n => L (s n) := by simp only [hℓ]; rw [dif_pos hex]
      rw [this]; exact tendsto_nhds_limUnder hc
    have h3 : Tendsto (fun n : ℕ => N * (1 / ((n : ℝ) + 1) + a)) atTop (𝓝 (N * (0 + a))) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat ).add_const a).const_mul N
    have h4 := le_of_tendsto_of_tendsto' (h2.sub_const (L f)).abs h3 fun n => key hu (s1 n) hf (s2' n) hfa
    simpa using h4
  have hext : ∀ f, Smooth f → ℓ f = L f := fun f hf => by
    have h1 := hlim (S.smW f hf) hf (a := 0) (le_of_eq (by simp [h1, en, sq]))
    rw [mul_zero] at h1; exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)
  -- smooth approximations with error `ε`
  have ap : ∀ {u p}, W12 Q u p → ∀ ε > 0, ∃ f, Smooth f ∧ h1 (fun x => f x - u x) (fun x => grad f x - p x) ≤ ε ∧ |ℓ u - L f| ≤ N * ε := fun hu ε hε => by
    obtain ⟨f, hf, hf'⟩ := S.dens _ _ hu ε hε
    exact ⟨f, hf, hf'.le, hlim hu hf hf'.le⟩
  have zero_of : ∀ {x K : ℝ}, 0 ≤ K → (∀ ε > 0, |x| ≤ K * ε) → x = 0 := fun {x K} hK h => by
    by_contra hx
    have h1 := h (|x| / (2 * (K + 1))) (by have := abs_pos.2 hx; positivity)
    have h2 : K * (|x| / (2 * (K + 1))) ≤ |x| / 2 := by
      have : K * (|x| / (2 * (K + 1))) = |x| / 2 * (K / (K + 1)) := by field_simp
      rw [this]; have : K / (K + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith [abs_nonneg x]
    have := abs_pos.2 hx; linarith
  refine ⟨ℓ, ⟨hN, fun u p v r hu hv => ?_, fun c u p hu => ?_, fun u p hu => ?_, fun η hη => by rw [hext η hη.1, ht η hη]⟩, hext⟩
  · refine sub_eq_zero.1 (zero_of (K := 4 * N) (by positivity) fun ε hε => ?_)
    obtain ⟨f, hf, h1', h2⟩ := ap hu ε hε
    obtain ⟨g, hg, h3, h4⟩ := ap hv ε hε
    have h5 : h1 (fun x => (f x + g x) - (u x + v x)) (fun x => grad (fun x => f x + g x) x - (p x + r x)) ≤ 2 * ε := by
      have t := h1_tri ((S.smW f hf).sub hu) ((S.smW g hg).sub hv)
      refine le_trans (le_of_eq (h1_congr (fun x _ => by ring) ?_)) (t.trans (by linarith))
      filter_upwards [S.uniq _ _ _ (S.smW _ (hf.add' hg)) ((S.smW f hf).add (S.smW g hg))] with x hx
      rw [hx]; abel
    have h6 := hlim (hu.add hv) (hf.add' hg) h5
    rw [hadd f g hf hg] at h6
    rw [abs_le] at h2 h4 h6 ⊢
    constructor <;> nlinarith
  · refine sub_eq_zero.1 (zero_of (K := 2 * |c| * N) (by positivity) fun ε hε => ?_)
    obtain ⟨f, hf, h1', h2⟩ := ap hu ε hε
    have h5 : h1 (fun x => c * f x - c * u x) (fun x => grad (fun x => c * f x) x - c • p x) ≤ |c| * ε := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1' (abs_nonneg c))
      rw [← h1_smul]
      refine h1_congr (fun x _ => by ring) ?_
      filter_upwards [S.uniq _ _ _ (S.smW _ (hf.cmul c)) ((S.smW f hf).smul c)] with x hx
      rw [hx, smul_sub]
    have h6 := hlim (hu.smul c) (hf.cmul c) h5
    rw [hsm c f hf] at h6
    have h7 : |c * ℓ u - c * L f| ≤ |c| * (N * ε) := by rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    rw [abs_le] at h6 h7 ⊢
    constructor <;> nlinarith
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨f, hf, h1', h2⟩ := ap hu (δ / (2 * (N + 1))) (by positivity)
    have t := h1_tri ((S.smW f hf).sub hu) hu
    have e : h1 (fun x => f x - u x + u x) (fun x => grad f x - p x + p x) = h1 f (grad f) := h1_congr (fun x _ => by ring) (Eventually.of_forall fun x => by abel)
    rw [e] at t
    have h3 := (hb f hf).trans (mul_le_mul_of_nonneg_left t hN)
    have h4 : N * (δ / (2 * (N + 1))) ≤ δ / 2 := by
      have : N * (δ / (2 * (N + 1))) = δ / 2 * (N / (N + 1)) := by field_simp
      rw [this]; have : N / (N + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left h1' hN
    have e2 : ℓ u = (ℓ u - L f) + L f := by ring
    rw [e2]; refine (abs_add_le _ _).trans ?_
    nlinarith
#print axioms sum_children
#print axioms jordan
#print axioms Hm_ext
end FHE
