/-
FH.BR_PM: an INSTANCE of the abstract path model `PM` of FH.C_Defs, with a proof that `Mod`, `Input0`, `Start` (stage 0) hold together, for every
admissible list of constants with `C_v ≥ 27`, `C_n ≥ 30`, every threshold and arbitrarily large volume. So the hypotheses of the
statements of Part C are consistent and not vacuous at stage 0.
The model: `n³` unit cells with sup distance (a box; `PM` sees the torus through the number `per` only), one two-state variable per cell, counting measure, density `e^{y₂N}`,
`N` = number of occupied cells (the time integral of the occupation is the model for it), cubes = balls with one deterministic trial, admission always.
It is NOT the path model of the text: no moves (`Ko = 0`), no pins, no failed test, `plain` and `net = 0` always. What a true instance needs from
Part A is listed at the end. Also `CutR`: `Cut` with the missing clause that `w^{out}` is a function of the exterior record. 
-/
import FH.C_Cite
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.BR
open FH FH.B FH.C Classical

/-- **Clause missing in `Cut`**: the exterior density is read off the exterior record. Without it `(wi, wo) = (1, w)` is allowed, and the
fraction (C9) no longer cancels the density of the trial cube in the sum over exteriors (l. 1068, proof of C.5). -/
structure CutR (M : PM) (g : ℝ) : Prop extends Cut M g where
  wo_ext : ∀ Q y ω ω' G G', M.ext Q ω G = M.ext Q ω' G' → M.wo Q y ω = M.wo Q y ω'

/-! ### cells -/
abbrev Cel (n : ℕ) := Fin 3 → Fin n
variable {n : ℕ}
def dN (x y : Cel n) : ℕ := Finset.univ.sup fun i => ((x i : ℤ) - y i).natAbs
theorem dN_le {x y : Cel n} {k : ℕ} : dN x y ≤ k ↔ ∀ i, ((x i : ℤ) - y i).natAbs ≤ k := by simp [dN, Finset.sup_le_iff]
theorem dN_i (x y : Cel n) (i : Fin 3) : ((x i : ℤ) - y i).natAbs ≤ dN x y := dN_le.1 le_rfl i
theorem dN_self (x : Cel n) : dN x x = 0 := by have : dN x x ≤ 0 := dN_le.2 fun i => by simp
                                               omega
theorem dN_symm (x y : Cel n) : dN x y = dN y x :=
  le_antisymm (dN_le.2 fun i => by have := dN_i y x i; omega) (dN_le.2 fun i => by have := dN_i x y i; omega)
theorem dN_tri (x y z : Cel n) : dN x z ≤ dN x y + dN y z :=
  dN_le.2 fun i => by have := dN_i x y i; have := dN_i y z i; omega
def bl (a : Cel n) (ρ : ℝ) : Finset (Cel n) := Finset.univ.filter fun z => (dN a z : ℝ) ≤ ρ
theorem mem_bl {a z : Cel n} {ρ : ℝ} : z ∈ bl a ρ ↔ (dN a z : ℝ) ≤ ρ := by simp [bl]

/-- one step towards the centre -/
theorem step_in (a z : Cel n) (h : dN a z ≠ 0) : ∃ z', dN z z' ≤ 1 ∧ dN a z' < dN a z := by
  let z' : Cel n := fun i => if h1 : (z i : ℕ) < a i then ⟨z i + 1, by have := (a i).2; omega⟩
    else if h2 : (a i : ℕ) < z i then ⟨z i - 1, by have := (z i).2; omega⟩ else z i
  refine ⟨z', dN_le.2 fun i => ?_, ?_⟩
  · simp only [z']; split_ifs <;> simp <;> omega
  · have : dN a z' ≤ dN a z - 1 := dN_le.2 fun i => by
      have := dN_i a z i
      simp only [z']; split_ifs <;> simp <;> omega
    omega
theorem path_in (a : Cel n) (X : Finset (Cel n)) (hX : ∀ z ∈ X, ∀ z', dN a z' ≤ dN a z → z' ∈ X) : ∀ (k : ℕ) (z : Cel n), z ∈ X → dN a z ≤ k →
    Relation.ReflTransGen (fun u v => v ∈ X ∧ dN u v ≤ 1) z a ∧ Relation.ReflTransGen (fun u v => v ∈ X ∧ dN u v ≤ 1) a z
  | k, z, hz, hk => by
    by_cases h : dN a z = 0
    · have : a = z := by funext i; have := dN_i a z i; ext; omega
      subst this; exact ⟨.refl, .refl⟩
    · obtain ⟨z', h1, h2⟩ := step_in a z h
      have hz' := hX z hz z' h2.le
      cases k with
      | zero => omega
      | succ k =>
        obtain ⟨p, q⟩ := path_in a X hX k z' hz' (by omega)
        exact ⟨.head ⟨hz', h1⟩ p, q.tail ⟨hz, by rw [dN_symm]; exact h1⟩⟩

theorem bl_card (a : Cel n) {ρ : ℝ} (hρ : 1 ≤ ρ) : ((bl a ρ).card : ℝ) ≤ 27 * ρ ^ 3 := by
  have h1 : (bl a ρ).card ≤ (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(⌊ρ⌋₊ : ℤ)) ⌊ρ⌋₊).card := by
    refine Finset.card_le_card_of_injOn (fun z i => (z i : ℤ) - a i) (fun z hz => ?_) fun z _ z' _ h => ?_
    · rw [Finset.mem_coe, Fintype.mem_piFinset]; intro i
      have : dN a z ≤ ⌊ρ⌋₊ := Nat.le_floor (mem_bl.1 hz)
      have := dN_i a z i
      rw [Finset.mem_Icc]; show -(⌊ρ⌋₊ : ℤ) ≤ (z i : ℤ) - a i ∧ (z i : ℤ) - a i ≤ ⌊ρ⌋₊; constructor <;> omega
    · funext i; have := congrFun h i; simp only at this; ext; omega
  rw [Fintype.card_piFinset] at h1
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  have h2 : ((⌊ρ⌋₊ : ℤ) + 1 - -(⌊ρ⌋₊ : ℤ)).toNat = 2 * ⌊ρ⌋₊ + 1 := by omega
  rw [h2] at h1
  have h3 : ((2 * ⌊ρ⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * ρ := by push_cast; linarith [Nat.floor_le (show 0 ≤ ρ by linarith)]
  calc ((bl a ρ).card : ℝ) ≤ ((2 * ⌊ρ⌋₊ + 1 : ℕ) : ℝ) ^ 3 := by exact_mod_cast h1
    _ ≤ (3 * ρ) ^ 3 := by gcongr
    _ = _ := by ring

/-! ### the model -/
abbrev Hs (n : ℕ) := Cel n → Bool
def cs (Q : Cel n × ℕ) : Finset (Cel n) := bl Q.1 ((Q.2 : ℝ) / 2)
/-- the history off `X` -/
def mask (X : Finset (Cel n)) (ω : Hs n) : Hs n := fun z => if z ∈ X then false else ω z
def occ (X : Finset (Cel n)) (ω : Hs n) : ℕ := (X.filter fun z => ω z = true).card
/-- histories that agree with `e` off `X` -/
def glued (X : Finset (Cel n)) (e : Hs n) : Set (Hs n) := {ω | mask X ω = mask X e}
def bar (hn : 0 < n) (S : Finset (Cel n)) : Cel n := if h : S.Nonempty then h.choose else fun _ => ⟨0, hn⟩

/-- the instance; `mu` = counting measure, not normalised -/
@[reducible] def pm (n : ℕ) (hn : 0 < n) : PM where
  Cell := Cel n
  dist x y := dN x y
  touch x y := dN x y ≤ 1
  Pt := Cel n
  B := bl
  bary := bar hn
  per := n
  Hist := Hs n
  hM := ⊤
  Mk := Cel n
  mcell := id
  isSrc _ := False
  kE G := G.card
  mu _ _ := @Measure.count _ ⊤
  w y ω := Complex.exp (y 2 * occ Finset.univ ω)
  Ko _ _ := 0
  pins _ _ := 0
  Cb := Cel n × ℕ
  bM := ⊤
  cells := cs
  side Q := Q.2
  depth Q z := (Q.2 : ℝ) / 2 - dN Q.1 z
  Ext := Hs n × Finset (Cel n)
  eM := ⊤
  ext Q ω G := (mask (cs Q) ω, G.filter fun z => z ∉ cs Q)
  ker _ Q _ e := (@Measure.count _ ⊤).restrict (glued (cs Q) e.1)
  wi Q y ω := Complex.exp (y 2 * occ (cs Q) ω)
  wo Q y ω := Complex.exp (y 2 * occ (Finset.univ \ cs Q) ω)
  net _ _ := 0
  plain _ _ := True
  adm _ _ _ := True
  Conv := Unit
  law _ a R := @Measure.dirac _ ⊤ (a, ⌈R⌉₊)
  nT _ _ := 1

def ag {n : ℕ} (X : Finset (Cel n)) (ω ω' : Hs n) : Prop := ∀ z ∈ X, ω z = ω' z

theorem mask_eq {X : Finset (Cel n)} {ω ω' : Hs n} : mask X ω = mask X ω' ↔ ∀ z ∉ X, ω z = ω' z := by
  constructor
  · intro h z hz; have := congrFun h z; simpa [mask, hz] using this
  · intro h; funext z; unfold mask; split
    · rfl
    · next hz => exact h z hz
theorem mask_mask (X : Finset (Cel n)) (ω : Hs n) : mask X (mask X ω) = mask X ω := by funext z; unfold mask; split <;> rfl
theorem occ_split (X : Finset (Cel n)) (ω : Hs n) : occ Finset.univ ω = occ X ω + occ (Finset.univ \ X) ω := by
  unfold occ
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.disjoint_sdiff), ← Finset.filter_union]
  congr 2; ext z; by_cases h : z ∈ X <;> simp [h]
theorem occ_le (X : Finset (Cel n)) (ω : Hs n) : occ X ω ≤ X.card := Finset.card_filter_le _ _
theorem occ_off {X : Finset (Cel n)} {ω ω' : Hs n} (h : mask X ω = mask X ω') : occ (Finset.univ \ X) ω = occ (Finset.univ \ X) ω' := by
  unfold occ; congr 1
  refine Finset.filter_congr fun z hz => ?_
  rw [mask_eq.1 h z (by simpa using hz)]
/-- number of glued histories -/
theorem glued_card (X : Finset (Cel n)) (e : Hs n) : ((Finset.univ.filter fun ω => ω ∈ glued X e).card : ℕ) ≤ 2 ^ X.card := by
  have : (Finset.univ.filter fun ω => ω ∈ glued X e).card ≤ (Finset.univ : Finset (X → Bool)).card := by
    refine Finset.card_le_card_of_injOn (fun ω z => ω z) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun ω h ω' h' hh => ?_
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at h h'
    have h2 : mask X ω = mask X ω' := Eq.trans h (Eq.symm h')
    funext z
    by_cases hz : z ∈ X
    · exact congrFun hh ⟨z, hz⟩
    · exact mask_eq.1 h2 z hz
  simpa using this

section meas
attribute [local instance] Classical.propDecidable
theorem lint_glued (X : Finset (Cel n)) (e : Hs n) (f : Hs n → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂((@Measure.count _ ⊤).restrict (glued X e)) = ∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ glued X e), f ω := by
  letI : MeasurableSpace (Hs n) := ⊤
  rw [← lintegral_indicator (MeasurableSet.of_discrete), lintegral_count, tsum_fintype, Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ => by simp [Set.indicator_apply]
theorem int_glued (X : Finset (Cel n)) (e : Hs n) (f : Hs n → ℂ) :
    ∫ ω, f ω ∂((@Measure.count _ ⊤).restrict (glued X e)) = ∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ glued X e), f ω := by
  letI : MeasurableSpace (Hs n) := ⊤
  rw [← integral_indicator (MeasurableSet.of_discrete), integral_count, Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ => by simp [Set.indicator_apply]
end meas

theorem two_le (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp k := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ k ≤ Real.exp 1 ^ k := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul]; simp

theorem w_norm {y : Fld} (hy : ‖y‖ ≤ 1 / 8) (k : ℕ) : ‖Complex.exp (y 2 * k)‖ ≤ Real.exp (1 / 8 * k) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
  rw [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm y 2).trans hy) (Nat.cast_nonneg _)

theorem cs_card (Q : Cel n × ℕ) (h : (1 : ℝ) ≤ Q.2) : ((cs Q).card : ℝ) ≤ 27 * (Q.2 : ℝ) ^ 3 := by
  have h1 : (cs Q).card ≤ (bl Q.1 (Q.2 : ℝ)).card := Finset.card_le_card fun z hz => mem_bl.2 ((mem_bl.1 hz).trans (by linarith))
  exact (Nat.cast_le.2 h1).trans (bl_card _ h)

variable (hn : 0 < n)

theorem pm_cut (g : ℝ) : CutR (pm n hn) g where
  split Q y ω := by
    show Complex.exp _ = Complex.exp _ * Complex.exp _
    rw [← Complex.exp_add, occ_split (cs Q) ω]; push_cast; ring_nf
  glue := by
    intro Q Gi Go e hi
    refine (ae_restrict_iff' (@MeasurableSet.of_discrete _ ⊤ _ _)).2 (Filter.Eventually.of_forall fun ω hω ω' h => ?_)
    have h1 : mask (cs Q) ω' = e.1 := congrArg Prod.fst h
    have h2 := Finset.ext_iff.1 (congrArg Prod.snd h)
    have h3 : mask (cs Q) ω = mask (cs Q) e.1 := hω
    refine Prod.ext ?_ (Finset.ext fun z => ?_)
    · show mask (cs Q) ω = e.1
      rw [h3, ← h1, mask_mask]
    · have h4 := h2 z
      have h5 : z ∈ Gi → z ∈ cs Q := fun hz => mem_bl.2 (by have := hi z hz; simp only [id] at this; linarith)
      simp only [Finset.mem_filter, Finset.mem_union] at h4 ⊢
      rw [← h4]; tauto
  C1 := by
    intro Q Go _
    letI : MeasurableSpace (Hs n × Finset (Cel n)) := ⊤
    letI : MeasurableSpace (Hs n) := ⊤
    let E : Hs n → Hs n × Finset (Cel n) := fun ω => (mask (cs Q) ω, Go.filter fun z => z ∉ cs Q)
    refine ⟨Measure.count.restrict (Set.range E), inferInstance, ?_, ?_⟩
    · exact (ae_restrict_iff' MeasurableSet.of_discrete).2 (Filter.Eventually.of_forall fun e he => he)
    intro Gi _ F _
    refine ⟨Integrable.of_finite, ?_⟩
    show ∫ ω, F ω ∂Measure.count = ∫ e in Set.range E, ∫ ω, F ω ∂(Measure.count.restrict (glued (cs Q) e.1)) ∂Measure.count
    rw [integral_count, ← integral_indicator MeasurableSet.of_discrete, integral_count]
    have h1 : ∀ e, (Set.range E).indicator (fun e => ∫ ω, F ω ∂(Measure.count.restrict (glued (cs Q) e.1))) e =
        ∑ ω ∈ Finset.univ.filter (fun ω => E ω = e), F ω := by
      intro e
      by_cases he : e ∈ Set.range E
      · obtain ⟨ω₀, rfl⟩ := he
        rw [Set.indicator_of_mem (Set.mem_range_self ω₀), int_glued]
        refine Finset.sum_congr (Finset.filter_congr fun ω _ => ?_) fun _ _ => rfl
        show mask (cs Q) ω = mask (cs Q) (mask (cs Q) ω₀) ↔ _
        rw [mask_mask]; simp [E]
      · rw [Set.indicator_of_notMem he, Finset.sum_eq_zero]
        intro ω hω; exact absurd ⟨ω, (Finset.mem_filter.1 hω).2⟩ he
    simp only [h1]
    exact (Finset.sum_fiberwise (Finset.univ) E F).symm
  wo_ext Q y ω ω' G G' h := by
    show Complex.exp _ = Complex.exp _
    rw [occ_off (congrArg Prod.fst h)]

theorem sum_exp_le {s : Finset (Hs n)} {k : ℕ} {f : Hs n → ℝ≥0∞} (hs : s.card ≤ 2 ^ k) (hf : ∀ ω, f ω ≤ er (Real.exp (1 / 8 * k))) :
    ∑ ω ∈ s, f ω ≤ er (Real.exp (9 / 8 * k)) := by
  calc ∑ ω ∈ s, f ω ≤ s.card • er (Real.exp (1 / 8 * k)) := Finset.sum_le_card_nsmul _ _ _ fun ω _ => hf ω
    _ = er (s.card * Real.exp (1 / 8 * k)) := by rw [nsmul_eq_mul, er, er, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (s.card : ℝ) ≤ Real.exp k := (by exact_mod_cast hs : (s.card : ℝ) ≤ 2 ^ k).trans (two_le k)
      calc _ ≤ Real.exp k * Real.exp (1 / 8 * k) := by gcongr
        _ = _ := by rw [← Real.exp_add]; ring_nf

theorem pm_crude (g Cn ys : ℝ) (hC : 31 ≤ Cn) (hy : ys ≤ 1 / 8) : Crude (pm n hn) g Cn ys where
  cube Q e G y hy' hs _ := by
    have hs' : (1 : ℝ) ≤ Q.2 := hs
    show gPow g 0 * ∫⁻ ω, er (‖Complex.exp (y 2 * occ (cs Q) ω)‖ * Real.exp ((0 : ℕ) : ℝ)) ∂((@Measure.count _ ⊤).restrict (glued (cs Q) e.1)) ≤ er (Real.exp (Cn * (Q.2 : ℝ) ^ 3))
    rw [lint_glued]; simp only [gPow, if_true, one_mul, Nat.cast_zero, Real.exp_zero, mul_one]
    refine (sum_exp_le (glued_card _ _) fun ω => ENNReal.ofReal_le_ofReal ((w_norm (hy'.trans hy) _).trans (Real.exp_le_exp.2 ?_))).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    · have : (occ (cs Q) ω : ℝ) ≤ (cs Q).card := by exact_mod_cast occ_le _ _
      linarith
    · have := cs_card Q hs'
      have h3 : (0 : ℝ) ≤ (Q.2 : ℝ) ^ 3 := by positivity
      nlinarith
  tot G y hy' := by
    letI : MeasurableSpace (Hs n) := ⊤
    show ∫⁻ ω, er (‖Complex.exp (y 2 * occ Finset.univ ω)‖ * Real.exp ((0 : ℕ) : ℝ)) ∂Measure.count ≤ er (Real.exp (Cn * Fintype.card (Cel n)))
    rw [lintegral_count, tsum_fintype]; simp only [Nat.cast_zero, Real.exp_zero, mul_one]
    refine (sum_exp_le (k := Fintype.card (Cel n)) (by simp) fun ω => ENNReal.ofReal_le_ofReal ((w_norm (hy'.trans hy) _).trans (Real.exp_le_exp.2 ?_))).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    · have : (occ Finset.univ ω : ℝ) ≤ Fintype.card (Cel n) := by exact_mod_cast occ_le _ _
      linarith
    · have : (0 : ℝ) ≤ Fintype.card (Cel n) := Nat.cast_nonneg _
      nlinarith

theorem diam_le {X : Finset (Cel n)} {b : ℝ} (hb : 0 ≤ b) (h : ∀ x ∈ X, ∀ y ∈ X, (dN x y : ℝ) ≤ b) : PM.diam (pm n hn) X ≤ b :=
  csSup_le ⟨0, .inl rfl⟩ (by rintro a (rfl | ⟨x, hx, y, hy, rfl⟩); exacts [hb, h x hx y hy])
theorem le_diam {X : Finset (Cel n)} {x y : Cel n} (hx : x ∈ X) (hy : y ∈ X) : (dN x y : ℝ) ≤ PM.diam (pm n hn) X := by
  refine le_csSup ⟨∑ x : Cel n, ∑ y : Cel n, (dN x y : ℝ), ?_⟩ (.inr ⟨x, hx, y, hy, rfl⟩)
  rintro a (rfl | ⟨x, _, y, _, rfl⟩)
  · positivity
  · exact (Finset.single_le_sum (f := fun y => (dN x y : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ y)).trans
      (Finset.single_le_sum (f := fun x => ∑ y : Cel n, (dN x y : ℝ)) (fun _ _ => by positivity) (Finset.mem_univ x))

theorem pm_geo (Cv R₁ : ℝ) (hC : 27 ≤ Cv) (hR : 2 ≤ R₁) : Geo (pm n hn) Cv R₁ where
  ball_card a ρ h := (bl_card a h).trans (by have : 0 ≤ ρ ^ 3 := by positivity
                                             nlinarith)
  bary S R hS hR' _ hd z hz := by
    have hne : S.Nonempty := hS.1
    show z ∈ bl (bar hn S) (R / 20)
    rw [mem_bl, bar, dif_pos hne]
    have := le_diam hn hne.choose_spec hz
    linarith
  prob _ a R _ _ := by letI : MeasurableSpace (Cel n × ℕ) := ⊤; exact Measure.dirac.isProbabilityMeasure
  trial _ a R hR' _ := by
    letI : MeasurableSpace (Cel n × ℕ) := ⊤
    refine (ae_dirac_iff MeasurableSet.of_discrete).2 ?_
    have h1 := Nat.le_ceil R
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ R by linarith)
    refine ⟨h1, ?_, fun z hz => ?_, fun z hz => ?_⟩
    · show ((⌈R⌉₊ : ℕ) : ℝ) ≤ 2 * R; linarith
    · have := mem_bl.1 hz; simp only at this; exact mem_bl.2 (by linarith)
    · have := mem_bl.1 hz
      refine ⟨mem_bl.2 (by simp only; linarith), ?_⟩
      show ((⌈R⌉₊ : ℕ) : ℝ) / 6 ≤ ((⌈R⌉₊ : ℕ) : ℝ) / 2 - dN a z; linarith
  nT _ R hR' := by
    show ((1 : ℕ) : ℝ) ≤ 2 * R ^ 6
    have : (1 : ℝ) ≤ R ^ 6 := one_le_pow₀ (by linarith)
    push_cast; linarith

theorem conn_bl (a : Cel n) {ρ : ℝ} (h : 0 ≤ ρ) : PM.conn (pm n hn) (bl a ρ) := by
  have ha : a ∈ bl a ρ := mem_bl.2 (by rw [dN_self]; simpa using h)
  have hX : ∀ z ∈ bl a ρ, ∀ z', dN a z' ≤ dN a z → z' ∈ bl a ρ := fun z hz z' h' => mem_bl.2 ((Nat.cast_le.2 h').trans (mem_bl.1 hz))
  exact ⟨⟨a, ha⟩, fun x hx y hy => (path_in a _ hX _ x hx le_rfl).1.trans (path_in a _ hX _ y hy le_rfl).2⟩

theorem disc_prod {A B C : Type*} [Countable A] [Countable B] [mC : MeasurableSpace C] (f : A × B → C) :
    @Measurable (A × B) C (@Prod.instMeasurableSpace A B ⊤ ⊤) mC f := by
  letI : MeasurableSpace A := ⊤; letI : MeasurableSpace B := ⊤; exact Measurable.of_discrete

theorem pm_base (g Cv C₅ : ℝ) (h5 : 27 ≤ C₅) : Base (pm n hn) g ag Cv C₅ where
  dist0 x := by show ((dN x x : ℕ) : ℝ) = 0; rw [dN_self]; simp
  symm x y := by show ((dN x y : ℕ) : ℝ) = dN y x; rw [dN_symm]
  tri x y z := by show ((dN x z : ℕ) : ℝ) ≤ dN x y + dN y z; exact_mod_cast dN_tri x y z
  near x y h := by show ((dN x y : ℕ) : ℝ) ≤ 1; exact_mod_cast h
  ball a ρ h := diam_le hn (by linarith) fun x hx y hy => by
    have h1 := mem_bl.1 hx; have h2 := mem_bl.1 hy
    have h3 : (dN x y : ℝ) ≤ dN a x + dN a y := by rw [dN_symm a x]; exact_mod_cast dN_tri x a y
    linarith
  mono a ρ ρ' h z hz := mem_bl.2 ((mem_bl.1 hz).trans h)
  bconn a ρ h := conn_bl hn a (by linarith)
  k0 := rfl
  kadd G G' h := by
    show Finset.card _ = Finset.card G + Finset.card G'
    rw [← Finset.card_union_of_disjoint h]; congr!
  w0 ω := by show Complex.exp ((0 : ℂ) * _) = 1; simp
  wi0 Q ω := by show Complex.exp ((0 : ℂ) * _) = 1; simp
  wmeas y := ⟨@Measurable.of_discrete _ _ ⊤ _ _ _, fun Q => ⟨@Measurable.of_discrete _ _ ⊤ _ _ _, @Measurable.of_discrete _ _ ⊤ _ _ _⟩⟩
  winz Q ω := by
    show DifferentiableOn ℂ (fun y : Fld => Complex.exp (y 2 * occ (cs Q) ω)) _
    have h := (((occ (cs Q) ω : ℂ) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 2 : Fld →L[ℂ] ℂ))).differentiable
    have h2 := (Complex.differentiable_exp.comp h).differentiableOn (s := Metric.ball 0 (1 / 8))
    refine h2.congr fun y _ => ?_
    show Complex.exp (y 2 * _) = Complex.exp (_ * y 2)
    rw [mul_comm]
  wchg Q ω y _ hs := by
    refine ⟨_, rfl, ?_⟩
    have hs' : (1 : ℝ) ≤ Q.2 := hs
    show ‖y 2 * (occ (cs Q) ω : ℂ)‖ ≤ C₅ * ‖y‖ * (((0 : ℕ) : ℝ) + (Q.2 : ℝ) ^ 3)
    rw [norm_mul, Complex.norm_natCast]
    have h1 : (occ (cs Q) ω : ℝ) ≤ 27 * (Q.2 : ℝ) ^ 3 := (by exact_mod_cast occ_le _ _ : (occ (cs Q) ω : ℝ) ≤ (cs Q).card).trans (cs_card Q hs')
    have h2 := norm_le_pi_norm y 2
    have h3 : (0 : ℝ) ≤ (Q.2 : ℝ) ^ 3 := by positivity
    calc _ ≤ ‖y‖ * (27 * (Q.2 : ℝ) ^ 3) := mul_le_mul h2 h1 (Nat.cast_nonneg _) (norm_nonneg _)
      _ ≤ ‖y‖ * (C₅ * (Q.2 : ℝ) ^ 3) := by gcongr
      _ = _ := by push_cast; ring
  Kmeas X := @Measurable.of_discrete _ _ ⊤ _ _ _
  wreal Q ω y := by
    show (Complex.exp (((y 2 : ℝ) : ℂ) * (occ (cs Q) ω : ℂ))).im = 0
    rw [show ((y 2 : ℝ) : ℂ) * (occ (cs Q) ω : ℂ) = ((y 2 * occ (cs Q) ω : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp, Complex.ofReal_im]
  mI G := by simp
  mext G := by
    letI := (pm n hn).eM
    have h := @disc_prod (Cel n × ℕ) (Hs n) (Hs n × Finset (Cel n)) _ _ ⊤ (fun p => (mask (cs p.1) p.2, G.filter fun z => z ∉ cs p.1))
    exact h
  mker G := by
    letI := (pm n hn).eM
    have h := @disc_prod (Cel n × ℕ) (Hs n × Finset (Cel n)) _ _ _ (@Measure.instMeasurableSpace (Hs n) ⊤)
      (fun p => (@Measure.count (Hs n) ⊤).restrict (glued (cs p.1) p.2.1))
    exact h
  mwi y := by
    exact disc_prod _
  mcells z := @MeasurableSet.of_discrete _ ⊤ _ _
  fin G := by letI : MeasurableSpace (Hs n) := ⊤; exact (inferInstance : IsFiniteMeasure (Measure.count : Measure (Hs n)))
  off Q ω ω' G G' h X hX := by
    have h1 := mask_eq.1 (congrArg Prod.fst h)
    have h2 : (G.filter fun z => z ∉ cs Q) = G'.filter fun z => z ∉ cs Q := congrArg Prod.snd h
    have h3 : ∀ z ∈ X, z ∉ cs Q := fun z hz hz' => (Finset.disjoint_left.1 hX) hz hz'
    refine ⟨fun z hz => h1 z (h3 z hz), ?_⟩
    ext z
    have h4 := Finset.ext_iff.1 h2 z
    simp only [Finset.mem_filter, id] at h4 ⊢
    constructor
    · rintro ⟨a, b⟩; exact ⟨(h4.1 ⟨a, h3 z b⟩).1, b⟩
    · rintro ⟨a, b⟩; exact ⟨(h4.2 ⟨a, h3 z b⟩).1, b⟩
  local_ _ _ _ _ _ _ := rfl
  plain _ _ _ _ := trivial

theorem pm_mod {g : ℝ} (hg : 0 ≤ g ∧ g ≤ 1) {c : Cst} (hc : c.Ok) (h1 : 27 ≤ c.Cv) (h2 : 31 ≤ c.Cn) {C₅ R₁ : ℝ} (h5 : 27 ≤ C₅) (hR : 2 ≤ R₁) :
    Mod (pm n hn) g ag c C₅ R₁ :=
  ⟨hg, (pm_cut hn g).toCut, pm_crude hn g _ _ h2 hc.s.2.2, pm_geo hn _ _ h1 hR, pm_base hn g _ _ h5⟩

/-! ### a nonempty label family and stage 0 -/

theorem no_fail (g : ℝ) {k : ℕ} (hk : 0 < k) (q : Tr (pm n hn) k) (ω : (pm n hn).Hist) (G : ML (pm n hn)) : (pm n hn).fail g q ω G = 0 := by
  unfold PM.fail; rw [if_neg]; intro h; exact h ⟨0, hk⟩ trivial

/-- one label per cell: support `{z}`, no mark, no flag, constant coefficient `e^{-λ}` -/
def lab1 (g lam : ℝ) (z : Cel n) : Label (pm n hn) g where
  S := {z}
  m := 1
  Θ₀ := Unit
  π₀ := Measure.dirac ()
  marks _ := ∅
  nF := Empty
  x := Empty.elim
  r := Empty.elim
  f _ _ _ _ _ := (Real.exp (-lam) : ℂ)
  A := Real.exp (-lam)
def fam1 (g lam : ℝ) : Fam (pm n hn) g := ⟨Cel n, lab1 hn g lam⟩

theorem lab1_ok (g lam κ δ : ℝ) (z : Cel n) : (lab1 hn g lam z).Ok ag κ δ where
  conn := ⟨⟨z, Finset.mem_singleton_self z⟩, fun x hx y hy => by rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]⟩
  m1 := le_rfl
  prob := Measure.dirac.isProbabilityMeasure
  inside _ _ h := absurd h (Finset.notMem_empty _)
  res i := i.elim
  dis i := i.elim
  reads _ _ _ _ _ _ := rfl
  A0 := (Real.exp_pos _).le
  C3 ω G θ s y _ := by
    show ‖(Real.exp (-lam) : ℂ)‖ ≤ Real.exp (-lam) * Real.exp (-(κ * ((0 : ℕ) : ℝ))) * ∏ i : Empty, _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; simp
  meas _ _ := measurable_const
  anal _ _ _ _ := differentiableOn_const _
  real_ _ _ _ _ _ := Complex.ofReal_im _

theorem diam_single (z : Cel n) : PM.diam (pm n hn) {z} = 0 :=
  le_antisymm (diam_le hn le_rfl fun x hx y hy => by rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy, dN_self]; simp)
    (by have := le_diam hn (Finset.mem_singleton_self z) (Finset.mem_singleton_self z); rwa [dN_self, Nat.cast_zero] at this)

theorem fam1_B (c : Cst) (g lam : ℝ) : BLe c (fam1 hn g lam) lam 1 := by
  intro z T hT
  have h1 : T ⊆ {z} := fun a ha => by
    have := hT a ha; exact Finset.mem_singleton.2 (Finset.mem_singleton.1 this).symm
  have h2 : ∀ a : Cel n, (lab1 hn g lam a).book c.c₀ * Real.exp (lam * ((lab1 hn g lam a).m : ℝ)) = 1 := fun a => by
    show Real.exp (-lam) * Real.exp (-(c.c₀ * ∑ i : Empty, _)) * Real.exp (lam * ((1 : ℕ) : ℝ)) = 1
    simp [← Real.exp_add]
  calc _ = ∑ _a ∈ T, (1 : ℝ) := Finset.sum_congr rfl fun a _ => h2 a
    _ ≤ 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have := Finset.card_le_card h1; rw [Finset.card_singleton] at this; exact_mod_cast this

theorem fam1_input (c : Cst) (g lam Cr : ℝ) (hC : 1 ≤ Cr) :
    Input0 ag c lam Cr (fun _ => False) (Zrep (Pot.zero _) (fam1 hn g lam)) (fam1 hn g lam) where
  ok a := lab1_ok hn g lam _ _ a
  flag _ := inferInstanceAs (IsEmpty Empty)
  size a := by
    show ((({a} : Finset (Cel n)).card : ℕ) : ℝ) + PM.diam (pm n hn) {a} ≤ Cr * ((1 : ℕ) : ℝ)
    rw [diam_single]; simpa using hC
  B := fam1_B hn c g lam
  wind _ h := h.elim
  rep _ _ := rfl
  src _ _ _ _ h := absurd h (Finset.notMem_empty _)

theorem on_zero (X : Finset (Cel n)) (y : Fld) (ω : Hs n) (G : Finset (Cel n)) : (Pot.zero (pm n hn)).on X y ω G = 0 := by
  unfold Pot.on; haveI : IsEmpty (Pot.zero (pm n hn)).ι := inferInstanceAs (IsEmpty Empty); exact tsum_empty

/-- (LC) at every scale, zero potential: a list never fails, and the kernels do not see the marks -/
theorem pm_lc (g R : ℝ) (r₀ K Ccl ccl Clow : ℝ) (h1 : 0 ≤ Ccl) (h2 : 0 ≤ Clow) :
    LC (pm n hn) g R (Pot.zero _) r₀ K Ccl ccl Clow where
  C12 Q e _ _ _ _ G k x r _ _ _ _ := by
    show ∫⁻ ω, _ ∂((@Measure.count (Hs n) ⊤).restrict (glued (cs Q) e.1)) ≤ (∫⁻ ω, _ ∂((@Measure.count (Hs n) ⊤).restrict (glued (cs Q) e.1))) * _
    simp only [on_zero]
    cases k with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Finset.sum_empty, mul_zero, sub_zero]
      refine le_mul_of_one_le_right (zero_le _) ?_
      rw [er, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg h1 (Nat.cast_nonneg _)))
    | succ k =>
      have h0 : ∀ ω : Hs n, ∫⁻ s, er ((pm n hn).fail g s ω G) ∂(pm n hn).trLaw (x 0) (r 0) ((pm n hn).nT g (r 0)) = 0 := fun ω => by
        simp only [no_fail hn g one_pos, er, ENNReal.ofReal_zero, lintegral_zero]
      simp only [Fin.prod_univ_succ, h0, zero_mul, mul_zero, lintegral_zero, zero_le]
  C13 Q e _ _ _ _ := by
    refine ⟨fun _ => rfl, ?_⟩
    show er (Real.exp (-(Clow * (Q.2 : ℝ) ^ 3))) ≤ gPow g 0 * ∫⁻ ω, _ ∂((@Measure.count (Hs n) ⊤).restrict (glued (cs Q) e.1))
    simp only [on_zero, gPow, if_true, one_mul, Complex.zero_re, Real.exp_zero]
    rw [lint_glued]
    have h3 : e.1 ∈ Finset.univ.filter fun ω => ω ∈ glued (cs Q) e.1 := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun _ => er 1) (fun _ _ => zero_le _) h3)
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
    have : (0 : ℝ) ≤ Clow * (Q.2 : ℝ) ^ 3 := by positivity
    linarith

/-- **The hypotheses of Part C are consistent**: constants as in C.4 exist, and for all of them (`C_v ≥ 27`, `C_n ≥ 31`, `C_cl ≥ 0`), all `R₀ ≥ 2`, all rates, there is a
model of any prescribed period with a nonempty family that satisfies `Mod`, the added clause, `Input0` and `Start` at stage 0. -/
theorem pm_consistent : (∃ c : Cst, c.Ok ∧ 27 ≤ c.Cv ∧ 31 ≤ c.Cn ∧ 0 ≤ c.Ccl) ∧
    ∀ c : Cst, c.Ok → 27 ≤ c.Cv → 31 ≤ c.Cn → 0 ≤ c.Ccl → ∀ (R₀ g : ℝ) (N : ℕ), 2 ≤ R₀ → 0 ≤ g → g ≤ 1 →
      ∃ (M : PM) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (F₀ : Fam M g), (N : ℝ) ≤ M.per ∧ Nonempty F₀.ι ∧ CutR M g ∧ Mod M g agree c 27 R₀ ∧
        Input0 agree c (c.lam R₀ 0) 1 (fun _ => False) (Zrep (Pot.zero M) F₀) F₀ ∧ Start agree c R₀ 0 (Pot.zero M) F₀ := by
  constructor
  · obtain ⟨c, h⟩ := cst_ok
    let c' : Cst := ⟨2, 1 / 2, 26800, 1 / 32, 129, 200, 27, 256, 31, 1, 1, 1, 1 / 8, 1 / 8, 1, 1, 1⟩
    refine ⟨c', ⟨by norm_num [c'], by norm_num [c'], by norm_num [c'], by norm_num [c'], by norm_num [c'], ⟨by norm_num [c'], ?_, by norm_num [c']⟩,
      by norm_num [c'], by norm_num [c'], by norm_num [c']⟩, by norm_num [c'], by norm_num [c'], by norm_num [c']⟩
    show (26800 : ℝ) ^ (1 / 32 : ℝ) < Real.sqrt 2
    rw [Real.sqrt_eq_rpow]
    calc (26800 : ℝ) ^ (1 / 32 : ℝ) < (2 ^ (16 : ℝ)) ^ (1 / 32 : ℝ) := Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = _ := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  · intro c hc h1 h2 h3 R₀ g N hR g0 g1
    let n := N + ⌈200 * R₀⌉₊ + 1
    have hn : 0 < n := Nat.succ_pos _
    have hp : 200 * R₀ ≤ (n : ℝ) := by
      have := Nat.le_ceil (200 * R₀); simp only [n]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
    have e0 : c.Rj R₀ 0 = R₀ := by simp [Cst.Rj]
    refine ⟨pm n hn, ag, fam1 hn g (c.lam R₀ 0), ?_, ⟨fun _ => ⟨0, hn⟩⟩, pm_cut hn g, pm_mod hn ⟨g0, g1⟩ hc h1 h2 le_rfl hR, fam1_input hn c g _ 1 le_rfl, ?_⟩
    · show (N : ℝ) ≤ (n : ℝ); simp only [n]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈200 * R₀⌉₊]
    refine ⟨by rw [e0]; exact hp, pm_lc hn g _ _ _ _ _ _ h3 hc.pos.2.1, fun a => ⟨lab1_ok hn g _ _ _ a, ?_⟩, fun a => a.elim, fun i hi => absurd hi (Nat.not_lt_zero _), fam1_B hn c g _⟩
    unfold C10; rw [e0]
    refine ⟨le_rfl, ?_, ?_, ?_, fun i => i.elim⟩
    · show PM.diam (pm n hn) {a} ≤ 1 / 200 * R₀ * (((1 : ℕ) : ℝ) / 2 ^ 0); rw [diam_single]; norm_num; linarith
    · show (((({a} : Finset (Cel n)).card : ℕ)) : ℝ) ≤ R₀ ^ 3 * (((1 : ℕ) : ℝ) / 2 ^ 0)
      have : (1 : ℝ) ≤ R₀ ^ 3 := one_le_pow₀ (by linarith)
      simpa using this
    · show ∑ i : Empty, _ ≤ 1 / 8 * R₀ ^ (3 / 2 : ℝ) * (((1 : ℕ) : ℝ) / 2 ^ 0)
      have : 0 ≤ R₀ ^ (3 / 2 : ℝ) := by positivity
      simp; positivity

#print axioms pm_consistent
end FH.BR

/-!
What the TRUE instance of `PM` needs from outside Part C (none of it is proved in these files):
* A.5, A.7: the graph representation with integrable labels, and the flow witness behind B.2;
* A.8, A.10 (Input C.0): a convergent label family with `B ≤ 1` at stage 0, its supports, and the exact trace representation (`Input0`);
* covariance of the primitives, reality and signs of the weights, and the winding primitives (`winds`);
* C.1, C.2 for the actual kernels (`Cut`, `Crude`), including that the exterior density is read off the exterior record (`CutR.wo_ext`);
* (LC) at the sides used, from B.10 / Part D;
* joint measurability in event times and trial geometry of the kernels and trials.
-/
