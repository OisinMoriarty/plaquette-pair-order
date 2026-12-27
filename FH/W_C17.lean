/-
FH.W_C17: "the prefix of the model is the output of Part C" as a DEFINITION (`OutC`), and (C17) for the prefix `M.pref` of `FHG.Model` from Proposition C.10 on the
abstract path model (`C_10R`, a consequence of `FH.C.C_10`) and Lemma C.6 (proved, `FH.BR.C_6_holds`). No axioms, no `sorry`.
What `OutC` says: a path model `P` in the class `Mod`, with the primitives of Input C.0, whose periods are at least `200 R_i` (canonicity, Theorem C.11(d): the
functions do not depend on the periods), such that for `k ≤ i+1` the function of `Φ^{[k],y,g}` with (lifted) support `X` is the sum of the functions of `stage k` with
support the image of `X`; and (LC_k) of Part G is (LC_k) of the path model. NOT shown: that such a path model exists for the matrix model (no instance of `PM` for the
torus of the text has been constructed); so every use of `OutC` is GLUE.
-/
import FH.BR_C11
import FH.U_C11
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.W
open FH FH.C Classical

/-- Proposition C.10 for path models with the clause `CutR` (the exterior density is read off the exterior record) -/
def C_10R : Prop := ∀ Cv : ℝ, 1 ≤ Cv → ∃ C₄₀ : ℝ, ∀ (c : Cst) (C₅ : ℝ), c.Ok → c.Cv = Cv → C₄₀ ≤ c.C4 → ∃ R₁ : ℝ, ∀ R₀, R₁ ≤ R₀ →
  ∀ (M : PM) (g : ℝ) agree, Mod M g agree c C₅ R₀ → FH.BR.CutR M g → ∀ (j : ℕ) (U : Pot M) (F : Fam M g), Start agree c R₀ j U F →
    let V := Vpot U F (c.Rj R₀ j) (2 ^ j) j
    let F' := newFam U F (c.Rj R₀ j) (2 ^ j) j c.c₀ (c.eps R₀ j)
    FH.C.C17 c R₀ (j + 1) (U.add V) ∧ PotOkC agree c R₀ (j + 1) (U.add V) ∧ (∀ a, (F'.lab a).Ok agree c.κ (c.del R₀ (j + 1))) ∧
      BLe c F' (c.lam R₀ (j + 1)) (5 / c.Rj R₀ j ^ 50) ∧ 5 / c.Rj R₀ j ^ 50 ≤ 1
theorem C_10R_of (h : C_10) : C_10R := fun Cv hv => by
  obtain ⟨a, h⟩ := h Cv hv
  refine ⟨a, fun c C₅ h1 h2 h3 => ?_⟩
  obtain ⟨b, h⟩ := h c C₅ h1 h2 h3
  exact ⟨b, fun R hR M g ag hM _ => h R hR M g ag hM⟩

/-- the real field of Part G as a point of `ℂ⁴`. The axis of the skew field is a choice of the model (`hor`). -/
def cx (y : FHG.Fld) : FH.C.Fld := ![(y.b1 : ℂ), (y.b2 : ℂ), (y.v : ℂ), (y.s : ℂ)]

/-- **"`Φ^{[k],y,g}`, `k ≤ i+1`, is the output of Part C"** for given functions `Φ k y`, the constants `c`, and the statement `lcG k` of (LC_k) in Part G. R3: for the fields `y` whose skew field lies on the axis `hor`
(`cx y` does not contain the axis, so without this the functions for the two axes would have to agree) -/
structure OutC (Φ : ℕ → FHG.Fld → FHG.MPot) (lcG : ℕ → Prop) (g : ℝ) (i : ℕ) (c : Cst) (C₅ Cr R₀ : ℝ) (hor : Bool) where
  P : PM
  agree : Finset P.Cell → P.Hist → P.Hist → Prop
  F₀ : Fam P g
  winds : Label P g → Prop
  Zex : FH.C.Fld → ℂ
  mod : Mod P g agree c C₅ R₀
  cut : FH.BR.CutR P g
  inp : Input0 agree c (c.lam R₀ 0) Cr winds Zex F₀
  /-- canonicity: periods as large as the stages need -/
  per : 200 * c.Rj R₀ i ≤ P.per
  /-- (LC_k) means the same on both sides -/
  lc : (∀ k ≤ i, lcG k) → ∀ k ≤ i, LC P g (c.Rj R₀ k) (stage c R₀ F₀ k).1 c.r₀ c.K c.Ccl c.ccl c.Clow
  /-- `nb z`: the cells of `P` that touch the image of `z`; `im X`: the support in `P`. The support `X` declared in Part G may contain one more layer of cells than
  `im X` (needed because a cell of `FHG` is half open in time and a station lies on a time face, while `rev` reverses time); `lift`: nonempty, not winding;
  `rd`: histories and markers in the chart of a support -/
  nb : Cell → Finset P.Cell
  im : Finset Cell → Finset P.Cell
  lift : Finset Cell → Prop
  rd : Finset Cell → History → FHG.Marks → P.Hist × ML P
  ne : ∀ X, lift X → X.Nonempty
  nb27 : ∀ z, (nb z).card ≤ 27
  mem : ∀ X z, lift X → z ∈ X → ∃ w ∈ nb z, w ∈ im X
  inj : ∀ X X' z, lift X → lift X' → z ∈ X → z ∈ X' → im X = im X' → X = X'
  diam : ∀ X, lift X → (cdiam X : ℝ) ≤ P.diam (im X) + 3
  /-- the functions -/
  rep : ∀ k ≤ i + 1, ∀ y : FHG.Fld, y.hor = hor → ‖cx y‖ ≤ c.del R₀ k → ∀ X h mk, Φ k y X h mk =
    if lift X then ∑' a : (stage c R₀ F₀ k).1.ι, (if (stage c R₀ F₀ k).1.sup a = im X then ((stage c R₀ F₀ k).1.val a (rd X h mk).1 (rd X h mk).2 (cx y)).re else 0) else 0

/-! ## the stages -/
/-- `BR.C_11_ab` without C.5 and C.8: the class of families and potentials at all stages `k ≤ i+1`, from C.10 and C.6 -/
theorem pre_all (h10 : C_10R) : ∀ Cv : ℝ, 1 ≤ Cv → ∃ C₄₀ : ℝ, ∀ (c : Cst) (C₅ Cr : ℝ), c.Ok → c.Cv = Cv → C₄₀ ≤ c.C4 → ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ →
    ∀ (Φ : ℕ → FHG.Fld → FHG.MPot) (lcG : ℕ → Prop) (g : ℝ) (i : ℕ) (hor : Bool) (o : OutC Φ lcG g i c C₅ Cr R₀ hor), (∀ k ≤ i, lcG k) →
      ∀ k ≤ i + 1, FH.BR.Pre o.agree c R₀ k (stage c R₀ o.F₀ k).1 (stage c R₀ o.F₀ k).2 := by
  intro Cv hCv
  obtain ⟨C₄₀, h10⟩ := h10 Cv hCv
  refine ⟨C₄₀, fun c C₅ Cr hc hv h4 => ?_⟩
  obtain ⟨a3, h6⟩ := FH.BR.C_6_holds c hc
  obtain ⟨a5, h10⟩ := h10 c C₅ hc hv h4
  refine ⟨max 1 (max a3 (max a5 (200 * Cr))), le_max_left _ _, fun R₀ hR Φ lcG g i hor o hl k => ?_⟩
  simp only [max_le_iff] at hR
  obtain ⟨r1, r3, r5, r6⟩ := hR
  have hϱ : 1 ≤ c.ϱ := by linarith [hc.r.1]
  have e0 : c.Rj R₀ 0 = R₀ := by simp [Cst.Rj]
  have hI := o.inp
  induction k with
  | zero =>
    intro _
    refine ⟨fun a => ⟨hI.ok a, ?_⟩, fun a => a.elim, fun i hi => absurd hi (Nat.not_lt_zero _), hI.B⟩
    have hs := hI.size a
    have m1 : (1 : ℝ) ≤ (o.F₀.lab a).m := by exact_mod_cast (hI.ok a).m1
    have d0 := FH.BR.diam_nonneg (o.F₀.lab a).S
    have c0 : (0 : ℝ) ≤ (o.F₀.lab a).S.card := Nat.cast_nonneg _
    haveI := hI.flag a
    show C10 c R₀ 0 (o.F₀.lab a)
    unfold C10; rw [e0]
    have hCr : Cr * (o.F₀.lab a).m ≤ 1 / 200 * R₀ * (o.F₀.lab a).m := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hR3 : R₀ ≤ R₀ ^ 3 := by nlinarith [mul_self_nonneg (R₀ - 1)]
    refine ⟨(hI.ok a).m1, ?_, ?_, ?_, fun i => isEmptyElim i⟩
    · rw [pow_zero, div_one]; linarith
    · rw [pow_zero, div_one]; nlinarith
    · rw [show (o.F₀.lab a).fsum = 0 by unfold Label.fsum; simp]; positivity
  | succ k ih =>
    intro hk
    have p := ih (by omega)
    have pk : 200 * c.Rj R₀ k ≤ o.P.per := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) o.per
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hϱ (by omega)) (by linarith)
    have st : Start o.agree c R₀ k (stage c R₀ o.F₀ k).1 (stage c R₀ o.F₀ k).2 := ⟨pk, o.lc hl k (by omega), p.lab, p.pot, p.c17, p.B⟩
    obtain ⟨b1, b2, b3, b4, b5⟩ := h10 R₀ r5 o.P g o.agree o.mod o.cut k _ _ st
    have g6 := (h6 R₀ r3 o.P g o.agree C₅ o.mod k (stage c R₀ o.F₀ k).1 (stage c R₀ o.F₀ k).2 (c.eps R₀ k) st.per (fun a => (p.lab a).1) fun a => (p.lab a).2).1
    exact ⟨fun a => ⟨b3 a, g6 a⟩, b2, b1, fun z T hT => (b4 z T hT).trans b5⟩

/-- `λ_i W_i ≥ R_i^ν` -/
theorem lam_ge {c : Cst} (hc : c.Ok) {R₀ : ℝ} (h1 : 1 ≤ R₀) (i : ℕ) : c.Rj R₀ i ^ c.ν ≤ c.lam R₀ i * 2 ^ i := by
  have hϱ : 1 ≤ c.ϱ := by linarith [hc.r.1]
  have R0 : 0 < R₀ := by linarith
  have a : c.Rj R₀ i ^ c.ν ≤ R₀ ^ c.ν * 2 ^ i := by
    unfold Cst.Rj
    rw [Real.mul_rpow R0.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_comm (i : ℝ), Real.rpow_mul (by linarith), Real.rpow_natCast]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hc.n.2.1.le.trans ?_) _) (by positivity)
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have b : R₀ ^ c.ν ≤ c.lam R₀ i := by
    unfold Cst.lam
    have : 0 ≤ ∑' k : ℕ, c.CP * Real.log (2 * c.Rj R₀ (i + k)) / 2 ^ (i + k) := tsum_nonneg fun k => by
      have r : 1 ≤ c.Rj R₀ (i + k) := one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hϱ)
      have := Real.log_nonneg (show 1 ≤ 2 * c.Rj R₀ (i + k) by linarith)
      have := hc.P
      positivity
    linarith
  exact a.trans (mul_le_mul_of_nonneg_right b (by positivity))

theorem re_le_supN {P : PM} {δ : ℝ} {f : P.Hist → ML P → FH.C.Fld → ℂ} {y : FH.C.Fld} (hy : ‖y‖ ≤ δ) (w : P.Hist) (G : ML P) :
    er |(f w G y).re| ≤ supN δ f :=
  (ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)).trans (le_iSup_of_le w (le_iSup_of_le G (le_iSup_of_le ⟨y, hy⟩ le_rfl)))

/-- a real function dominated by an `ℝ≥0∞`-summable family -/
theorem summable_of_dom {ι : Type*} {f : ι → ℝ} {N : ι → ℝ≥0∞} (h : ∀ a, er |f a| ≤ N a) (hN : ∑' a, N a ≠ ⊤) :
    Summable f ∧ |∑' a, f a| ≤ (∑' a, N a).toReal := by
  have hn : ∀ a, N a ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top hN
  have s : Summable fun a => (N a).toReal := ENNReal.summable_toReal hN
  have le : ∀ a, |f a| ≤ (N a).toReal := fun a => (ENNReal.ofReal_le_iff_le_toReal (hn a)).1 (h a)
  have s1 : Summable fun a => |f a| := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) le s
  refine ⟨s1.of_abs, ?_⟩
  rw [ENNReal.tsum_toReal_eq hn]
  have := norm_tsum_le_tsum_norm (f := f) (by simpa [Real.norm_eq_abs] using s1)
  simp only [Real.norm_eq_abs] at this
  exact this.trans (s1.tsum_le_tsum le s)

/-- **(C17) for the prefix, from C.10**: the functions of stage `i`, weight `(1+diam)⁶` -/
theorem c17_of_out {c : Cst} {C₅ Cr R₀ : ℝ} (hc : c.Ok) (hR : 1 ≤ R₀) {Φ : ℕ → FHG.Fld → FHG.MPot} {lcG : ℕ → Prop} {g : ℝ} {i : ℕ} {hor : Bool} (o : OutC Φ lcG g i c C₅ Cr R₀ hor)
    (p0 : FH.BR.Pre o.agree c R₀ i (stage c R₀ o.F₀ i).1 (stage c R₀ o.F₀ i).2)
    (p1 : FH.BR.Pre o.agree c R₀ (i + 1) (stage c R₀ o.F₀ (i + 1)).1 (stage c R₀ o.F₀ (i + 1)).2) {y : FHG.Fld} (hh : y.hor = hor) (hy : ‖cx y‖ ≤ c.del R₀ (i + 1)) :
    ∃ β : Finset Cell → ℝ, (∀ X h mk, |Φ (i + 1) y X h mk - Φ i y X h mk| ≤ β X) ∧ ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) →
      ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ 27 * 13 ^ 6 * c.C4 * c.Rj R₀ i ^ (15 : ℝ) * Real.exp (-(c.Rj R₀ i ^ c.ν)) := by
  set U := (stage c R₀ o.F₀ i).1 with hU
  set V := Vpot U (stage c R₀ o.F₀ i).2 (c.Rj R₀ i) (2 ^ i) i with hV
  have eS : (stage c R₀ o.F₀ (i + 1)).1 = U.add V := rfl
  have hϱ : 1 ≤ c.ϱ := by linarith [hc.r.1]
  have Ri : ∀ k, 1 ≤ c.Rj R₀ k := fun k => one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ hϱ)
  have R1 := Ri i
  have dl : c.del R₀ (i + 1) ≤ c.del R₀ i := FH.BR.del_anti hc hR i
  have C17' := p1.c17
  have pot' := p1.pot
  rw [eS] at C17' pot'
  -- the new functions
  let N : V.ι → ℝ≥0∞ := fun a => supN (c.del R₀ (i + 1)) (V.val a)
  let K : ℝ := c.C4 * c.Rj R₀ i ^ 9 * Real.exp (-(c.lam R₀ i * 2 ^ i))
  have hN : ∀ z, ∑' a, (if z ∈ V.sup a then N a else 0) ≤ er K := by
    intro z
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun T => ?_
    have h := C17' i (Nat.lt_succ_self i) z ((T.filter fun a => z ∈ V.sup a).map ⟨Sum.inr, Sum.inr_injective⟩) (by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
      exact ⟨rfl, (Finset.mem_filter.1 hb).2⟩)
    rw [Finset.sum_map] at h
    rw [← Finset.sum_filter]
    exact h
  -- the old functions at a fixed cell: finite sum for the splitting of the series
  have old : ∀ z, ∑' a : U.ι, (if z ∈ U.sup a then supN (c.del R₀ (i + 1)) (U.val a) else 0) ≠ ⊤ := by
    intro z
    have le : ∑' a : U.ι, (if z ∈ U.sup a then supN (c.del R₀ (i + 1)) (U.val a) else 0) ≤
        ∑ k ∈ Finset.range i, er (c.C4 * c.Rj R₀ k ^ 9 * Real.exp (-(c.lam R₀ k * 2 ^ k))) := by
      rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun T => ?_
      rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (s := T.filter fun a => z ∈ U.sup a) (t := Finset.range i) (g := U.gen)
        (fun a _ => Finset.mem_range.2 (p0.pot a).1)]
      refine Finset.sum_le_sum fun k hk => le_trans (Finset.sum_le_sum fun a ha => ?_) (p0.c17 k (Finset.mem_range.1 hk) z ((T.filter fun a => z ∈ U.sup a).filter fun a => U.gen a = k)
        fun a ha => ⟨(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2⟩)
      have dk : c.del R₀ (i + 1) ≤ c.del R₀ (k + 1) := by
        have mono : ∀ n, c.del R₀ (k + 1 + n) ≤ c.del R₀ (k + 1) := fun n => by
          induction n with
          | zero => exact le_rfl
          | succ n ih => exact (FH.BR.del_anti hc hR (k + 1 + n)).trans ih
        have := mono (i - k); rwa [show k + 1 + (i - k) = i + 1 by have := Finset.mem_range.1 hk; omega] at this
      exact iSup_mono fun w => iSup_mono fun G => iSup_le fun y => le_iSup_of_le ⟨y.1, y.2.trans dk⟩ le_rfl
    exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top) le
  let A : Finset Cell → ℝ≥0∞ := fun X => if o.lift X then ∑' a, (if V.sup a = o.im X then N a else 0) else 0
  have Afin : ∀ X, A X ≠ ⊤ := by
    intro X
    by_cases hX : o.lift X
    · obtain ⟨z, hz⟩ := o.ne X hX
      obtain ⟨w, -, hw⟩ := o.mem X z hX hz
      simp only [A, if_pos hX]
      refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans (ENNReal.tsum_le_tsum fun a => ?_) (hN w))
      by_cases h : V.sup a = o.im X
      · rw [if_pos h, if_pos (h ▸ hw)]
      · rw [if_neg h]; exact zero_le _
    · simp only [A, if_neg hX]; exact ENNReal.zero_ne_top
  refine ⟨fun X => (A X).toReal, fun X h mk => ?_, fun z S hS => ?_⟩
  · rw [o.rep (i + 1) le_rfl y hh hy X h mk, o.rep i (Nat.le_succ i) y hh (hy.trans dl) X h mk]
    by_cases hX : o.lift X
    swap
    · rw [if_neg hX, if_neg hX, sub_self, abs_zero]; exact ENNReal.toReal_nonneg
    rw [if_pos hX, if_pos hX]
    obtain ⟨z, hz⟩ := o.ne X hX
    obtain ⟨v, -, hv⟩ := o.mem X z hX hz
    set w := (o.rd X h mk).1
    set G := (o.rd X h mk).2
    let f : (U.add V).ι → ℝ := fun a => if (U.add V).sup a = o.im X then ((U.add V).val a w G (cx y)).re else 0
    have d1 := summable_of_dom (f := fun a : U.ι => if U.sup a = o.im X then (U.val a w G (cx y)).re else 0)
      (N := fun a => if v ∈ U.sup a then supN (c.del R₀ (i + 1)) (U.val a) else 0) (fun a => by
        dsimp only
        by_cases h : U.sup a = o.im X
        · rw [if_pos h, if_pos (h ▸ hv)]; exact re_le_supN hy w G
        · rw [if_neg h, abs_zero, show er 0 = 0 from ENNReal.ofReal_zero]; exact zero_le _) (old _)
    have eA : A X = ∑' a, (if V.sup a = o.im X then N a else 0) := by simp only [A, if_pos hX]
    have d2 := summable_of_dom (f := fun a : V.ι => if V.sup a = o.im X then (V.val a w G (cx y)).re else 0)
      (N := fun a => if V.sup a = o.im X then N a else 0) (fun a => by
        dsimp only
        by_cases h : V.sup a = o.im X
        · rw [if_pos h, if_pos h]; exact re_le_supN hy w G
        · rw [if_neg h, if_neg h, abs_zero, show er 0 = 0 from ENNReal.ofReal_zero]) (eA ▸ Afin X)
    have split : ∑' a, f a = ∑' a : U.ι, f (Sum.inl a) + ∑' a : V.ι, f (Sum.inr a) := Summable.tsum_sum (f := f) d1.1 d2.1
    show |∑' a, f a - _| ≤ _
    rw [split]
    have : ∀ a b : ℝ, a + b - a = b := fun a b => by ring
    show |∑' a : U.ι, (if U.sup a = o.im X then (U.val a w G (cx y)).re else 0) + ∑' a : V.ι, (if V.sup a = o.im X then (V.val a w G (cx y)).re else 0) - _| ≤ _
    rw [this]
    simp only []
    rw [eA]; exact d2.2
  · -- the weighted sum
    set W : ℝ := (13 * c.Rj R₀ i) ^ 6
    have W0 : 0 ≤ W := by positivity
    have K0 : 0 ≤ K := by have := hc.pos.2.2.2.2; have : 0 ≤ c.C4 := by linarith
                          positivity
    have key : ∑ X ∈ S, er ((1 + (cdiam X : ℝ)) ^ 6) * A X ≤ er W * (27 * er K) := by
      calc ∑ X ∈ S, er ((1 + (cdiam X : ℝ)) ^ 6) * A X ≤ ∑ X ∈ S, ∑' a, (if o.lift X ∧ V.sup a = o.im X then er W * N a else 0) := by
            refine Finset.sum_le_sum fun X hX => ?_
            by_cases hl : o.lift X
            swap
            · simp only [A, if_neg hl, mul_zero]; exact zero_le _
            simp only [A, if_pos hl, hl, true_and]
            rw [← ENNReal.tsum_mul_left]
            refine ENNReal.tsum_le_tsum fun a => ?_
            by_cases h : V.sup a = o.im X
            · rw [if_pos h, if_pos h]
              refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 6)) _
              have e1 := (pot' (Sum.inr a)).2.1
              have e2 : (U.add V).sup (Sum.inr a) = V.sup a := rfl
              have e3 : (U.add V).gen (Sum.inr a) = i := rfl
              rw [e2, e3, h] at e1
              linarith [o.diam X hl]
            · rw [if_neg h, if_neg h, mul_zero]
        _ = ∑' a, ∑ X ∈ S, (if o.lift X ∧ V.sup a = o.im X then er W * N a else 0) := (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
        _ ≤ ∑' a, er W * ∑ w ∈ o.nb z, (if w ∈ V.sup a then N a else 0) := by
            refine ENNReal.tsum_le_tsum fun a => ?_
            by_cases ex : ∃ X ∈ S, o.lift X ∧ V.sup a = o.im X
            · obtain ⟨X, hX, hl, h⟩ := ex
              obtain ⟨w, hw, hw'⟩ := o.mem X z hl (hS X hX)
              rw [Finset.sum_eq_single_of_mem X hX, if_pos ⟨hl, h⟩]
              · refine mul_le_mul_left' (le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun w => if w ∈ V.sup a then N a else 0) (fun _ _ => zero_le _) hw)) _
                show N a = if w ∈ V.sup a then N a else 0
                rw [if_pos (h ▸ hw')]
              intro X' hX' hn
              rw [if_neg]; rintro ⟨hl', h'⟩
              exact hn (o.inj X' X z hl' hl (hS X' hX') (hS X hX) (h'.symm.trans h))
            · push_neg at ex
              rw [Finset.sum_eq_zero fun X hX => if_neg fun h => ex X hX h.1 h.2]; exact zero_le _
        _ = er W * ∑ w ∈ o.nb z, ∑' a, (if w ∈ V.sup a then N a else 0) := by
            rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        _ ≤ er W * ∑ w ∈ o.nb z, er K := mul_le_mul_left' (Finset.sum_le_sum fun w _ => hN w) _
        _ ≤ _ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_left' (mul_le_mul_right' (by exact_mod_cast o.nb27 z) _) _
    have re : ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * (A X).toReal ≤ W * (27 * K) := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)) key
      rw [ENNReal.toReal_sum (fun X _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Afin X)), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal W0, ENNReal.toReal_ofReal K0, ENNReal.toReal_ofNat] at h
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun X _ => ?_)) h
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    refine re.trans ?_
    have C40 : 0 ≤ c.C4 := by linarith [hc.pos.2.2.2.2]
    have e15 : c.Rj R₀ i ^ (15 : ℝ) = c.Rj R₀ i ^ 15 := by exact_mod_cast Real.rpow_natCast (c.Rj R₀ i) 15
    calc W * (27 * K) = 27 * 13 ^ 6 * c.C4 * c.Rj R₀ i ^ 15 * Real.exp (-(c.lam R₀ i * 2 ^ i)) := by simp only [W, K]; ring
      _ ≤ 27 * 13 ^ 6 * c.C4 * c.Rj R₀ i ^ 15 * Real.exp (-(c.Rj R₀ i ^ c.ν)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (lam_ge hc hR i))) (by positivity)
      _ = _ := by rw [e15]
#print axioms C_10R_of
#print axioms pre_all
#print axioms c17_of_out
end FH.W
