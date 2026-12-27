/-
FH.CN_Flag: **the clause (C12) of `LCr` is false for the path model `pmC` when the edges of the mark list cross the trial cubes of a flag.**
In `pmC` a trial cube whose wall meets an edge marker is not admitted (`plB` in `adC`; text C.11(c), l. 1254: "no trial or flag wall in (C5)-(C9) has one"). `LCr.C12` quantifies over ALL mark lists `G` in the cube, with no
relation between `G` and the balls `B(x_i,16r_i)`. If `G` holds a vertical line of edge markers through the ball of a flag (`Col`), every trial cube of that flag has a crossing edge, so the whole list fails with probability ONE
(`fail_one`), at a cost of about `2r` edges, while (C12) claims `exp(C_cl k(G) - c_cl r^{3/2})`.
Results (no axioms, no `sorry`): `fail_one`; `C12_col`: (C12) forces `c_cl r^{3/2} ≤ (C_cl + a) k(G)`, where `e^{-a k(G)}` is the cost of inserting the units of `G` in the kernel (`a = 0` if `G` has only edges, `ker_ed`); `no_LCr`.
-/
import FH.R6_Geo
import FH.R6_Fin
import FH.R6_LocR
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.CN
open FHG (er)
open FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
lemma cdf_eq {p x : ℝ} (hp : 0 < p) (h : |x| < p / 2) : cdf p x = x := by
  have : round (x / p) = 0 := by
    rw [round_eq_zero_iff, Set.mem_Ico, le_div_iff₀ hp, div_lt_iff₀ hp]
    obtain ⟨a, b⟩ := abs_lt.1 h
    constructor <;> linarith
  unfold cdf; rw [this]; simp
/-- `G` contains a vertical line of edge markers over the site `x`, from the height of the centre `a` to `2r` above it (times modulo the period) -/
def Col (G : Finset (MkB d J)) (a : ℝ × ℝ × ℝ) (r : ℝ) (x : Pl d) : Prop :=
  |((x.1 : ℕ) : ℝ) - a.1| ≤ r / 20 ∧ |((x.2 : ℕ) : ℝ) - a.2.1| ≤ r / 20 ∧
    ∀ k : ℤ, a.2.2 ≤ k + 1 / 2 → (k : ℝ) + 1 / 2 ≤ a.2.2 + 2 * r → ∃ nm hd, MkB.ed ((x, tj J k), none) nm hd ∈ G
/-- the line meets the upper face of every trial cube -/
theorem col_face {G : Finset (MkB d J)} {a : ℝ × ℝ × ℝ} {r : ℝ} {x : Pl d} (hG : Col G a r x) {Q : Box} (h : Tb a r Q) (h3 : 3000 ≤ r) (hJ : 200 * r ≤ J) :
    ∃ z ∈ G, z.isEd = true ∧ z.cell ∈ cls' (d := d) (J := J) Q ∧ ¬ 0 < dep Q z.cell := by
  have s1 := h.s1; have L := abs_le.1 h.L.2; have ln := h.len
  have L2 : (Q.L2 : ℝ) = Q.L1 := by rw [h.L.1]
  have t := abs_le.1 h.t
  set c := Q.t0 + Q.len / 2 with hc
  set k : ℤ := ⌈c + Q.len / 2 - 1⌉ with hk
  have k1 : c + Q.len / 2 - 1 ≤ k := Int.le_ceil _
  have k2 : (k : ℝ) < c + Q.len / 2 - 1 + 1 := Int.ceil_lt_add_one _
  obtain ⟨nm, hd, hm⟩ := hG.2.2 k (by linarith) (by linarith)
  refine ⟨_, hm, rfl, ?_⟩
  have hJ0 : (0:ℝ) < J := dpos
  have p3 : ((pos ((x, tj J k), none) : ℝ × ℝ × ℝ)).2.2 = k + 1 / 2 - J * ((k / (J:ℤ) : ℤ) : ℝ) := by
    have hJz : (J : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne J)
    have e : (((tj J k : Fin J) : ℕ) : ℤ) = k - J * (k / (J:ℤ)) := by
      show ((k % J).toNat : ℤ) = _
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hJz), Int.emod_def]
    have e' : (((tj J k : Fin J) : ℕ) : ℝ) = k - J * ((k / (J:ℤ) : ℤ) : ℝ) := by exact_mod_cast e
    show (((tj J k : Fin J) : ℕ) : ℝ) + 1 / 2 + (if (none : Option (Fin 3)) = some 2 then 1 / 2 else 0) = _
    rw [if_neg (by simp), e']; ring
  have w : ∀ (y : ℝ) (m : ℤ), cdf J (y - J * m) = cdf J y := fun y m => by
    unfold cdf
    rw [show (y - J * m) / J = y / J - (m:ℝ) by field_simp, round_sub_intCast]; push_cast; ring
  have r3 : cdf J ((pos ((x, tj J k), none) : ℝ × ℝ × ℝ).2.2 - (Q.t0 + Q.len / 2)) = k + 1 / 2 - c := by
    rw [p3, show (k:ℝ) + 1 / 2 - J * ((k / (J:ℤ) : ℤ) : ℝ) - (Q.t0 + Q.len / 2) = (k + 1 / 2 - c) - J * ((k / (J:ℤ) : ℤ) : ℝ) by rw [hc]; ring, w]
    exact cdf_eq hJ0 (by rw [abs_lt]; constructor <;> linarith)
  have p1 : ((pos ((x, tj J k), none) : ℝ × ℝ × ℝ)).1 = (x.1 : ℕ) := by show (((x.1 : ℕ):ℝ)) + (if (none : Option (Fin 3)) = some 0 then 1 / 2 else 0) = _; rw [if_neg (by simp), add_zero]
  have p2 : ((pos ((x, tj J k), none) : ℝ × ℝ × ℝ)).2.1 = (x.2 : ℕ) := by show (((x.2 : ℕ):ℝ)) + (if (none : Option (Fin 3)) = some 1 then 1 / 2 else 0) = _; rw [if_neg (by simp), add_zero]
  have q1 := rl (dpos (d := d)) ((cdf_le dpos _).trans hG.1) h.x1
  have q2 := rl (dpos (d := d)) ((cdf_le dpos _).trans hG.2.1) h.x2
  constructor
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · show |cdf d ((pos ((x, tj J k), none) : ℝ × ℝ × ℝ).1 - _)| < _; rw [p1]; linarith
    · show |cdf d ((pos ((x, tj J k), none) : ℝ × ℝ × ℝ).2.1 - _)| < _; rw [p2]; linarith
    · show |cdf J ((pos ((x, tj J k), none) : ℝ × ℝ × ℝ).2.2 - (Q.t0 + Q.len / 2))| < _
      rw [r3, abs_lt]; constructor <;> linarith
  · rw [not_lt]
    show min ((Q.L1:ℝ) / 2 - |cdf d _|) (min (Q.L2 / 2 - |cdf d _|) (Q.len / 2 - |cdf J ((pos ((x, tj J k), none) : ℝ × ℝ × ℝ).2.2 - (Q.t0 + Q.len / 2))|)) - 1 / 2 ≤ 0
    rw [sub_nonpos]
    refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
    rw [r3]; have := le_abs_self ((k:ℝ) + 1 / 2 - c); linarith
variable (P : Params) (hor : Bool) (g : ℝ)
/-- a cube crossed by the line is not admitted, for any history -/
theorem not_adm {G : Finset (MkB d J)} {a : ℝ × ℝ × ℝ} {r : ℝ} {x : Pl d} (hG : Col G a r x) {Q : CbB d J} (h : Tb a r Q.1) (h3 : 3000 ≤ r) (hJ : 200 * r ≤ J) (ω : HB d J) :
    ¬ (pmC d J P hor).adm g Q ((pmC d J P hor).ext Q ω G) := by
  classical
  obtain ⟨z, z1, z2, z3, z4⟩ := col_face hG h h3 hJ
  intro ha
  have ha' : adC P g Q.1 (extC Q.1 ω.1 G) := ha
  exact ha'.2.1 z (Finset.mem_filter.2 ⟨z1, z4⟩) z2 z3
/-- the uniform law of the trial lists, for any path model -/
theorem tr_ae (M : PM) (a : M.Pt) (r : ℝ) (n : ℕ) (L : ∀ c, IsProbabilityMeasure (M.law c a r)) {p : M.Cb → Prop} (hp : ∀ c, ∀ᵐ Q ∂M.law c a r, p Q) :
    M.trLaw a r n Set.univ = 1 ∧ ∀ᵐ s ∂M.trLaw a r n, ∀ i, p (s.2 i) := by
  have me : ∀ v : M.Conv, Measurable fun Q : Fin n → M.Cb => (v, Q) := fun v => measurable_const.prodMk measurable_id
  constructor
  · unfold PM.trLaw
    rw [Measure.smul_apply, Measure.finset_sum_apply]
    simp only [Measure.map_apply (me _) MeasurableSet.univ, Set.preimage_univ, measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  · unfold PM.trLaw
    refine Measure.ae_smul_measure ?_ _
    rw [ae_iff, Measure.finset_sum_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    have h : ∀ᵐ Q ∂Measure.pi fun _ : Fin n => M.law v a r, ∀ k, p (Q k) := ae_all_iff.2 fun k =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => M.law v a r) k).ae (hp v)
    rw [ae_iff] at h
    set N := toMeasurable (Measure.pi fun _ : Fin n => M.law v a r) {Q | ¬ ∀ k, p (Q k)}
    have hN : MeasurableSet N := measurableSet_toMeasurable _ _
    have h0 : (Measure.pi fun _ : Fin n => M.law v a r) N = 0 := by rw [measure_toMeasurable]; exact h
    refine measure_mono_null (t := Prod.snd ⁻¹' N) (fun q hq => subset_toMeasurable _ _ hq) ?_
    rw [Measure.map_apply (me v) (measurable_snd hN)]
    exact h0
/-- **the trial list of the flag fails with probability one** -/
theorem fail_one {G : Finset (MkB d J)} {a : ℝ × ℝ × ℝ} {r : ℝ} {x : Pl d} (hG : Col G a r x) (h3 : 3000 ≤ r) (hp : 200 * r ≤ min (d : ℝ) J) (n : ℕ) (ω : HB d J) :
    ∫⁻ s, er ((pmC d J P hor).fail g s ω G) ∂(pmC d J P hor).trLaw a r n = 1 := by
  classical
  obtain ⟨pr, ae⟩ := tr_ae (pmC d J P hor) a r n (fun c => (lawC c a h3 hp).1) (p := fun Q => Tb a r Q.1) fun c => (lawC c a h3 hp).2
  have ae : ∀ᵐ s ∂(pmC d J P hor).trLaw a r n, er ((pmC d J P hor).fail g s ω G) = 1 := by
    filter_upwards [ae] with s hs
    have : (pmC d J P hor).fail g s ω G = 1 := if_pos fun i => not_adm P hor g hG (hs i) h3 (hp.trans (min_le_right _ _)) ω
    rw [this]; exact ENNReal.ofReal_one
  rw [lintegral_congr_ae ae, lintegral_one, pr]
/-- the kernel sees only the UNITS of the mark list -/
theorem ker_ed (Q : CbB d J) {G : Finset (MkB d J)} (h : ∀ z ∈ G, z.isEd = true) (e) : (pmC d J P hor).ker g Q G e = (pmC d J P hor).ker g Q ∅ e := by
  have u : unB G = unB (∅ : Finset (MkB d J)) := by
    have a : unB G = [] := by
      unfold unB; rw [List.filterMap_eq_nil_iff]; intro z hz
      have := h z (Finset.mem_toList.1 hz)
      cases z <;> simp_all [MkB.isEd, MkB.act]
    have b : unB (∅ : Finset (MkB d J)) = [] := by simp [unB]
    rw [a, b]
  have gl : (glu Q.1 G : ExB d J → _) = glu Q.1 ∅ := by funext e c t; unfold glu; rw [u]
  show kerC P g Q.1 G e = kerC P g Q.1 ∅ e
  unfold kerC; rw [gl]
/-- the arithmetic of the counterexample, for any path model: one flag that fails with probability one -/
theorem C12_abs {M : PM} {ok : Finset M.Cell → ML M → Prop} {g R : ℝ} {U : Pot M} {r₀ K Ccl ccl Clow : ℝ} (H : LCr M ok g R U r₀ K Ccl ccl Clow)
    {Q : M.Cb} {e : M.Ext} (h1 : R ≤ M.side Q) (h2 : M.side Q ≤ 2 * R) (ha : M.adm g Q e) (hpl : M.plain Q e) {G : ML M} (ho : ok (M.cells Q) G)
    (hG : ∀ z ∈ G, M.mcell z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q (M.mcell z)) {a : M.Pt} {r : ℝ} (r0 : r₀ ≤ r) (r1 : r ≤ M.side Q / K)
    (hB : ∀ z ∈ M.B a (16 * r), z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q z) (f1 : ∀ n ω, ∫⁻ s, er (M.fail g s ω G) ∂M.trLaw a r n = 1) {b : ℝ}
    (hf : ∫⁻ ω, er (Real.exp (U.on (M.cells Q) 0 ω ∅).re) ∂M.ker g Q ∅ e ≠ ⊤)
    (hu : er (Real.exp (-(b * M.kE G))) * ∫⁻ ω, er (Real.exp (U.on (M.cells Q) 0 ω ∅).re) ∂M.ker g Q ∅ e ≤ ∫⁻ ω, er (Real.exp (U.on (M.cells Q) 0 ω G).re) ∂M.ker g Q G e) :
    ccl * r ^ (3 / 2 : ℝ) ≤ (Ccl + b) * M.kE G := by
  have A := H.C12 Q e h1 h2 ha hpl G 1 (fun _ => a) (fun _ => r) ho hG (fun _ => ⟨r0, r1⟩) (fun _ => hB) (fun i j hij => absurd (Subsingleton.elim i j) hij)
  have L := (H.C13 Q e h1 h2 ha hpl).2
  have D0 : ∫⁻ ω, er (Real.exp (U.on (M.cells Q) 0 ω ∅).re) ∂M.ker g Q ∅ e ≠ 0 := fun h0 => by
    rw [h0, mul_zero, nonpos_iff_eq_zero] at L
    exact absurd (ENNReal.ofReal_eq_zero.1 L) (not_le.2 (Real.exp_pos _))
  simp only [Fin.sum_univ_one, Fin.prod_univ_one, f1, mul_one] at A
  have A' := hu.trans A
  rw [mul_comm (lintegral _ _) (er _)] at A'
  have B := (ENNReal.mul_le_mul_right D0 hf).1 A'
  have B := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 B
  have B := Real.exp_le_exp.1 B
  linarith
/-- **what (C12) says about a flag crossed by a line of edges.** `b`: price of the units of `G` in the kernel (hypothesis `hu`; it holds with `b = 0` and equality if `G` has edges only and `U = 0`) -/
theorem C12_col {ok : Finset (pmC d J P hor).Cell → ML (pmC d J P hor) → Prop} {R : ℝ} {U : Pot (pmC d J P hor)} {r₀ K Ccl ccl Clow : ℝ} (H : LCr (pmC d J P hor) ok g R U r₀ K Ccl ccl Clow)
    {Q : CbB d J} {e : ExB d J} (h1 : R ≤ Q.1.s) (h2 : Q.1.s ≤ 2 * R) (ha : (pmC d J P hor).adm g Q e) {G : Finset (MkB d J)} (ho : ok ((pmC d J P hor).cells Q) G)
    (hG : ∀ z ∈ G, z.cell ∈ cls' (d := d) (J := J) Q.1 ∧ Q.1.s / 6 ≤ dep Q.1 z.cell) {a : ℝ × ℝ × ℝ} {r : ℝ} {x : Pl d} (r0 : r₀ ≤ r) (r1 : r ≤ Q.1.s / K) (h3 : 3000 ≤ r) (hp : 200 * r ≤ min (d : ℝ) J)
    (hB : ∀ z ∈ Bl (d := d) (J := J) a (16 * r), z ∈ cls' (d := d) (J := J) Q.1 ∧ Q.1.s / 6 ≤ dep Q.1 z) (hc : Col G a r x) {b : ℝ}
    (hf : ∫⁻ ω, er (Real.exp (U.on ((pmC d J P hor).cells Q) 0 ω ∅).re) ∂(pmC d J P hor).ker g Q ∅ e ≠ ⊤)
    (hu : er (Real.exp (-(b * (pmC d J P hor).kE G))) * ∫⁻ ω, er (Real.exp (U.on ((pmC d J P hor).cells Q) 0 ω ∅).re) ∂(pmC d J P hor).ker g Q ∅ e ≤
      ∫⁻ ω, er (Real.exp (U.on ((pmC d J P hor).cells Q) 0 ω G).re) ∂(pmC d J P hor).ker g Q G e) :
    ccl * r ^ (3 / 2 : ℝ) ≤ (Ccl + b) * (pmC d J P hor).kE G :=
  C12_abs H h1 h2 ha (ha : adC P g Q.1 e).2.1 ho hG r0 r1 hB (fun n ω => fail_one P hor g hc h3 hp n ω) hf hu
/-- the case of a list with edges only, at stage 0 -/
theorem C12_ed {ok : Finset (pmC d J P hor).Cell → ML (pmC d J P hor) → Prop} {R : ℝ} {r₀ K Ccl ccl Clow : ℝ} (H : LCr (pmC d J P hor) ok g R (Pot.zero _) r₀ K Ccl ccl Clow)
    {Q : CbB d J} {e : ExB d J} (h1 : R ≤ Q.1.s) (h2 : Q.1.s ≤ 2 * R) (ha : (pmC d J P hor).adm g Q e) {G : Finset (MkB d J)} (ho : ok ((pmC d J P hor).cells Q) G) (he : ∀ z ∈ G, z.isEd = true)
    (hG : ∀ z ∈ G, z.cell ∈ cls' (d := d) (J := J) Q.1 ∧ Q.1.s / 6 ≤ dep Q.1 z.cell) {a : ℝ × ℝ × ℝ} {r : ℝ} {x : Pl d} (r0 : r₀ ≤ r) (r1 : r ≤ Q.1.s / K) (h3 : 3000 ≤ r) (hp : 200 * r ≤ min (d : ℝ) J)
    (hB : ∀ z ∈ Bl (d := d) (J := J) a (16 * r), z ∈ cls' (d := d) (J := J) Q.1 ∧ Q.1.s / 6 ≤ dep Q.1 z) (hc : Col G a r x) :
    ccl * r ^ (3 / 2 : ℝ) ≤ Ccl * (pmC d J P hor).kE G := by
  have on0 : ∀ X y ω G, (Pot.zero (pmC d J P hor)).on X y ω G = 0 := fun X y ω G => by simp [Pot.on, Pot.zero]
  have fin : IsFiniteMeasure ((pmC d J P hor).ker g Q ∅ e) := kerC_fin P g Q.1 (len_lt Q) ∅ e
  have := C12_col P hor g H h1 h2 ha ho hG r0 r1 h3 hp hB hc (b := 0) (by
    simp only [on0, Complex.zero_re, Real.exp_zero, er, ENNReal.ofReal_one, lintegral_one]; exact measure_ne_top _ _) (by
    rw [ker_ed P hor g Q he]; simp only [on0, zero_mul, neg_zero, Real.exp_zero, er, ENNReal.ofReal_one, one_mul]; exact le_rfl)
  simpa using this
/-! ## the hypotheses can be met: a line in the middle of any cube -/
lemma tp_near (y : ℝ) (n : ℕ) [NeZero n] (v : ℕ) (hv : (v : ℤ) = ⌊y⌋ % n) (z : ℝ) : |cdf n (z - y)| ≤ |cdf n (z - v)| + 1 := by
  have h : ((v : ℕ) : ℝ) = ⌊y⌋ - n * ((⌊y⌋ / (n:ℤ) : ℤ) : ℝ) := by rw [Int.emod_def] at hv; exact_mod_cast hv
  have k := cdf_min (dpos (d := n)) ((v:ℝ) - y) (-(⌊y⌋ / (n:ℤ)))
  have a := Int.floor_le y; have b := Int.lt_floor_add_one y
  have e : |cdf n ((v:ℝ) - y)| ≤ 1 := by
    refine k.trans ?_
    rw [h, abs_le]; push_cast; constructor <;> linarith
  have t := cdf_tri (dpos (d := n)) (z - v) ((v:ℝ) - y)
  rw [show z - (v:ℝ) + (v - y) = z - y by ring] at t; linarith
/-- **in every admissible cube of side `≥ 300 000` there is a list of at most `3r` edges for which (C12) fails when `r` is large.** So a class `LCr` whose property `ok` allows such lists is EMPTY for large radii: with `ok` = all lists, `U = 0`, every `r` in `[max(r₀,3000), s/max(K,100)]` satisfies `c_cl r^{3/2} ≤ 3 C_cl r` -/
theorem no_LCr {R : ℝ} {r₀ K Ccl ccl Clow : ℝ} (hC : 0 ≤ Ccl) (H : LCr (pmC d J P hor) (fun _ _ => True) g R (Pot.zero _) r₀ K Ccl ccl Clow)
    {Q : CbB d J} {e : ExB d J} (h1 : R ≤ Q.1.s) (h2 : Q.1.s ≤ 2 * R) (ha : (pmC d J P hor).adm g Q e) {r : ℝ} (r0 : r₀ ≤ r) (r1 : r ≤ Q.1.s / K) (h3 : 3000 ≤ r) (h4 : 100 * r ≤ Q.1.s) :
    ccl * r ^ (3 / 2 : ℝ) ≤ Ccl * (3 * r) := by
  classical
  obtain ⟨⟨hl, c1, c2, c3⟩, s1, sd, sJ, -⟩ := Q.2
  have hd0 : (0:ℝ) < d := dpos
  have hJ0 : (0:ℝ) < J := dpos
  let y1 : ℝ := Q.1.x1 + ((Q.1.L1 : ℝ) - 1) / 2
  let y2 : ℝ := Q.1.x2 + ((Q.1.L2 : ℝ) - 1) / 2
  let c : ℝ := Q.1.t0 + Q.1.len / 2
  let x : Pl d := tp d (⌊y1⌋, ⌊y2⌋)
  have hdz : (d : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have x1 : (((x.1 : ℕ)) : ℤ) = ⌊y1⌋ % d := Int.toNat_of_nonneg (Int.emod_nonneg _ hdz)
  have x2 : (((x.2 : ℕ)) : ℤ) = ⌊y2⌋ % d := Int.toNat_of_nonneg (Int.emod_nonneg _ hdz)
  let a : ℝ × ℝ × ℝ := ((x.1 : ℕ), (x.2 : ℕ), c)
  have L := abs_le.1 c2
  have b0 : ((b₀ : ℕ) : ℝ) = 256 := by norm_num [b₀]
  have L2 : (Q.1.L2 : ℝ) = Q.1.L1 := by rw [c1]
  have dp : ∀ z : RC d J, dP d J (pos z) a ≤ 16 * r + 1 / 2 → z ∈ cls' (d := d) (J := J) Q.1 ∧ Q.1.s / 6 ≤ dep Q.1 z := fun z hz => by
    obtain ⟨z1, z23⟩ := max_le_iff.1 hz; obtain ⟨z2, z3⟩ := max_le_iff.1 z23
    have w1 := tp_near y1 d _ x1 (pos z).1
    have w2 := tp_near y2 d _ x2 (pos z).2.1
    have w1' : |cdf d ((pos z).1 - y1)| ≤ 16 * r + 3 / 2 := by have : |cdf d ((pos z).1 - ((x.1 : ℕ) : ℝ))| ≤ _ := z1; linarith
    have w2' : |cdf d ((pos z).2.1 - y2)| ≤ 16 * r + 3 / 2 := by have : |cdf d ((pos z).2.1 - ((x.2 : ℕ) : ℝ))| ≤ _ := z2; linarith
    have w3' : |cdf J ((pos z).2.2 - c)| ≤ 16 * r + 1 / 2 := z3
    rw [b0] at L
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
    · show |cdf d ((pos z).1 - y1)| < _; linarith
    · show |cdf d ((pos z).2.1 - y2)| < _; linarith
    · show |cdf J ((pos z).2.2 - c)| < _; rw [c3]; linarith
    · show _ ≤ min ((Q.1.L1:ℝ) / 2 - |cdf d ((pos z).1 - y1)|) (min (Q.1.L2 / 2 - |cdf d ((pos z).2.1 - y2)|) (Q.1.len / 2 - |cdf J ((pos z).2.2 - c)|)) - 1 / 2
      rw [le_sub_iff_add_le, c3]
      refine le_min ?_ (le_min ?_ ?_) <;> linarith
  let S : Finset ℤ := Finset.Icc ⌈c - 1 / 2⌉ ⌊c + 2 * r - 1 / 2⌋
  let G : Finset (MkB d J) := S.image fun k => MkB.ed ((x, tj J k), none) (0, x, 0) true
  have hS : ∀ k ∈ S, c - 1 / 2 ≤ k ∧ (k:ℝ) ≤ c + 2 * r - 1 / 2 := fun k hk => by
    obtain ⟨k1, k2⟩ := Finset.mem_Icc.1 hk; exact ⟨Int.ceil_le.1 k1, Int.le_floor.1 k2⟩
  have hc : Col G a r x := ⟨by show |((x.1:ℕ):ℝ) - ((x.1:ℕ):ℝ)| ≤ _; rw [sub_self, abs_zero]; linarith, by show |((x.2:ℕ):ℝ) - ((x.2:ℕ):ℝ)| ≤ _; rw [sub_self, abs_zero]; linarith, fun k k1 k2 => by
    refine ⟨(0, x, 0), true, Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩)⟩
    · have : c ≤ (k:ℝ) + 1 / 2 := k1; linarith
    · have : (k:ℝ) + 1 / 2 ≤ c + 2 * r := k2; linarith⟩
  have hGc : ∀ z ∈ G, z.cell ∈ cls' (d := d) (J := J) Q.1 ∧ Q.1.s / 6 ≤ dep Q.1 z.cell := fun z hz => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨k1, k2⟩ := hS k hk
    refine dp _ ?_
    have p1 : ((pos ((x, tj J k), none) : ℝ × ℝ × ℝ)).1 = (x.1 : ℕ) := by show (((x.1 : ℕ):ℝ)) + (if (none : Option (Fin 3)) = some 0 then 1 / 2 else 0) = _; rw [if_neg (by simp), add_zero]
    have p2 : ((pos ((x, tj J k), none) : ℝ × ℝ × ℝ)).2.1 = (x.2 : ℕ) := by show (((x.2 : ℕ):ℝ)) + (if (none : Option (Fin 3)) = some 1 then 1 / 2 else 0) = _; rw [if_neg (by simp), add_zero]
    have p3 : ((pos ((x, tj J k), none) : ℝ × ℝ × ℝ)).2.2 = k + 1 / 2 - J * ((k / (J:ℤ) : ℤ) : ℝ) := by
      have hJz : (J : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne J)
      have e : (((tj J k : Fin J) : ℕ) : ℤ) = k - J * (k / (J:ℤ)) := by
        show ((k % J).toNat : ℤ) = _
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hJz), Int.emod_def]
      have e' : (((tj J k : Fin J) : ℕ) : ℝ) = k - J * ((k / (J:ℤ) : ℤ) : ℝ) := by exact_mod_cast e
      show (((tj J k : Fin J) : ℕ) : ℝ) + 1 / 2 + (if (none : Option (Fin 3)) = some 2 then 1 / 2 else 0) = _
      rw [if_neg (by simp), e']; ring
    show max |cdf d ((pos ((x, tj J k), none) : ℝ × ℝ × ℝ).1 - ((x.1 : ℕ):ℝ))| (max |cdf d ((pos ((x, tj J k), none) : ℝ × ℝ × ℝ).2.1 - ((x.2 : ℕ):ℝ))| |cdf J ((pos ((x, tj J k), none) : ℝ × ℝ × ℝ).2.2 - c)|) ≤ _
    rw [p1, p2, p3, sub_self, sub_self]
    have z0 : ∀ n : ℕ, |cdf n 0| = 0 := fun n => by unfold cdf; simp
    rw [z0]
    refine max_le (by linarith) (max_le (by linarith) ?_)
    refine (cdf_min hJ0 _ (-(k / (J:ℤ)))).trans ?_
    rw [abs_le]; push_cast; constructor <;> linarith
  have F := C12_ed P hor g H h1 h2 ha (G := G) trivial (fun z hz => by obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz; rfl) hGc (a := a) (r := r) (x := x) r0 r1 h3
    (le_min (by linarith) (by linarith)) (fun z hz => dp z (Finset.mem_filter.1 hz).2) hc
  refine F.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have n1 : (pmC d J P hor).kE G ≤ S.card := by
    show (G.filter fun z : MkB d J => z.head = true).card ≤ _
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  have n2 : ((S.card : ℕ) : ℝ) ≤ 2 * r + 1 := by
    have : S.card = (⌊c + 2 * r - 1 / 2⌋ + 1 - ⌈c - 1 / 2⌉).toNat := Int.card_Icc _ _
    have k1 := Int.floor_le (c + 2 * r - 1 / 2); have k2 := Int.le_ceil (c - 1 / 2)
    have : ((S.card : ℕ) : ℤ) ≤ max (⌊c + 2 * r - 1 / 2⌋ + 1 - ⌈c - 1 / 2⌉) 0 := by rw [this]; exact (Int.toNat_eq_max _).le
    have : ((S.card : ℕ) : ℝ) ≤ max ((⌊c + 2 * r - 1 / 2⌋ : ℝ) + 1 - ⌈c - 1 / 2⌉) 0 := by exact_mod_cast this
    exact this.trans (max_le (by linarith) (by linarith))
  have : (((pmC d J P hor).kE G : ℕ) : ℝ) ≤ S.card := by exact_mod_cast n1
  linarith
end FH.CN
#print axioms FH.CN.col_face
#print axioms FH.CN.fail_one
#print axioms FH.CN.C12_col
#print axioms FH.CN.C12_ed
#print axioms FH.CN.no_LCr
