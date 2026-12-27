/-
FH.DR_Upper: second reading of Part D: an elementary upper bound `Z ≤ exp(1056 τ |Q|)` for the free kernel of FH.Core (`μ = 0`, zero field, zero
potential, `0 ≤ g ≤ 1`, no prescribed action), and what it shows about statements in which the pressure `p` is a free number: `D_14`, `D_20`,
`D_21` as written in FH.D_Stmt1 are FALSE when the bound `Mp` for the pressure exceeds the constant `1056τ + 1`. No axioms, no `sorry`.
-/
import FH.DR_Sat2
import Mathlib.Analysis.SpecialFunctions.Exponential
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.DR
open FH Letter FH.Fin

theorem simplex_meas (Q : Box) (n : ℕ) : MeasurableSet (simplex Q n) := by
  have : simplex Q n = (⋂ i, ⋂ j, {ts : Fin n → ℝ | i < j → ts i < ts j}) ∩ ⋂ i, ({ts | Q.t0 < ts i} ∩ {ts | ts i < Q.t1}) := by
    ext ts; simp only [simplex, StrictMono, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [this]
  refine MeasurableSet.inter (.iInter fun i => .iInter fun j => ?_) (.iInter fun i => ?_)
  · by_cases hij : i < j
    · simp only [hij, true_imp_iff]; exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
    · simp [hij]
  · exact (measurableSet_lt measurable_const (measurable_pi_apply i)).inter (measurableSet_lt (measurable_pi_apply i) measurable_const)

/-- Lemma D.1 as an upper bound: `vol{t₁<…<t_n} ≤ ℓ^n/n!` -/
theorem simplex_vol (Q : Box) (n : ℕ) : volume (simplex Q n) ≤ ENNReal.ofReal (Q.len ^ n / n.factorial) := by
  classical
  let e : Equiv.Perm (Fin n) → (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := fun σ => MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ
  have he : ∀ σ f, e σ f = f ∘ σ.symm := by
    intro σ f; ext i
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) σ f (σ.symm i)
    simpa [e] using this
  have hv : ∀ σ, volume (e σ ⁻¹' simplex Q n) = volume (simplex Q n) := fun σ =>
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ).measure_preimage (simplex_meas Q n).nullMeasurableSet
  have hdis : Pairwise (Function.onFun Disjoint fun σ => e σ ⁻¹' simplex Q n) := by
    intro σ σ' hne
    rw [Function.onFun, Set.disjoint_left]
    intro ts h1 h2
    simp only [Set.mem_preimage, he] at h1 h2
    have hr : Set.range (ts ∘ σ.symm) = Set.range (ts ∘ σ'.symm) := by
      rw [σ.symm.surjective.range_comp, σ'.symm.surjective.range_comp]
    have heq : ts ∘ σ.symm = ts ∘ σ'.symm := (h1.1.range_inj h2.1).1 hr
    have hinj : Function.Injective ts := by
      have := h1.1.injective.comp σ.injective
      have e1 : (ts ∘ σ.symm) ∘ σ = ts := by ext i; simp
      rwa [e1] at this
    apply hne
    have : σ.symm = σ'.symm := Equiv.ext fun i => hinj (congrFun heq i)
    exact Equiv.symm_bijective.injective this
  have hsum : (n.factorial : ℝ≥0∞) * volume (simplex Q n) ≤ ENNReal.ofReal (Q.len ^ n) := by
    calc (n.factorial : ℝ≥0∞) * volume (simplex Q n) = ∑ σ : Equiv.Perm (Fin n), volume (e σ ⁻¹' simplex Q n) := by
          simp [hv, Fintype.card_perm]
      _ = volume (⋃ σ, e σ ⁻¹' simplex Q n) := by
          rw [measure_iUnion hdis fun σ => (e σ).measurable (simplex_meas Q n), tsum_fintype]
      _ ≤ volume (Set.univ.pi fun _ : Fin n => Set.Ioo Q.t0 Q.t1) := by
          refine measure_mono (Set.iUnion_subset fun σ ts h i _ => ?_)
          have h := h.2 (σ i)
          rw [he] at h; simpa using h
      _ = ENNReal.ofReal (Q.len ^ n) := by
          rw [volume_pi_pi]
          simp [Real.volume_Ioo, Box.t1, ENNReal.ofReal_pow Q.hlen.le]
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [ENNReal.ofReal_div_of_pos hf, ENNReal.le_div_iff_mul_le (by left; simp [hf.ne', n.factorial_ne_zero]) (by left; simp), mul_comm]
  simpa using hsum

/-- the free events allowed in `R` -/
def okEv (R : Finset Site) : Finset FreeEvent :=
  (R ×ˢ (Finset.univ : Finset (Bool × Letter × Letter × Letter × Letter))).image (fun q => .move q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2) ∪
  (R ×ˢ (Finset.univ : Finset (Letter × Letter))).image fun q => .pin q.1 q.2.1 q.2.2

theorem mem_okEv {R : Finset Site} {ev : FreeEvent} (h : ev.ok R) : ev ∈ okEv R := by
  unfold okEv
  cases ev with
  | move x o a b a' b' => exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(x, o, a, b, a', b'), by simp [h.1], rfl⟩)
  | pin x a a' => exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(x, a, a'), by simp [h.1], rfl⟩)
theorem card_okEv (R : Finset Site) : (okEv R).card ≤ 528 * R.card := by
  have c4 : Fintype.card Letter = 4 := rfl
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_image_le (s := R ×ˢ (Finset.univ : Finset (Bool × Letter × Letter × Letter × Letter)))
    (f := fun q => FreeEvent.move q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)
  have h2 := Finset.card_image_le (s := R ×ˢ (Finset.univ : Finset (Letter × Letter))) (f := fun q => FreeEvent.pin q.1 q.2.1 q.2.2)
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, c4] at h1 h2
  omega

/-- **Free upper bound.** -/
theorem kernel_le (P : Params) (hμ : P.μ = 0) {g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ 1) (Φ : History → ℝ) (hΦ : ∀ h, Φ h = 0) (Q : Box) (w w' : Word) :
    kernel P g 0 Φ Q w w' [] ≤ ENNReal.ofReal (Real.exp (1056 * P.τ * Q.vol)) := by
  classical
  have hτ := P.hτ
  have hamp : ∀ ev, 0 ≤ amplitude P g ev ∧ amplitude P g ev ≤ 2 * P.τ := by
    intro ev; cases ev with
    | move => exact ⟨by simp only [amplitude]; positivity, by simp only [amplitude]; linarith⟩
    | pin =>
      have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      refine ⟨by simp only [amplitude]; positivity, ?_⟩
      simp only [amplitude]
      have : Real.sqrt 2 * g ≤ 2 * 1 := mul_le_mul h2 h1 h0 (by norm_num)
      nlinarith
  set F := okEv Q.sites with hF
  set y : ℝ := 2 * P.τ * F.card * Q.len with hy
  have hlen := Q.hlen
  have hy0 : 0 ≤ y := by positivity
  have term : ∀ n, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex Q n, weight P g 0 Φ Q w w' [] ts ev ≤ ENNReal.ofReal (y ^ n / n.factorial) := by
    intro n
    have hle : ∀ ev : Fin n → FreeEvent, ∫⁻ ts in simplex Q n, weight P g 0 Φ Q w w' [] ts ev ≤
        if ev ∈ Fintype.piFinset (fun _ : Fin n => F) then ENNReal.ofReal ((2 * P.τ) ^ n * (Q.len ^ n / n.factorial)) else 0 := by
      intro ev
      split_ifs with hev
      · have hw : ∀ ts, weight P g 0 Φ Q w w' [] ts ev ≤ ENNReal.ofReal ((2 * P.τ) ^ n) := by
          intro ts
          unfold weight; simp only
          split_ifs
          · refine ENNReal.ofReal_le_ofReal ?_
            rw [hμ, hΦ]; simp only [mul_zero, zero_mul, Pi.zero_apply, Finset.sum_const_zero, add_zero, Real.exp_zero, mul_one]
            calc ∏ i, amplitude P g (ev i) ≤ ∏ _i : Fin n, 2 * P.τ := Finset.prod_le_prod (fun i _ => (hamp _).1) fun i _ => (hamp _).2
              _ = _ := by simp
          · exact zero_le _
        calc _ ≤ ∫⁻ _ in simplex Q n, ENNReal.ofReal ((2 * P.τ) ^ n) := lintegral_mono hw
          _ = ENNReal.ofReal ((2 * P.τ) ^ n) * volume (simplex Q n) := by simp
          _ ≤ ENNReal.ofReal ((2 * P.τ) ^ n) * ENNReal.ofReal (Q.len ^ n / n.factorial) := by gcongr; exact simplex_vol Q n
          _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]
      · have hn : ¬ ∀ i, (ev i).ok Q.sites := fun h => hev (Fintype.mem_piFinset.2 fun i => mem_okEv (h i))
        have : ∀ ts, weight P g 0 Φ Q w w' [] ts ev = 0 := by
          intro ts; unfold weight; simp only; rw [if_neg fun h => hn h.1]
        simp [this]
    refine (ENNReal.tsum_le_tsum hle).trans ?_
    rw [tsum_eq_sum (s := Fintype.piFinset fun _ : Fin n => F) (fun ev h => if_neg h), Finset.sum_congr rfl fun ev h => if_pos h, Finset.sum_const,
      Fintype.card_piFinset, nsmul_eq_mul]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hy]; push_cast; ring
  calc kernel P g 0 Φ Q w w' [] ≤ ∑' n : ℕ, ENNReal.ofReal (y ^ n / n.factorial) := ENNReal.tsum_le_tsum term
    _ = ENNReal.ofReal (∑' n : ℕ, y ^ n / n.factorial) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (Real.summable_pow_div_factorial y)).symm
    _ = ENNReal.ofReal (Real.exp y) := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h1 : (F.card : ℝ) ≤ 528 * Q.sites.card := by exact_mod_cast card_okEv Q.sites
      have h2 : (Q.sites.card : ℝ) = Q.L1 * Q.L2 := by simp [Box.sites]
      calc y ≤ 2 * P.τ * (528 * Q.sites.card) * Q.len := by rw [hy]; gcongr
        _ = _ := by rw [h2, Box.vol]; ring

theorem lower_le {x y : ℝ} {Z : ℝ≥0∞} (h : lower x Z) (hZ : Z ≤ ENNReal.ofReal (Real.exp y)) : x ≤ y := by
  have hne : Z ≠ ⊤ := (hZ.trans_lt ENNReal.ofReal_lt_top).ne
  have h0 : Z ≠ 0 := by rintro rfl; exact lower_zero h
  unfold lower logZ at h
  rw [if_neg h0, if_neg hne] at h
  have h1 : x ≤ Real.log Z.toReal := by exact_mod_cast h
  refine h1.trans ?_
  rw [Real.log_le_iff_le_exp (ENNReal.toReal_pos h0 hne)]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hZ

theorem phiOn_zero (Q : Box) (e : Ext) (h : History) : PhiOn (fun _ _ => 0) Q e h = 0 := by
  cases e <;> simp [PhiOn, PhiOpen, PhiCond]
#print axioms kernel_le
end FH.DR
