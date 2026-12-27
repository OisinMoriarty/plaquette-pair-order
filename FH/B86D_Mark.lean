/-
FH.B86D_Mark. (H13), first part: the backward recursion of A.8 with ONE MARKED VERTEX at a prescribed time r. The density of
the mark is bounded uniformly in the decay rate q as soon as r is at distance at least one from the seam.
-/
import FH.PC_A9
open MeasureTheory FH.AR FH.PC.A8
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
noncomputable section
namespace FH.B86D
local notation "er" => ENNReal.ofReal
variable {S : Type} [Fintype S] [LinearOrder S] {Y : Sys S}

/-! ## peeling, for any integrand -/
theorem inner_gen (n : ℕ) (β : ℝ) {F : ℝ × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun s => ∫⁻ u in Sm n s β, F (s,u) := by
  have m : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.2 ∈ Sm n p.1 β} := by
    have : {p : ℝ × (Fin n → ℝ) | p.2 ∈ Sm n p.1 β} = (⋂ i, {p : ℝ × (Fin n → ℝ) | p.1 < p.2 i}) ∩ ((⋂ i, {p : ℝ × (Fin n → ℝ) | p.2 i < β}) ∩ ⋂ i, ⋂ j, {p : ℝ × (Fin n → ℝ) | i < j → p.2 i < p.2 j}) := by
      ext p; simp only [Sm, StrictMono, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, forall_and]; tauto
    rw [this]
    refine (MeasurableSet.iInter fun i => measurableSet_lt measurable_fst ((measurable_pi_apply i).comp measurable_snd)).inter
      ((MeasurableSet.iInter fun i => measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) measurable_const).inter
        (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_))
    by_cases h : i < j
    · simpa [h] using measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) ((measurable_pi_apply j).comp (measurable_snd (α := ℝ) (β := Fin n → ℝ)))
    · simp [h]
  have h := (hF.indicator m).lintegral_prod_right' (ν := (volume : Measure (Fin n → ℝ)))
  have e : (fun s => ∫⁻ u in Sm n s β, F (s,u)) = fun s => ∫⁻ u, ({p : ℝ × (Fin n → ℝ) | p.2 ∈ Sm n p.1 β}.indicator F) (s, u) := by
    funext s; rw [← lintegral_indicator (Sm_meas _ _ _)]; rfl
  rw [e]; exact h

theorem peel_gen (n : ℕ) (t β : ℝ) {F : ℝ × (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u in Sm (n+1) t β, F (u 0, Fin.tail u) = ∫⁻ s in Set.Ioo t β, ∫⁻ u in Sm n s β, F (s,u) := by
  have e := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have cs : ∀ p : ℝ × (Fin n → ℝ), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm p = Fin.cons p.1 p.2 := fun p => by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [← lintegral_indicator (Sm_meas _ _ _), ← e.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  have ht : Measurable fun u : Fin (n+1) → ℝ => (u 0, (Fin.tail u : Fin n → ℝ)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_lambda _ fun i => measurable_pi_apply i.succ)
  have mm : Measurable fun p : ℝ × (Fin n → ℝ) => (Sm (n+1) t β).indicator (fun u => F (u 0, Fin.tail u)) ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm p) :=
    ((hF.comp ht).indicator (Sm_meas _ _ _)).comp (MeasurableEquiv.measurable _)
  rw [Measure.volume_eq_prod, lintegral_prod _ mm.aemeasurable, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun s => ?_
  have mem : ∀ u : Fin n → ℝ, (Fin.cons s u : Fin (n+1) → ℝ) ∈ Sm (n+1) t β ↔ s ∈ Set.Ioo t β ∧ u ∈ Sm n s β := fun u => by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by simpa using h1 0, fun i => ⟨by simpa using h2 (Fin.succ_pos i), by simpa using (h1 i.succ).2⟩, fun i j hij => by simpa using h2 (Fin.succ_lt_succ_iff.2 hij)⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun i => ?_, ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · simpa using h1
        · simpa using ⟨h1.1.trans (h2 j).1, (h2 j).2⟩
      · intro i j; refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · intro h; exact absurd h (lt_irrefl _)
        · intro _; simpa using (h2 j).1
        · intro h; exact absurd h (Fin.not_lt_zero _)
        · intro h; simpa using h3 (Fin.succ_lt_succ_iff.1 h)
  by_cases hs : s ∈ Set.Ioo t β
  · rw [Set.indicator_of_mem hs, ← lintegral_indicator (Sm_meas _ _ _)]
    refine lintegral_congr fun u => ?_
    rw [cs]
    by_cases hu : u ∈ Sm n s β
    · rw [Set.indicator_of_mem ((mem u).2 ⟨hs, hu⟩), Set.indicator_of_mem hu]; rfl
    · rw [Set.indicator_of_notMem fun h => hu ((mem u).1 h).2, Set.indicator_of_notMem hu]
  · rw [Set.indicator_of_notMem hs]
    simp only [cs]
    have : ∀ u : Fin n → ℝ, (Sm (n+1) t β).indicator (fun u => F (u 0, Fin.tail u)) (Fin.cons s u) = 0 :=
      fun u => Set.indicator_of_notMem (fun h => hs ((mem u).1 h).1) _
    simp only [this, lintegral_zero]

/-! ## the marked weight -/
section mark
variable (q β : ℝ) (a mk : Y.V → ℝ≥0∞) (z : ℝ → Finset S) (I : Set ℝ)

open Classical in
/-- weight after time t, with one marked vertex at a time in I, counted with mk -/
def MW : (n : ℕ) → (Fin n → Y.V) → ℝ → (S → Option Y.Λ) → (Fin n → ℝ) → ℝ≥0∞
  | 0, _, _, _, _ => 0
  | n+1, v, t, η, u => er (Real.exp (-(q * Nf η * (u 0 - t)))) * ((if PC.A8.Adm (z (u 0)) (v 0) η then a (v 0) else 0) *
      (I.indicator 1 (u 0) * mk (v 0) * Wr q β a z n (Fin.tail v) (u 0) (upd (v 0) η) (Fin.tail u) +
        MW n (Fin.tail v) (u 0) (upd (v 0) η) (Fin.tail u)))

theorem MW_eq : ∀ (n : ℕ) (v : Fin n → Y.V) (t : ℝ) (η : S → Option Y.Λ) (u : Fin n → ℝ),
    MW q β a mk z I n v t η u = (∑ k, I.indicator 1 (u k) * mk (v k)) * Wr q β a z n v t η u
  | 0, v, t, η, u => by simp [MW]
  | n+1, v, t, η, u => by
    rw [MW, MW_eq n, Fin.sum_univ_succ]
    show _ = _ * (er _ * (_ * _))
    simp only [Fin.tail]
    ring

variable {q β a mk z I}
theorem MW_meas (hz : ∀ x, MeasurableSet {s | x ∈ z s}) (hI : MeasurableSet I) (n : ℕ) (v : Fin n → Y.V) (η : S → Option Y.Λ) :
    Measurable fun p : ℝ × (Fin n → ℝ) => MW q β a mk z I n v p.1 η p.2 := by
  simp only [MW_eq]
  refine Measurable.mul (Finset.measurable_sum _ fun k _ => Measurable.mul_const ?_ _) (Wr_meas hz n v η)
  exact (measurable_one.indicator hI).comp ((measurable_pi_apply k).comp measurable_snd)

open Classical in
theorem peel_mark (hz : ∀ x, MeasurableSet {s | x ∈ z s}) (hI : MeasurableSet I) (n : ℕ) (v : Fin (n+1) → Y.V) (η : S → Option Y.Λ) (t : ℝ) :
    ∫⁻ u in Sm (n+1) t β, MW q β a mk z I (n+1) v t η u = ∫⁻ s in Set.Ioo t β, er (Real.exp (-(q * Nf η * (s - t)))) *
      ((if PC.A8.Adm (z s) (v 0) η then a (v 0) else 0) * (I.indicator 1 s * mk (v 0) * (∫⁻ u in Sm n s β, Wr q β a z n (Fin.tail v) s (upd (v 0) η) u) +
        ∫⁻ u in Sm n s β, MW q β a mk z I n (Fin.tail v) s (upd (v 0) η) u)) := by
  have m1 : Measurable fun s : ℝ => er (Real.exp (-(q * Nf η * (s - t)))) := by fun_prop
  have m2 : Measurable fun s : ℝ => if PC.A8.Adm (z s) (v 0) η then a (v 0) else 0 := Measurable.ite (adm_meas hz (v 0) η) measurable_const measurable_const
  have m3 : Measurable fun s : ℝ => I.indicator (1 : ℝ → ℝ≥0∞) s * mk (v 0) := (measurable_one.indicator hI).mul_const _
  have w1 := Wr_meas (q := q) (β := β) (a := a) hz n (Fin.tail v) (upd (v 0) η)
  have w2 := MW_meas (q := q) (β := β) (a := a) (mk := mk) hz hI n (Fin.tail v) (upd (v 0) η)
  have := peel_gen n t β (F := fun p => er (Real.exp (-(q * Nf η * (p.1 - t)))) * ((if PC.A8.Adm (z p.1) (v 0) η then a (v 0) else 0) *
      (I.indicator 1 p.1 * mk (v 0) * Wr q β a z n (Fin.tail v) p.1 (upd (v 0) η) p.2 + MW q β a mk z I n (Fin.tail v) p.1 (upd (v 0) η) p.2)))
    ((m1.comp measurable_fst).mul ((m2.comp measurable_fst).mul (((m3.comp measurable_fst).mul w1).add w2)))
  refine this.trans (lintegral_congr fun s => ?_)
  have k1 : Measurable fun u : Fin n → ℝ => Wr q β a z n (Fin.tail v) s (upd (v 0) η) u := w1.comp (measurable_const.prodMk measurable_id)
  have k2 : Measurable fun u : Fin n → ℝ => MW q β a mk z I n (Fin.tail v) s (upd (v 0) η) u := w2.comp (measurable_const.prodMk measurable_id)
  dsimp only
  rw [lintegral_const_mul _ (((k1.const_mul _).add k2).const_mul _), lintegral_const_mul _ ((k1.const_mul _).add k2), lintegral_add_right _ k2,
    lintegral_const_mul _ k1]
end mark


/-! ## the bound of the density of the mark -/
/-- bound of the density at r, seen from time t with n failed sites; C = c·max |z| -/
def dens (q C r : ℝ) (n t : ℝ) : ℝ := C * (3 - 2 * Real.exp (-(q/2 * (r - t)))) + q * n * Real.exp (-(q/2 * (r - t)))

theorem e_cont {τ : ℝ} {M : ℕ} (Z : Finset (S × Fin M)) (c β : ℝ) : Continuous (Et c β (zs τ Z)) := by
  have ge : ∀ s, ∫ r in s..β, ((zs τ Z r).card : ℝ) = (∫ r in (0:ℝ)..β, ((zs τ Z r).card : ℝ)) - ∫ r in (0:ℝ)..s, ((zs τ Z r).card : ℝ) := fun s => by
    rw [eq_sub_iff_add_eq, add_comm]; exact intervalIntegral.integral_add_adjacent_intervals (card_ii τ Z _ _) (card_ii τ Z _ _)
  have cG : Continuous fun s => ∫ r in (0:ℝ)..s, ((zs τ Z r).card : ℝ) := intervalIntegral.continuous_primitive (card_ii τ Z) 0
  have eE : Et c β (zs τ Z) = fun s => Real.exp (c * ((∫ r in (0:ℝ)..β, ((zs τ Z r).card : ℝ)) - ∫ r in (0:ℝ)..s, ((zs τ Z r).card : ℝ))) := by funext s; unfold Et; rw [ge]
  rw [eE]; fun_prop

theorem e_deriv {τ : ℝ} (hτ : 0 < τ) {M : ℕ} (Z : Finset (S × Fin M)) (c β s : ℝ) :
    HasDerivWithinAt (Et c β (zs τ Z)) (Et c β (zs τ Z) s * (c * -((zs τ Z s).card : ℝ))) (Set.Ioi s) s := by
  have ge : ∀ s, ∫ r in s..β, ((zs τ Z r).card : ℝ) = (∫ r in (0:ℝ)..β, ((zs τ Z r).card : ℝ)) - ∫ r in (0:ℝ)..s, ((zs τ Z r).card : ℝ) := fun s => by
    rw [eq_sub_iff_add_eq, add_comm]; exact intervalIntegral.integral_add_adjacent_intervals (card_ii τ Z _ _) (card_ii τ Z _ _)
  have eE : Et c β (zs τ Z) = fun s => Real.exp (c * ((∫ r in (0:ℝ)..β, ((zs τ Z r).card : ℝ)) - ∫ r in (0:ℝ)..s, ((zs τ Z r).card : ℝ))) := by funext s; unfold Et; rw [ge]
  have lc : ∀ᶠ r in nhdsWithin s (Set.Ioi s), zs τ Z r = zs τ Z s := by
    have a1 : (⌊s / τ⌋ : ℝ) ≤ s / τ := Int.floor_le _
    have a2 := Int.lt_floor_add_one (s / τ)
    have : ∀ᶠ r in nhds s, r / τ < (⌊s / τ⌋ + 1 : ℝ) := (continuous_id.div_const τ).continuousAt.eventually_lt continuousAt_const a2
    filter_upwards [this.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hr'
    have e : ⌊r / τ⌋ = ⌊s / τ⌋ := Int.floor_eq_iff.2 ⟨a1.trans (div_le_div_of_nonneg_right (le_of_lt hr') hτ.le), hr⟩
    unfold zs; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, slab_fl hτ, e]
  have ca : ContinuousWithinAt (fun r => ((zs τ Z r).card : ℝ)) (Set.Ioi s) s := by
    refine (continuousWithinAt_const (b := ((zs τ Z s).card : ℝ))).congr_of_eventuallyEq ?_ rfl
    filter_upwards [lc] with r hr; rw [hr]
  have dG : HasDerivWithinAt (fun s => ∫ r in (0:ℝ)..s, ((zs τ Z r).card : ℝ)) ((zs τ Z s).card : ℝ) (Set.Ioi s) s := by
    refine (intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Ici s) (t := Set.Ioi s) (card_ii τ Z _ _) ?_ ca).mono Set.Ioi_subset_Ici_self
    exact ⟨Set.univ, Filter.univ_mem, by rw [Measure.restrict_univ]; exact (sm_card τ Z)⟩
  rw [eE]; exact ((dG.const_sub _).const_mul c).exp

/-- the supersolution inequality at one mark time r -/
theorem dens_step {τ : ℝ} (hτ : 0 < τ) {M : ℕ} (Z : Finset (S × Fin M)) {β c q C : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q)
    (hC : ∀ s, c * (zs τ Z s).card ≤ C) (n : ℕ) {t r : ℝ} (htr : t ≤ r) :
    er (Real.exp (-(q * n * (r - t)))) * (er (q/4 * n + c * (zs τ Z r).card) * er (Et c β (zs τ Z) r)) +
      ∫⁻ s in Set.Ioo t r, er (Real.exp (-(q * n * (s - t)))) * (er (q/4 * n + c * (zs τ Z s).card) * er (Et c β (zs τ Z) s * dens q C r (n+1) s)) ≤
      er (Et c β (zs τ Z) t * dens q C r n t) := by
  set E := Et c β (zs τ Z) with hE
  have E0 : ∀ s, 0 ≤ E s := fun s => (Real.exp_pos _).le
  have C0 : 0 ≤ C := le_trans (by positivity) (hC 0)
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  set ez : ℝ → ℝ := fun s => Real.exp (-(q/2 * (r - s))) with hez
  set zc : ℝ → ℝ := fun s => ((zs τ Z s).card : ℝ) with hzc
  have z0 : ∀ s, 0 ≤ zc s := fun s => Nat.cast_nonneg _
  have dn : ∀ m s, dens q C r m s = C * (3 - 2 * ez s) + q * m * ez s := fun m s => rfl
  set f : ℝ → ℝ := fun s => -(Real.exp (-(q * n * (s - t))) * (E s * dens q C r n s)) with hf
  set W' : ℝ → ℝ := fun s => (q * n - 2 * C) * (q/2 * ez s) with hW'
  set f' : ℝ → ℝ := fun s => Real.exp (-(q * n * (s - t))) * E s * ((q * n + c * zc s) * dens q C r n s - W' s) with hf'
  have cE : Continuous E := e_cont Z c β
  have cz : Continuous ez := by rw [hez]; fun_prop
  have cd : ∀ m, Continuous (dens q C r m) := fun m => by unfold dens; fun_prop
  have cf : Continuous f := by have := cd n; rw [hf]; fun_prop
  have dz : ∀ s, HasDerivAt ez (q/2 * ez s) s := fun s => by
    have := ((((hasDerivAt_id s).const_sub r).const_mul (q/2)).neg).exp
    refine this.congr_deriv ?_
    simp only [hez, id, Pi.neg_apply]; ring
  have hd : ∀ s ∈ Set.Ioo (min t r) (max t r), HasDerivWithinAt f (f' s) (Set.Ioi s) s := fun s _ => by
    have d1 := e_deriv hτ Z c β s
    have d2 : HasDerivAt (dens q C r n) (W' s) s := by
      have := ((((dz s).const_mul 2).const_sub 3).const_mul C).add ((dz s).const_mul (q*n))
      refine this.congr_deriv ?_
      simp only [hW']; ring
    have dP : HasDerivAt (fun s => Real.exp (-(q * n * (s - t)))) (Real.exp (-(q * n * (s - t))) * -(q * n * 1)) s := ((((hasDerivAt_id s).sub_const t).const_mul (q*n)).neg).exp
    refine ((dP.hasDerivWithinAt.mul (d1.mul d2.hasDerivWithinAt)).neg).congr_deriv ?_
    simp only [hf', hzc, hE, Pi.mul_apply]; ring
  have zi : IntervalIntegrable zc volume t r := card_ii τ Z _ _
  have ii : IntervalIntegrable f' volume t r := by
    have : f' = fun s => Real.exp (-(q * n * (s - t))) * E s * (q * n * dens q C r n s - W' s) + (Real.exp (-(q * n * (s - t))) * E s * c * dens q C r n s) * zc s := by
      funext s; simp only [hf']; ring
    rw [this]
    have cW : Continuous W' := by rw [hW']; fun_prop
    have := cd n
    exact (Continuous.intervalIntegrable (by fun_prop) _ _).add (zi.continuousOn_mul (by fun_prop))
  have key := intervalIntegral.integral_eq_sub_of_hasDeriv_right cf.continuousOn hd ii
  have e1 : ∀ s, s ≤ r → 0 < ez s ∧ ez s ≤ 1 := fun s hs => ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by have : 0 ≤ q/2*(r-s) := mul_nonneg (by linarith) (by linarith); linarith)⟩
  have d0 : ∀ m, 0 ≤ m → ∀ s, s ≤ r → 0 ≤ dens q C r m s := fun m hm s hs => by
    rw [dn]; obtain ⟨h1,h2⟩ := e1 s hs
    have : 0 ≤ C * (3 - 2 * ez s) := mul_nonneg C0 (by linarith)
    positivity
  have cmp : ∀ s, s ≤ r → (q/4 * n + c * zc s) * dens q C r (n+1) s ≤ (q * n + c * zc s) * dens q C r n s - W' s := fun s hs => by
    obtain ⟨h1,h2⟩ := e1 s hs
    have a1 : 0 ≤ q * n * (C * (3 - 2 * ez s)) := mul_nonneg (by positivity) (mul_nonneg C0 (by linarith))
    have a2 : 0 ≤ q * ez s * (C - c * zc s) := mul_nonneg (by positivity) (by have := hC s; simp only [hzc]; linarith)
    have a3 : 0 ≤ q^2 * ez s * (n * ((n:ℝ) - 1)) := by
      refine mul_nonneg (by positivity) ?_
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1:ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    rw [dn, dn]; simp only [hW']
    nlinarith
  have fn : ∀ s ∈ Set.Ioo t r, 0 ≤ f' s := fun s hs => by
    refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (E0 s)) (le_trans ?_ (cmp s hs.2.le))
    exact mul_nonneg (by have := z0 s; positivity) (d0 _ (by positivity) s hs.2.le)
  have b1 : ∫⁻ s in Set.Ioo t r, er (Real.exp (-(q * n * (s - t)))) * (er (q/4 * n + c * (zs τ Z s).card) * er (E s * dens q C r (n+1) s)) ≤ ∫⁻ s in Set.Ioo t r, er (f' s) := by
    refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left (cmp s hs.2.le) (mul_nonneg (Real.exp_pos (-(q * n * (s - t)))).le (E0 s))
    simp only [hf']
    refine le_trans (le_of_eq ?_) this
    simp only [hzc]; ring
  refine (add_le_add le_rfl b1).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ofReal_integral_eq_lintegral_ofReal (f := f') (((intervalIntegrable_iff_integrableOn_Ioc_of_le htr).1 ii).mono_set Set.Ioo_subset_Ioc_self)
      ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fn)),
    ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (E0 r))) (setIntegral_nonneg measurableSet_Ioo fn)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le htr, key]
  have er1 : ez r = 1 := by simp [hez]
  have dr : dens q C r n r = C + q * n := by rw [dn, er1]; ring
  have : q/4 * n + c * (zs τ Z r).card ≤ C + q * n := by have := hC r; have : 0 ≤ q * n := by positivity
                                                         linarith
  have := mul_le_mul_of_nonneg_left this (mul_nonneg (Real.exp_pos (-(q * n * (r - t)))).le (E0 r))
  simp only [hf, dr, sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul]
  linarith

#print axioms peel_mark
#print axioms dens_step
end FH.B86D
