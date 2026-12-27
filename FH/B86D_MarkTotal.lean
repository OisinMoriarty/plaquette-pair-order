/-
FH.B86D_MarkTotal. (H13), second part: the total weight of all histories with footprint Z and one marked vertex at a time in I.
-/
import FH.B86D_Mark
open MeasureTheory FH.AR FH.PC.A8
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
noncomputable section
namespace FH.B86D
local notation "er" => ENNReal.ofReal
variable {S : Type} [Fintype S] [LinearOrder S] {Y : Sys S}

theorem tri {t β : ℝ} {I : Set ℝ} (hI : MeasurableSet I) {H : ℝ → ℝ → ℝ≥0∞} (hH : Measurable (Function.uncurry H)) :
    ∫⁻ s in Set.Ioo t β, ∫⁻ r in Set.Ioo s β ∩ I, H s r = ∫⁻ r in Set.Ioo t β ∩ I, ∫⁻ s in Set.Ioo t r, H s r := by
  set A : Set (ℝ × ℝ) := {p | t < p.1 ∧ p.1 < p.2 ∧ p.2 < β ∧ p.2 ∈ I} with hA
  have mA : MeasurableSet A := (measurableSet_lt measurable_const measurable_fst).inter ((measurableSet_lt measurable_fst measurable_snd).inter
    ((measurableSet_lt measurable_snd measurable_const).inter (measurable_snd hI)))
  have l : ∫⁻ s in Set.Ioo t β, ∫⁻ r in Set.Ioo s β ∩ I, H s r = ∫⁻ s, ∫⁻ r, A.indicator (Function.uncurry H) (s,r) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Set.Ioo t β
    · rw [Set.indicator_of_mem hs, ← lintegral_indicator (measurableSet_Ioo.inter hI)]
      refine lintegral_congr fun r => ?_
      by_cases h : r ∈ Set.Ioo s β ∩ I
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (s,r) ∈ A from ⟨hs.1,h.1.1,h.1.2,h.2⟩)]; rfl
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun k : (s,r) ∈ A => h ⟨⟨k.2.1,k.2.2.1⟩,k.2.2.2⟩]
    · rw [Set.indicator_of_notMem hs]
      have : ∀ r, A.indicator (Function.uncurry H) (s,r) = 0 := fun r => Set.indicator_of_notMem (fun k => hs ⟨k.1,k.2.1.trans k.2.2.1⟩) _
      simp [this]
  have m : ∫⁻ r in Set.Ioo t β ∩ I, ∫⁻ s in Set.Ioo t r, H s r = ∫⁻ r, ∫⁻ s, A.indicator (Function.uncurry H) (s,r) := by
    rw [← lintegral_indicator (measurableSet_Ioo.inter hI)]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ Set.Ioo t β ∩ I
    · rw [Set.indicator_of_mem hr, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun s => ?_
      by_cases h : s ∈ Set.Ioo t r
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (s,r) ∈ A from ⟨h.1,h.2,hr.1.2,hr.2⟩)]; rfl
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun k : (s,r) ∈ A => h ⟨k.1,k.2.1⟩]
    · rw [Set.indicator_of_notMem hr]
      have : ∀ s, A.indicator (Function.uncurry H) (s,r) = 0 := fun s => Set.indicator_of_notMem (fun k => hr ⟨⟨k.1.trans k.2.1,k.2.2.1⟩,k.2.2.2⟩) _
      simp [this]
  rw [l, m]
  exact lintegral_lintegral_swap (hH.indicator mA).aemeasurable

theorem nf_upd (v : Y.V) (η : S → Option Y.Λ) : Nf (upd v η) ≤ Nf η + (Y.X v.1).card := by
  classical
  unfold Nf
  refine (Finset.card_le_card (t := (Finset.univ.filter fun x => η x ≠ none) ∪ Y.X v.1) fun x hx => ?_).trans (Finset.card_union_le _ _)
  have h := (Finset.mem_filter.1 hx).2
  by_cases k : x ∈ Y.X v.1
  · exact Finset.mem_union_right _ k
  · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    unfold upd at h; rwa [if_neg k] at h

open Classical in
/-- **all histories after time t with one marked vertex in I** -/
theorem mark_total {τ : ℝ} (hτ : 0 < τ) {M : ℕ} (Z : Finset (S × Fin M)) {β c q C : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q)
    (hC : ∀ s, c * (zs τ Z s).card ≤ C) {I : Set ℝ} (hI : MeasurableSet I) (a mk : Y.V → ℝ≥0∞) (w : Y.V → ℕ)
    (mw : ∀ v, mk v ≤ w v) (hw : ∀ v, 1 + (Y.X v.1).card ≤ w v)
    (R : ∀ (T : Finset S) (η : S → Option Y.Λ), ∑' v, (if PC.A8.Adm T v η then a v * w v else 0) ≤ er (q/4 * Nf η + c * T.card)) :
    ∀ (N : ℕ) (t : ℝ), 0 ≤ t → t ≤ β → ∀ η : S → Option Y.Λ,
      ∑ n ∈ Finset.range N, ∑' v : Fin n → Y.V, ∫⁻ u in Sm n t β, MW q β a mk (zs τ Z) I n v t η u ≤
        ∫⁻ r in Set.Ioo t β ∩ I, er (Et c β (zs τ Z) t * dens q C r (Nf η) t) := by
  have hz := zs_meas τ Z
  have cE := e_cont (τ := τ) Z c β
  have w1 : ∀ v, 1 ≤ w v := fun v => (Nat.le_add_right 1 _).trans (hw v)
  have R1 : ∀ (T : Finset S) (η : S → Option Y.Λ), ∑' v, (if PC.A8.Adm T v η then a v else 0) ≤ er (q * Nf η + c * T.card) := fun T η => by
    refine (ENNReal.tsum_le_tsum fun v => ?_).trans ((R T η).trans (ENNReal.ofReal_le_ofReal ?_))
    · split_ifs
      · exact le_mul_of_one_le_right (zero_le _) (by exact_mod_cast w1 v)
      · exact le_rfl
    · have : 0 ≤ q * Nf η := by positivity
      linarith
  intro N; induction N with
  | zero => intro t _ _ η; simp
  | succ N ih =>
    intro t h0 h1 η
    set E := Et c β (zs τ Z) with hE
    have E0 : ∀ s, 0 ≤ E s := fun s => (Real.exp_pos _).le
    set n := Nf η with hn
    rw [Finset.sum_range_succ']
    have t0 : ∑' v : Fin 0 → Y.V, ∫⁻ u in Sm 0 t β, MW q β a mk (zs τ Z) I 0 v t η u = 0 := by simp [MW]
    rw [t0, add_zero]
    let A : ℝ → Y.V → ℝ≥0∞ := fun s v => if PC.A8.Adm (zs τ Z s) v η then a v else 0
    let e : ℝ → ℝ≥0∞ := fun s => er (Real.exp (-(q * n * (s - t))))
    let T1 : ℝ → Y.V → ∀ m : ℕ, ℝ≥0∞ := fun s v₀ m => ∑' v : Fin m → Y.V, ∫⁻ u in Sm m s β, Wr q β a (zs τ Z) m v s (upd v₀ η) u
    let T2 : ℝ → Y.V → ∀ m : ℕ, ℝ≥0∞ := fun s v₀ m => ∑' v : Fin m → Y.V, ∫⁻ u in Sm m s β, MW q β a mk (zs τ Z) I m v s (upd v₀ η) u
    have me : Measurable e := by fun_prop
    have mA : ∀ v, Measurable fun s => A s v := fun v => Measurable.ite (adm_meas hz v η) measurable_const measurable_const
    have mi : ∀ v, Measurable fun s : ℝ => I.indicator (1 : ℝ → ℝ≥0∞) s * mk v := fun v => (measurable_one.indicator hI).mul_const _
    have k1 : ∀ v₀ m (v : Fin m → Y.V), Measurable fun s => ∫⁻ u in Sm m s β, Wr q β a (zs τ Z) m v s (upd v₀ η) u := fun v₀ m v => inner_gen m β (Wr_meas hz m v (upd v₀ η))
    have k2 : ∀ v₀ m (v : Fin m → Y.V), Measurable fun s => ∫⁻ u in Sm m s β, MW q β a mk (zs τ Z) I m v s (upd v₀ η) u := fun v₀ m v => inner_gen m β (MW_meas hz hI m v (upd v₀ η))
    have t1 : ∀ m, ∑' v : Fin (m+1) → Y.V, ∫⁻ u in Sm (m+1) t β, MW q β a mk (zs τ Z) I (m+1) v t η u =
        ∫⁻ s in Set.Ioo t β, e s * ∑' v₀ : Y.V, A s v₀ * (I.indicator 1 s * mk v₀ * T1 s v₀ m + T2 s v₀ m) := fun m => by
      rw [← (Fin.consEquiv fun _ : Fin (m+1) => Y.V).tsum_eq, ENNReal.tsum_prod']
      have e1 : ∀ (v₀ : Y.V) (v : Fin m → Y.V), ∫⁻ u in Sm (m+1) t β, MW q β a mk (zs τ Z) I (m+1) ((Fin.consEquiv fun _ : Fin (m+1) => Y.V) (v₀, v)) t η u =
          ∫⁻ s in Set.Ioo t β, e s * (A s v₀ * (I.indicator 1 s * mk v₀ * (∫⁻ u in Sm m s β, Wr q β a (zs τ Z) m v s (upd v₀ η) u) + ∫⁻ u in Sm m s β, MW q β a mk (zs τ Z) I m v s (upd v₀ η) u)) :=
        fun v₀ v => peel_mark hz hI m _ η t
      simp only [e1]
      have m3 : ∀ (v₀ : Y.V) (v : Fin m → Y.V), Measurable fun s : ℝ => e s * (A s v₀ * (I.indicator 1 s * mk v₀ * (∫⁻ u in Sm m s β, Wr q β a (zs τ Z) m v s (upd v₀ η) u) + ∫⁻ u in Sm m s β, MW q β a mk (zs τ Z) I m v s (upd v₀ η) u)) :=
        fun v₀ v => me.mul ((mA v₀).mul (((mi v₀).mul (k1 v₀ m v)).add (k2 v₀ m v)))
      have r1 : ∀ s, e s * ∑' v₀ : Y.V, A s v₀ * (I.indicator 1 s * mk v₀ * T1 s v₀ m + T2 s v₀ m) =
          ∑' v₀ : Y.V, ∑' v : Fin m → Y.V, e s * (A s v₀ * (I.indicator 1 s * mk v₀ * (∫⁻ u in Sm m s β, Wr q β a (zs τ Z) m v s (upd v₀ η) u) + ∫⁻ u in Sm m s β, MW q β a mk (zs τ Z) I m v s (upd v₀ η) u)) := fun s => by
        simp only [T1, T2]
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun v₀ => ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      simp only [r1]
      rw [lintegral_tsum fun v₀ => (Measurable.ennreal_tsum fun v => m3 v₀ v).aemeasurable]
      exact tsum_congr fun v₀ => (lintegral_tsum fun v => (m3 v₀ v).aemeasurable).symm
    simp only [t1]
    let X : ℝ → ℝ≥0∞ := fun s => er (q/4 * n + c * (zs τ Z s).card)
    have mX : Measurable X := by
      have : Measurable fun s => ((zs τ Z s).card : ℝ) := by
        have : (fun s => ((zs τ Z s).card : ℝ)) = fun s => ∑ x, {s | x ∈ zs τ Z s}.indicator (fun _ => (1:ℝ)) s := by
          funext s; rw [Finset.card_eq_sum_ones, Nat.cast_sum]; simp [Set.indicator_apply]
        rw [this]; exact Finset.measurable_sum _ fun x _ => measurable_const.indicator (hz x)
      exact ((this.const_mul c).const_add _).ennreal_ofReal
    have md : ∀ m : ℝ, Measurable (Function.uncurry fun s r : ℝ => er (E s * dens q C r m s)) := fun m => by
      have : Continuous fun p : ℝ × ℝ => E p.1 * dens q C p.2 m p.1 := by unfold dens; fun_prop
      exact this.measurable.ennreal_ofReal
    have mdr : ∀ (m s : ℝ), Measurable fun r : ℝ => er (E s * dens q C r m s) := fun m s => by
      have : Continuous fun r : ℝ => E s * dens q C r m s := by unfold dens; fun_prop
      exact this.measurable.ennreal_ofReal
    -- one time s of the first vertex
    have one : ∀ s ∈ Set.Ioo t β, ∑ m ∈ Finset.range N, e s * ∑' v₀ : Y.V, A s v₀ * (I.indicator 1 s * mk v₀ * T1 s v₀ m + T2 s v₀ m) ≤
        I.indicator (fun s => e s * (X s * er (E s))) s + ∫⁻ r in Set.Ioo s β ∩ I, e s * (X s * er (E s * dens q C r (n+1) s)) := fun s hs => by
      have s0 : 0 ≤ s := h0.trans hs.1.le
      rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      have b : ∀ v₀, ∑ m ∈ Finset.range N, A s v₀ * (I.indicator 1 s * mk v₀ * T1 s v₀ m + T2 s v₀ m) ≤
          (if PC.A8.Adm (zs τ Z s) v₀ η then a v₀ * w v₀ else 0) * (I.indicator 1 s * er (E s) + ∫⁻ r in Set.Ioo s β ∩ I, er (E s * dens q C r (n+1) s)) := fun v₀ => by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        have c1 : ∑ m ∈ Finset.range N, T1 s v₀ m ≤ er (E s) :=
          total_le hz hq hc R1 (fun p hp t h0 h1 => ftc_zs hτ Z hc p hp t h0 h1) N s s0 hs.2.le _
        have c2 : ∑ m ∈ Finset.range N, T2 s v₀ m ≤ w v₀ * ∫⁻ r in Set.Ioo s β ∩ I, er (E s * dens q C r (n+1) s) := by
          refine (ih s s0 hs.2.le _).trans ?_
          rw [← lintegral_const_mul _ (mdr _ s)]
          refine setLIntegral_mono' (measurableSet_Ioo.inter hI) fun r hr => ?_
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have g1 : (Nf (upd v₀ η) : ℝ) ≤ n + (Y.X v₀.1).card := by exact_mod_cast nf_upd v₀ η
          have g2 : (1:ℝ) + (Y.X v₀.1).card ≤ w v₀ := by exact_mod_cast hw v₀
          have C0 : 0 ≤ C := le_trans (by positivity) (hC 0)
          have e2 : Real.exp (-(q/2 * (r - s))) ≤ 1 := Real.exp_le_one_iff.2 (by have : 0 ≤ q/2*(r-s) := mul_nonneg (by linarith) (by linarith [hr.1.1]); linarith)
          have e3 := Real.exp_pos (-(q/2 * (r - s)))
          have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
          have x0 : (0:ℝ) ≤ (Y.X v₀.1).card := Nat.cast_nonneg _
          unfold dens
          set y := Real.exp (-(q/2 * (r - s)))
          have d1 : 0 ≤ C * (3 - 2*y) := mul_nonneg C0 (by linarith)
          have d2 : (Nf (upd v₀ η) : ℝ) ≤ w v₀ * (n+1) := by nlinarith
          have d3 : q * Nf (upd v₀ η) * y ≤ q * (w v₀ * (n+1)) * y := by gcongr
          have d4 : C * (3 - 2*y) ≤ w v₀ * (C * (3 - 2*y)) := le_mul_of_one_le_left d1 (by linarith)
          calc E s * (C * (3 - 2*y) + q * Nf (upd v₀ η) * y) ≤ E s * (w v₀ * (C * (3 - 2*y)) + q * (w v₀ * (n+1)) * y) := mul_le_mul_of_nonneg_left (by linarith) (E0 s)
            _ = _ := by ring
        have c3 : I.indicator 1 s * mk v₀ * ∑ m ∈ Finset.range N, T1 s v₀ m + ∑ m ∈ Finset.range N, T2 s v₀ m ≤
            w v₀ * (I.indicator 1 s * er (E s) + ∫⁻ r in Set.Ioo s β ∩ I, er (E s * dens q C r (n+1) s)) := by
          rw [mul_add]
          refine add_le_add ?_ c2
          calc _ ≤ I.indicator 1 s * (w v₀ : ℝ≥0∞) * er (E s) := mul_le_mul' (mul_le_mul_left' (mw v₀) _) c1
            _ = _ := by ring
        by_cases k : PC.A8.Adm (zs τ Z s) v₀ η
        · rw [if_pos k, mul_assoc (a v₀)]; simp only [A, if_pos k]; exact mul_le_mul_left' c3 _
        · simp only [A, if_neg k, zero_mul]; exact le_rfl
      refine (mul_le_mul_left' (ENNReal.tsum_le_tsum b) _).trans ?_
      rw [ENNReal.tsum_mul_right]
      refine (mul_le_mul_left' (mul_le_mul_right' (R _ _) _) _).trans (le_of_eq ?_)
      change e s * (X s * _) = _
      rw [lintegral_const_mul _ ((mdr _ s).const_mul _), lintegral_const_mul _ (mdr _ s), mul_add, mul_add]
      congr 1
      by_cases k : s ∈ I
      · rw [Set.indicator_of_mem k, Set.indicator_of_mem k]; simp
      · rw [Set.indicator_of_notMem k, Set.indicator_of_notMem k]; simp
    have mt : ∀ m, Measurable fun s => e s * ∑' v₀ : Y.V, A s v₀ * (I.indicator 1 s * mk v₀ * T1 s v₀ m + T2 s v₀ m) := fun m =>
      me.mul (Measurable.ennreal_tsum fun v₀ => (mA v₀).mul (((mi v₀).mul (Measurable.ennreal_tsum fun v => k1 v₀ m v)).add (Measurable.ennreal_tsum fun v => k2 v₀ m v)))
    rw [← lintegral_finset_sum _ fun m _ => mt m]
    refine (setLIntegral_mono' measurableSet_Ioo one).trans ?_
    have mf : Measurable fun s => e s * (X s * er (E s)) := me.mul (mX.mul cE.measurable.ennreal_ofReal)
    have mH : Measurable (Function.uncurry fun s r : ℝ => e s * (X s * er (E s * dens q C r (n+1) s))) :=
      (me.comp measurable_fst).mul ((mX.comp measurable_fst).mul (md (n+1)))
    rw [lintegral_add_left (mf.indicator hI), setLIntegral_indicator hI, tri hI mH, Set.inter_comm I,
      ← lintegral_add_left mf]
    refine setLIntegral_mono' (measurableSet_Ioo.inter hI) fun r hr => ?_
    exact dens_step hτ Z hc hq hC n hr.1.1.le

#print axioms mark_total
end FH.B86D
