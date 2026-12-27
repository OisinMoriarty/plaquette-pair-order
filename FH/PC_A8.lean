/-
FH.PC_A8: **Lemma A.8, (A22)**: the statement `FH.AR.A_8` (any finite set of sites, any system of letters with the bounds `LetterBd` of A.5). The slabs are not separated here: the total weight after time `t` is bounded by a backward recursion over the first vertex, so the state is summed freely only at time 0. No axioms, no `sorry`.
-/
import FH.PC_A10
import FH.AR_Mass
open MeasureTheory FH.AR
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.PC.A8
local notation "er" => ENNReal.ofReal
variable {S : Type} [Fintype S] [LinearOrder S] {Y : Sys S}
/-- number of failed sites -/
def Nf (η : S → Option Y.Λ) : ℕ := (Finset.univ.filter fun x => η x ≠ none).card
def upd (v : Y.V) (η : S → Option Y.Λ) : S → Option Y.Λ := fun x => if x ∈ Y.X v.1 then mask (v.2.2 x) else η x
lemma stk_tail {n : ℕ} (v : Fin (n+1) → Y.V) (η : S → Option Y.Λ) : ∀ k, stk v η (k+1) = stk (Fin.tail v) (upd (v 0) η) k
  | 0 => by funext x; show (if h : 0 < n+1 then _ else _) = _; rw [dif_pos (Nat.succ_pos n)]; rfl
  | k+1 => by
    have ih := stk_tail v η k
    funext x
    show (if h : k+1 < n+1 then (if x ∈ Y.X (v ⟨k+1, h⟩).1 then mask ((v ⟨k+1, h⟩).2.2 x) else stk v η (k+1) x) else stk v η (k+1) x) = (if h : k < n then (if x ∈ Y.X (Fin.tail v ⟨k, h⟩).1 then mask ((Fin.tail v ⟨k, h⟩).2.2 x) else stk (Fin.tail v) (upd (v 0) η) k x) else stk (Fin.tail v) (upd (v 0) η) k x)
    rw [ih]
    by_cases h : k < n
    · rw [dif_pos h, dif_pos (Nat.succ_lt_succ h)]; rfl
    · rw [dif_neg h, dif_neg fun c => h (Nat.lt_of_succ_lt_succ c)]
/-- a vertex is possible in the state `η` inside `T` -/
def Adm (T : Finset S) (v : Y.V) (η : S → Option Y.Λ) : Prop := (∀ x ∈ Y.X v.1, x ∈ T ∧ η x = mask (v.2.1 x)) ∧ ∀ x, x ∉ Y.X v.1 → v.2.1 x = Y.e ∧ v.2.2 x = Y.e
/-- ordered times between `t` and `β` -/
def Sm (n : ℕ) (t β : ℝ) : Set (Fin n → ℝ) := {u | (∀ i, t < u i ∧ u i < β) ∧ StrictMono u}
lemma Sm_meas (n : ℕ) (t β : ℝ) : MeasurableSet (Sm n t β) := by
  have : Sm n t β = (⋂ i, {u : Fin n → ℝ | t < u i ∧ u i < β}) ∩ ⋂ i, ⋂ j, {u : Fin n → ℝ | i < j → u i < u j} := by
    ext u; simp [Sm, StrictMono]
  rw [this]
  refine (MeasurableSet.iInter fun i => (measurableSet_lt measurable_const (measurable_pi_apply i)).inter (measurableSet_lt (measurable_pi_apply i) measurable_const)).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
  by_cases h : i < j
  · simpa [h] using measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  · simp [h]
section rec
variable (q β : ℝ) (a : Y.V → ℝ≥0∞) (z : ℝ → Finset S)
open Classical in
/-- weight of the history after time `t` -/
def Wr : (n : ℕ) → (Fin n → Y.V) → ℝ → (S → Option Y.Λ) → (Fin n → ℝ) → ℝ≥0∞
  | 0, _, t, η, _ => er (Real.exp (-(q * Nf η * (β - t))))
  | n+1, v, t, η, u => er (Real.exp (-(q * Nf η * (u 0 - t)))) * ((if Adm (z (u 0)) (v 0) η then a (v 0) else 0) * Wr n (Fin.tail v) (u 0) (upd (v 0) η) (Fin.tail u))
variable {q β a z}
lemma adm_meas (hz : ∀ x, MeasurableSet {s | x ∈ z s}) (v : Y.V) (η : S → Option Y.Λ) : MeasurableSet {s | Adm (z s) v η} := by
  have : {s | Adm (z s) v η} = (⋂ x ∈ Y.X v.1, {s | x ∈ z s} ∩ {_s | η x = mask (v.2.1 x)}) ∩ {_s | ∀ x, x ∉ Y.X v.1 → v.2.1 x = Y.e ∧ v.2.2 x = Y.e} := by
    ext s; simp [Adm]
  rw [this]
  exact (Finset.measurableSet_biInter _ fun x _ => (hz x).inter (MeasurableSet.const _)).inter (MeasurableSet.const _)
open Classical in
lemma Wr_meas (hz : ∀ x, MeasurableSet {s | x ∈ z s}) : ∀ (n : ℕ) (v : Fin n → Y.V) (η : S → Option Y.Λ), Measurable fun p : ℝ × (Fin n → ℝ) => Wr q β a z n v p.1 η p.2
  | 0, v, η => by
    show Measurable fun p : ℝ × (Fin 0 → ℝ) => er (Real.exp (-(q * Nf η * (β - p.1))))
    fun_prop
  | n+1, v, η => by
    have ih := Wr_meas hz n (Fin.tail v) (upd (v 0) η)
    have h0 : Measurable fun p : ℝ × (Fin (n+1) → ℝ) => p.2 0 := (measurable_pi_apply 0).comp measurable_snd
    have ht : Measurable fun p : ℝ × (Fin (n+1) → ℝ) => (Fin.tail p.2 : Fin n → ℝ) := measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).comp measurable_snd
    have h1 : Measurable fun p : ℝ × (Fin (n+1) → ℝ) => er (Real.exp (-(q * Nf η * (p.2 0 - p.1)))) := by fun_prop
    have h2 : Measurable fun p : ℝ × (Fin (n+1) → ℝ) => if Adm (z (p.2 0)) (v 0) η then a (v 0) else 0 := Measurable.ite (h0 (adm_meas hz (v 0) η)) measurable_const measurable_const
    exact h1.mul (h2.mul (ih.comp (h0.prodMk ht)))
open Classical in
/-- peel off the first vertex -/
lemma peel (hz : ∀ x, MeasurableSet {s | x ∈ z s}) (n : ℕ) (v : Fin (n+1) → Y.V) (η : S → Option Y.Λ) (t : ℝ) :
    ∫⁻ u in Sm (n+1) t β, Wr q β a z (n+1) v t η u = ∫⁻ s in Set.Ioo t β, er (Real.exp (-(q * Nf η * (s - t)))) * ((if Adm (z s) (v 0) η then a (v 0) else 0) * ∫⁻ u in Sm n s β, Wr q β a z n (Fin.tail v) s (upd (v 0) η) u) := by
  have e := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have cs : ∀ p : ℝ × (Fin n → ℝ), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm p = Fin.cons p.1 p.2 := fun p => by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [← lintegral_indicator (Sm_meas _ _ _), ← e.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  have m1 := Wr_meas (q := q) (β := β) (a := a) hz (n+1) v η
  have mm : Measurable fun p : ℝ × (Fin n → ℝ) => (Sm (n+1) t β).indicator (Wr q β a z (n+1) v t η) ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm p) :=
    ((m1.comp (measurable_const.prodMk measurable_id)).indicator (Sm_meas _ _ _)).comp (MeasurableEquiv.measurable _)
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
  · have m2 : Measurable ((Sm n s β).indicator (Wr q β a z n (Fin.tail v) s (upd (v 0) η))) := ((Wr_meas (q := q) (β := β) (a := a) hz n (Fin.tail v) (upd (v 0) η)).comp (measurable_const.prodMk measurable_id : Measurable fun u : Fin n → ℝ => (s, u))).indicator (Sm_meas _ _ _)
    rw [Set.indicator_of_mem hs, ← lintegral_indicator (Sm_meas _ _ _), ← lintegral_const_mul _ m2, ← lintegral_const_mul _ (m2.const_mul _)]
    refine lintegral_congr fun u => ?_
    rw [cs]
    by_cases hu : u ∈ Sm n s β
    · rw [Set.indicator_of_mem ((mem u).2 ⟨hs, hu⟩), Set.indicator_of_mem hu]; rfl
    · rw [Set.indicator_of_notMem fun h => hu ((mem u).1 h).2, Set.indicator_of_notMem hu, mul_zero, mul_zero]
  · rw [Set.indicator_of_notMem hs]
    simp only [cs]
    rw [lintegral_eq_zero_iff' ?_]
    · refine Filter.Eventually.of_forall fun u => Set.indicator_of_notMem (fun h => hs ((mem u).1 h).1) _
    · have := mm.comp (measurable_const.prodMk measurable_id : Measurable fun u : Fin n → ℝ => (s, u))
      simpa only [Function.comp_def, cs] using this.aemeasurable
lemma Sm0 (t β : ℝ) : Sm 0 t β = Set.univ := by ext u; simp [Sm, StrictMono]
lemma inner_meas (hz : ∀ x, MeasurableSet {s | x ∈ z s}) (n : ℕ) (v : Fin n → Y.V) (η : S → Option Y.Λ) : Measurable fun s => ∫⁻ u in Sm n s β, Wr q β a z n v s η u := by
  have m : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.2 ∈ Sm n p.1 β} := by
    have : {p : ℝ × (Fin n → ℝ) | p.2 ∈ Sm n p.1 β} = (⋂ i, {p : ℝ × (Fin n → ℝ) | p.1 < p.2 i}) ∩ {p | p.2 ∈ {u : Fin n → ℝ | (∀ i, u i < β) ∧ StrictMono u}} := by
      ext p; simp only [Sm, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, forall_and]; tauto
    rw [this]
    refine (MeasurableSet.iInter fun i => measurableSet_lt measurable_fst ((measurable_pi_apply i).comp measurable_snd)).inter (measurable_snd ?_)
    have : {u : Fin n → ℝ | (∀ i, u i < β) ∧ StrictMono u} = (⋂ i, {u : Fin n → ℝ | u i < β}) ∩ ⋂ i, ⋂ j, {u : Fin n → ℝ | i < j → u i < u j} := by
      ext u; simp [StrictMono]
    rw [this]
    refine (MeasurableSet.iInter fun i => measurableSet_lt (measurable_pi_apply i) measurable_const).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
    by_cases h : i < j
    · simpa [h] using measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
    · simp [h]
  have h := ((Wr_meas (q := q) (β := β) (a := a) hz n v η).indicator m).lintegral_prod_right' (ν := (volume : Measure (Fin n → ℝ)))
  have e : (fun s => ∫⁻ u in Sm n s β, Wr q β a z n v s η u) = fun s => ∫⁻ u, ({p : ℝ × (Fin n → ℝ) | p.2 ∈ Sm n p.1 β}.indicator fun p => Wr q β a z n v p.1 η p.2) (s, u) := by
    funext s; rw [← lintegral_indicator (Sm_meas _ _ _)]; rfl
  rw [e]; exact h
/-- the bound to be proved -/
def Et (c β : ℝ) (z : ℝ → Finset S) (t : ℝ) : ℝ := Real.exp (c * ∫ s in t..β, ((z s).card : ℝ))
open Classical in
/-- **total weight of all histories after time `t`** -/
theorem total_le (hz : ∀ x, MeasurableSet {s | x ∈ z s}) (hq : 0 ≤ q) {c : ℝ} (hc : 0 ≤ c)
    (R : ∀ (T : Finset S) (η : S → Option Y.Λ), ∑' v, (if Adm T v η then a v else 0) ≤ er (q * Nf η + c * T.card))
    (ftc : ∀ p : ℝ, 0 ≤ p → ∀ t, 0 ≤ t → t ≤ β → er (Real.exp (-(p * (β - t)))) + ∫⁻ s in Set.Ioo t β, er (Real.exp (-(p * (s - t))) * ((p + c * (z s).card) * Et c β z s)) ≤ er (Et c β z t)) :
    ∀ (N : ℕ) (t : ℝ), 0 ≤ t → t ≤ β → ∀ η : S → Option Y.Λ, ∑ n ∈ Finset.range N, ∑' v : Fin n → Y.V, ∫⁻ u in Sm n t β, Wr q β a z n v t η u ≤ er (Et c β z t) := by
  intro N; induction N with
  | zero => intro t _ _ η; simp
  | succ N ih =>
    intro t h0 h1 η
    rw [Finset.sum_range_succ']
    have t0 : ∑' v : Fin 0 → Y.V, ∫⁻ u in Sm 0 t β, Wr q β a z 0 v t η u = er (Real.exp (-(q * Nf η * (β - t)))) := by
      rw [tsum_eq_single (Fin.elim0 : Fin 0 → Y.V) fun A h => absurd (Subsingleton.elim _ _) h, Sm0, Measure.restrict_univ]
      show ∫⁻ _u : Fin 0 → ℝ, er (Real.exp (-(q * Nf η * (β - t)))) = _
      rw [lintegral_const]; simp [volume_pi]
    have t1 : ∀ n, ∑' v : Fin (n+1) → Y.V, ∫⁻ u in Sm (n+1) t β, Wr q β a z (n+1) v t η u =
        ∫⁻ s in Set.Ioo t β, er (Real.exp (-(q * Nf η * (s - t)))) * ∑' v₀ : Y.V, (if Adm (z s) v₀ η then a v₀ else 0) * ∑' v : Fin n → Y.V, ∫⁻ u in Sm n s β, Wr q β a z n v s (upd v₀ η) u := fun n => by
      rw [← (Fin.consEquiv fun _ : Fin (n+1) => Y.V).tsum_eq, ENNReal.tsum_prod']
      have e : ∀ (v₀ : Y.V) (v : Fin n → Y.V), ∫⁻ u in Sm (n+1) t β, Wr q β a z (n+1) ((Fin.consEquiv fun _ : Fin (n+1) => Y.V) (v₀, v)) t η u = ∫⁻ s in Set.Ioo t β, er (Real.exp (-(q * Nf η * (s - t)))) * ((if Adm (z s) v₀ η then a v₀ else 0) * ∫⁻ u in Sm n s β, Wr q β a z n v s (upd v₀ η) u) := fun v₀ v => peel hz n _ η t
      simp only [e]
      have m1 : Measurable fun s : ℝ => er (Real.exp (-(q * Nf η * (s - t)))) := by fun_prop
      have m2 : ∀ v₀ : Y.V, Measurable fun s : ℝ => if Adm (z s) v₀ η then a v₀ else 0 := fun v₀ => Measurable.ite (adm_meas hz v₀ η) measurable_const measurable_const
      have m3 : ∀ (v₀ : Y.V) (v : Fin n → Y.V), Measurable fun s : ℝ => er (Real.exp (-(q * Nf η * (s - t)))) * ((if Adm (z s) v₀ η then a v₀ else 0) * ∫⁻ u in Sm n s β, Wr q β a z n v s (upd v₀ η) u) := fun v₀ v => m1.mul ((m2 v₀).mul (inner_meas hz n v _))
      simp only [← ENNReal.tsum_mul_left]
      rw [lintegral_tsum fun v₀ => (Measurable.ennreal_tsum fun v => m3 v₀ v).aemeasurable]
      exact tsum_congr fun v₀ => (lintegral_tsum fun v => (m3 v₀ v).aemeasurable).symm
    rw [t0, add_comm]; simp only [t1]
    refine le_trans (add_le_add le_rfl ?_) (ftc (q * Nf η) (by positivity) t h0 h1)
    rw [← lintegral_finset_sum _ fun n _ => ?_]
    · refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
      rw [← Finset.mul_sum, ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine mul_le_mul_left' ?_ _
      rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      simp only [← Finset.mul_sum]
      calc _ ≤ ∑' v₀ : Y.V, (if Adm (z s) v₀ η then a v₀ else 0) * er (Et c β z s) := ENNReal.tsum_le_tsum fun v₀ => mul_le_mul_left' (ih s (h0.trans hs.1.le) hs.2.le _) _
        _ ≤ er (q * Nf η + c * (z s).card) * er (Et c β z s) := by rw [ENNReal.tsum_mul_right]; exact mul_le_mul_right' (R _ _) _
        _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
    · have m1 : Measurable fun s : ℝ => er (Real.exp (-(q * Nf η * (s - t)))) := by fun_prop
      exact m1.mul (Measurable.ennreal_tsum fun v₀ => (Measurable.ite (adm_meas hz v₀ η) measurable_const measurable_const).mul (Measurable.ennreal_tsum fun v => inner_meas hz n v _))
end rec
/-! ## the time integral -/
/-- sites of `Z` in the slab of `s` -/
def zs (τ : ℝ) {M : ℕ} (Z : Finset (S × Fin M)) (s : ℝ) : Finset S := by classical exact Finset.univ.filter fun x => ∃ j, (x, j) ∈ Z ∧ s ∈ slabS τ (j : ℕ)
lemma zs_meas (τ : ℝ) {M : ℕ} (Z : Finset (S × Fin M)) (x : S) : MeasurableSet {s | x ∈ zs τ Z s} := by
  classical
  have : {s | x ∈ zs τ Z s} = ⋃ j : Fin M, {s | (x, j) ∈ Z} ∩ slabS τ (j : ℕ) := by ext s; simp [zs]
  rw [this]; exact MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter measurableSet_Ico
lemma slab_uniq {τ : ℝ} (hτ : 0 < τ) {t : ℝ} {j j' : ℕ} (h : t ∈ slabS τ j) (h' : t ∈ slabS τ j') : j = j' := by
  have a1 : (j:ℝ) < j' + 1 := lt_of_mul_lt_mul_right (h.1.trans_lt h'.2) hτ.le
  have a2 : (j':ℝ) < j + 1 := lt_of_mul_lt_mul_right (h'.1.trans_lt h.2) hτ.le
  have a3 : (j:ℕ) < j' + 1 := by exact_mod_cast a1
  have a4 : (j':ℕ) < j + 1 := by exact_mod_cast a2
  omega
lemma slab_fl {τ : ℝ} (hτ : 0 < τ) {t : ℝ} {j : ℕ} : t ∈ slabS τ j ↔ ⌊t / τ⌋ = (j : ℤ) := by
  rw [Int.floor_eq_iff, le_div_iff₀ hτ, div_lt_iff₀ hτ]; rfl
lemma card_ii (τ : ℝ) {M : ℕ} (Z : Finset (S × Fin M)) (a b : ℝ) : IntervalIntegrable (fun s => ((zs τ Z s).card : ℝ)) volume a b := by
  refine (intervalIntegrable_const (c := (Fintype.card S : ℝ))).mono_fun ?_ (Filter.Eventually.of_forall fun t => ?_)
  · have : (fun s => ((zs τ Z s).card : ℝ)) = fun s => ∑ x, {s | x ∈ zs τ Z s}.indicator (fun _ => (1:ℝ)) s := by
      funext s; classical
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]; simp [Set.indicator_apply]
    rw [this]; exact (Finset.measurable_sum _ fun x _ => measurable_const.indicator (zs_meas τ Z x)).aestronglyMeasurable
  · simp only [Real.norm_natCast]; exact_mod_cast Finset.card_le_univ _
lemma sm_card (τ : ℝ) {M : ℕ} (Z : Finset (S × Fin M)) : AEStronglyMeasurable (fun s => ((zs τ Z s).card : ℝ)) volume := by
  have : (fun s => ((zs τ Z s).card : ℝ)) = fun s => ∑ x, {s | x ∈ zs τ Z s}.indicator (fun _ => (1:ℝ)) s := by
    funext s; classical
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]; simp [Set.indicator_apply]
  rw [this]; exact (Finset.measurable_sum _ fun x _ => measurable_const.indicator (zs_meas τ Z x)).aestronglyMeasurable
/-- the total: `∫ |Z_{j(s)}| ds = τ|Z|` -/
lemma card_total {τ : ℝ} (hτ : 0 < τ) {M : ℕ} (Z : Finset (S × Fin M)) : ∫ s in (0:ℝ)..(M*τ), ((zs τ Z s).card : ℝ) = τ * Z.card := by
  classical
  rw [slab_union hτ M _ (card_ii τ Z), ← Fin.sum_univ_eq_sum_range (fun j : ℕ => ∫ s in ((j:ℝ)*τ)..(((j:ℝ)+1)*τ), ((zs τ Z s).card : ℝ)) M]
  have h : ∀ j : Fin M, ∫ s in ((j:ℕ):ℝ)*τ..(((j:ℕ):ℝ)+1)*τ, ((zs τ Z s).card : ℝ) = τ * ((Z.filter fun c => c.2 = j).card : ℝ) := fun j => by
    have hle : ((j:ℕ):ℝ)*τ ≤ (((j:ℕ):ℝ)+1)*τ := by nlinarith
    rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ico]
    rw [setIntegral_congr_fun (g := fun _ => ((Z.filter fun c => c.2 = j).card : ℝ)) measurableSet_Ico fun s hs => ?_]
    · rw [setIntegral_const, smul_eq_mul]; simp only [Measure.real, Real.volume_Ico]; rw [ENNReal.toReal_ofReal (by linarith)]; ring
    · have hs' : s ∈ slabS τ (j:ℕ) := hs
      dsimp only; congr 1
      refine Finset.card_bij (fun x _ => (x, j)) (fun x hx => ?_) (fun x _ y _ h => congrArg Prod.fst h) (fun c hc => ?_)
      · obtain ⟨j', h1, h2⟩ := (Finset.mem_filter.1 hx).2
        have : j' = j := Fin.ext (slab_uniq hτ h2 hs')
        subst this; exact Finset.mem_filter.2 ⟨h1, rfl⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
        exact ⟨c.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, j, by rw [← h2]; exact h1, hs'⟩, Prod.ext rfl h2.symm⟩
  simp only [h]
  rw [← Finset.mul_sum]; congr 1
  exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)).symm
lemma ftc_zs {τ : ℝ} (hτ : 0 < τ) {M : ℕ} (Z : Finset (S × Fin M)) {β c : ℝ} (hc : 0 ≤ c) (p : ℝ) (hp : 0 ≤ p) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ β) :
    er (Real.exp (-(p * (β - t)))) + ∫⁻ s in Set.Ioo t β, er (Real.exp (-(p * (s - t))) * ((p + c * (zs τ Z s).card) * Et c β (zs τ Z) s)) ≤ er (Et c β (zs τ Z) t) := by
  set f : ℝ → ℝ := fun s => -(Real.exp (-(p * (s - t))) * Et c β (zs τ Z) s) with hf
  set f' : ℝ → ℝ := fun s => Real.exp (-(p * (s - t))) * ((p + c * (zs τ Z s).card) * Et c β (zs τ Z) s) with hf'
  have ge : ∀ s, ∫ r in s..β, ((zs τ Z r).card : ℝ) = (∫ r in (0:ℝ)..β, ((zs τ Z r).card : ℝ)) - ∫ r in (0:ℝ)..s, ((zs τ Z r).card : ℝ) := fun s => by
    rw [eq_sub_iff_add_eq, add_comm]; exact intervalIntegral.integral_add_adjacent_intervals (card_ii τ Z _ _) (card_ii τ Z _ _)
  have cG : Continuous fun s => ∫ r in (0:ℝ)..s, ((zs τ Z r).card : ℝ) := intervalIntegral.continuous_primitive (card_ii τ Z) 0
  have eE : Et c β (zs τ Z) = fun s => Real.exp (c * ((∫ r in (0:ℝ)..β, ((zs τ Z r).card : ℝ)) - ∫ r in (0:ℝ)..s, ((zs τ Z r).card : ℝ))) := by funext s; unfold Et; rw [ge]
  have cE : Continuous (Et c β (zs τ Z)) := by rw [eE]; fun_prop
  have cf : Continuous f := by rw [hf]; fun_prop
  have ii : IntervalIntegrable f' volume t β := by
    have : f' = fun s => (Real.exp (-(p * (s - t))) * p * Et c β (zs τ Z) s) + (Real.exp (-(p * (s - t))) * c * Et c β (zs τ Z) s) * ((zs τ Z s).card : ℝ) := by funext s; rw [hf']; ring
    rw [this]
    exact (Continuous.intervalIntegrable (by fun_prop) _ _).add ((card_ii τ Z _ _).continuousOn_mul (by fun_prop))
  have hd : ∀ s ∈ Set.Ioo (min t β) (max t β), HasDerivWithinAt f (f' s) (Set.Ioi s) s := fun s hs => by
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
    have dE : HasDerivWithinAt (Et c β (zs τ Z)) (Et c β (zs τ Z) s * (c * -((zs τ Z s).card : ℝ))) (Set.Ioi s) s := by
      rw [eE]; exact ((dG.const_sub _).const_mul c).exp
    have dP : HasDerivAt (fun s => Real.exp (-(p * (s - t)))) (Real.exp (-(p * (s - t))) * -(p * 1)) s := ((((hasDerivAt_id s).sub_const t).const_mul p).neg).exp
    have := (dP.hasDerivWithinAt.mul dE).neg
    refine this.congr_deriv ?_
    rw [hf']; ring
  have key := intervalIntegral.integral_eq_sub_of_hasDeriv_right cf.continuousOn hd ii
  have nn : ∀ s, 0 ≤ f' s := fun s => by rw [hf']; unfold Et; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (f := f') ?_ (Filter.Eventually.of_forall nn), ← ENNReal.ofReal_add (Real.exp_pos _).le (setIntegral_nonneg measurableSet_Ioo fun s _ => nn s)]
  · refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1, key, hf]
    have : Et c β (zs τ Z) β = 1 := by unfold Et; simp
    dsimp only; rw [this]; simp
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h1).1 ii).mono_set Set.Ioo_subset_Ioc_self
/-! ## the recursion on actual configurations -/
lemma nf_ii {n : ℕ} (v : Fin n → Y.V) (η : S → Option Y.Λ) (u : Fin n → ℝ) (f : (S → Option Y.Λ) → ℝ) (a b : ℝ) : IntervalIntegrable (fun s => f (stk v η (Nt u s))) volume a b := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun η : S → Option Y.Λ => |f η|).bddAbove
  exact (intervalIntegrable_const (c := B)).mono_fun (stt_meas (⟨⟨n, v, η⟩, u⟩ : Y.Ω) f).aestronglyMeasurable (Filter.Eventually.of_forall fun t => (hB ⟨_, rfl⟩).trans (le_abs_self _))
lemma Nt_lt {n : ℕ} {u : Fin (n+1) → ℝ} (hu : StrictMono u) {s : ℝ} (h : s < u 0) : Nt u s = 0 := by
  unfold Nt; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro k _ hk
  exact absurd (hu.monotone (Fin.zero_le k)) (not_le.2 (hk.trans_lt h))
lemma Nt_ge {n : ℕ} {u : Fin (n+1) → ℝ} {s : ℝ} (h : u 0 ≤ s) : Nt u s = Nt (Fin.tail u) s + 1 := by
  unfold Nt; simp only [Finset.card_filter]; rw [Fin.sum_univ_succ, if_pos h, add_comm]; rfl
lemma split_int {n : ℕ} (v : Fin (n+1) → Y.V) (η : S → Option Y.Λ) {u : Fin (n+1) → ℝ} {t β : ℝ} (hu : u ∈ Sm (n+1) t β) (f : (S → Option Y.Λ) → ℝ) :
    ∫ s in t..β, f (stk v η (Nt u s)) = f η * (u 0 - t) + ∫ s in (u 0)..β, f (stk (Fin.tail v) (upd (v 0) η) (Nt (Fin.tail u) s)) := by
  have h0 := hu.1 0
  rw [← intervalIntegral.integral_add_adjacent_intervals (nf_ii v η u f t (u 0)) (nf_ii v η u f (u 0) β)]
  congr 1
  · rw [intervalIntegral.integral_of_le h0.1.le, integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun (g := fun _ => f η) measurableSet_Ioo fun s hs => ?_]
    · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [h0.1]), mul_comm]
    · dsimp only; rw [Nt_lt hu.2 hs.2]; rfl
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le h0.2.le] at hs
    dsimp only; rw [Nt_ge hs.1, stk_tail]
open Classical in
lemma Wr_eq {q β : ℝ} {a : Y.V → ℝ≥0∞} {z : ℝ → Finset S} : ∀ (n : ℕ) (v : Fin n → Y.V) (t : ℝ) (η : S → Option Y.Λ) (u : Fin n → ℝ), u ∈ Sm n t β → t ≤ β → (∀ k, Adm (z (u k)) (v k) (stk v η k)) →
    Wr q β a z n v t η u = (∏ k, a (v k)) * er (Real.exp (-(q * ∫ s in t..β, (Nf (stk v η (Nt u s)) : ℝ))))
  | 0, v, t, η, u, hu, ht, h => by
    have : ∀ s, stk v η (Nt u s) = η := fun s => by
      have : Nt u s = 0 := by unfold Nt; simp
      rw [this]; rfl
    simp only [this]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    show er _ = _; simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]; congr 2; ring
  | n+1, v, t, η, u, hu, ht, h => by
    have h0 := hu.1 0
    have hu' : Fin.tail u ∈ Sm n (u 0) β := ⟨fun i => ⟨hu.2 (Fin.succ_pos i), (hu.1 i.succ).2⟩, fun i j hij => hu.2 (Fin.succ_lt_succ_iff.2 hij)⟩
    have ih := Wr_eq (q := q) (β := β) (a := a) (z := z) n (Fin.tail v) (u 0) (upd (v 0) η) (Fin.tail u) hu' h0.2.le fun k => by
      have := h k.succ; rw [show ((k.succ : Fin (n+1)) : ℕ) = (k:ℕ) + 1 from rfl, stk_tail] at this; exact this
    show er _ * ((if Adm (z (u 0)) (v 0) η then a (v 0) else 0) * Wr q β a z n (Fin.tail v) (u 0) (upd (v 0) η) (Fin.tail u)) = _
    rw [if_pos (show Adm (z (u 0)) (v 0) η from h 0), ih, split_int v η hu fun η => (Nf η : ℝ), Fin.prod_univ_succ, mul_add, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc q]
    show _ = a (v 0) * (∏ k : Fin n, a (Fin.tail v k)) * _
    ring
/-! ## the outgoing weight of the letters -/
section rate
variable (Y) in
/-- `‖m0‖+‖m1‖` with the factor `ex^deg` -/
def aw (ex : ℝ) (v : Y.V) : ℝ := (‖Y.m0 v.1 v.2.2 v.2.1‖ + ‖Y.m1 v.1 v.2.2 v.2.1‖) * ex ^ Y.deg v.1
/-- column sum over a set of outputs -/
lemma col {K : Type} [Fintype K] [DecidableEq K] (B : Matrix K K ℂ) {c : ℝ} (hB : FH.A.OpLe B c) (α : K) (T : Finset K) : ∑ β ∈ T, ‖B β α‖ ≤ Real.sqrt T.card * c := by
  have h1 := hB.2 (Pi.single α 1)
  have h2 : FH.A.nrm (Pi.single α (1:ℂ)) = 1 := by
    unfold FH.A.nrm; rw [EuclideanSpace.norm_eq, Finset.sum_eq_single α]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h2, mul_one] at h1
  have h3 : FH.A.nrm (Matrix.mulVec B (Pi.single α 1)) = Real.sqrt (∑ β, ‖B β α‖^2) := by
    unfold FH.A.nrm; rw [EuclideanSpace.norm_eq]; simp
  rw [h3] at h1
  have h4 := Real.sum_mul_le_sqrt_mul_sqrt T (fun _ : K => (1:ℝ)) (fun β => ‖B β α‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h4
  refine h4.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt ?_).trans h1) (Real.sqrt_nonneg _))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
variable (hL : Fintype.card Y.Λ ≤ 2^16) (h4 : (Finset.univ.filter fun l : Y.Λ => Y.succ l = true).card = 4)
include hL h4
open Classical in
/-- one letter, one state -/
lemma one_letter {ex : ℝ} (he : 0 ≤ ex) (i : Y.ι) {c c' : ℝ} (h0 : FH.A.OpLe (locM i (Y.m0 i)) c) (h1 : FH.A.OpLe (locM i (Y.m1 i)) c') (T : Finset S) (η : S → Option Y.Λ) :
    ∑ p : (S → Y.Λ) × (S → Y.Λ), (if Adm T (i, p) η then er (aw Y ex (i, p)) else 0) ≤ er (2 ^ (10 * (Y.X i).card) * (c + c') * ex ^ Y.deg i) := by
  set In : Finset (S → Y.Λ) := Finset.univ.filter fun α => (∀ x ∈ Y.X i, η x = mask (α x)) ∧ ∀ x, x ∉ Y.X i → α x = Y.e with hIn
  set Ou : Finset (S → Y.Λ) := Finset.univ.filter fun α => ∀ x, x ∉ Y.X i → α x = Y.e with hOu
  have sd : ∀ α : S → Y.Λ, (∀ x, x ∉ Y.X i → α x = Y.e) → std Y (Y.X i) α = α := fun α h => by
    funext x; unfold std; split_ifs with hx
    · rfl
    · exact (h x hx).symm
  have cO : (Ou.card : ℝ) ≤ 2 ^ (16 * (Y.X i).card) := by
    have : Ou.card ≤ (2^16) ^ (Y.X i).card := by
      refine (Finset.card_le_card (t := Fintype.piFinset fun x => if x ∈ Y.X i then Finset.univ else {Y.e}) fun α h => ?_).trans ?_
      · rw [Fintype.mem_piFinset]; intro x; split_ifs with hx
        · exact Finset.mem_univ _
        · exact Finset.mem_singleton.2 ((Finset.mem_filter.1 h).2 x hx)
      · rw [Fintype.card_piFinset]
        calc _ = ∏ x : S, if x ∈ Y.X i then Fintype.card Y.Λ else 1 := Finset.prod_congr rfl fun x _ => by split_ifs <;> simp
          _ = Fintype.card Y.Λ ^ (Y.X i).card := by rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
          _ ≤ _ := Nat.pow_le_pow_left hL _
    calc (Ou.card : ℝ) ≤ ((2^16 : ℕ) : ℝ) ^ (Y.X i).card := by exact_mod_cast this
      _ = _ := by rw [pow_mul]; norm_num
  have cI : (In.card : ℝ) ≤ 4 ^ (Y.X i).card := by
    have : In.card ≤ 4 ^ (Y.X i).card := by
      refine (Finset.card_le_card (t := Fintype.piFinset fun x => if x ∈ Y.X i then (match η x with | none => Finset.univ.filter fun l : Y.Λ => Y.succ l = true | some l => {l}) else {Y.e}) fun α h => ?_).trans ?_
      · obtain ⟨a1, a2⟩ := (Finset.mem_filter.1 h).2
        rw [Fintype.mem_piFinset]; intro x; split_ifs with hx
        · have := a1 x hx; unfold mask at this
          split_ifs at this with hs
          · rw [this]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩
          · rw [this]; exact Finset.mem_singleton_self _
        · exact Finset.mem_singleton.2 (a2 x hx)
      · rw [Fintype.card_piFinset]
        calc _ ≤ ∏ x : S, if x ∈ Y.X i then 4 else 1 := Finset.prod_le_prod' fun x _ => by
              split_ifs
              · cases η x with
                | none => exact h4.le
                | some l => simp
              · simp
          _ = _ := by rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    exact_mod_cast this
  have hsq : Real.sqrt Ou.card ≤ 2 ^ (8 * (Y.X i).card) := by
    rw [Real.sqrt_le_left (by positivity), ← pow_mul]; convert cO using 2; ring
  have cc : 0 ≤ c + c' := add_nonneg h0.1 h1.1
  have key : ∀ α ∈ In, ∑ β ∈ Ou, aw Y ex (i, (α, β)) ≤ 2 ^ (8 * (Y.X i).card) * (c + c') * ex ^ Y.deg i := fun α hα => by
    have hα' := sd α (Finset.mem_filter.1 hα).2.2
    have e : ∀ m : (S → Y.Λ) → (S → Y.Λ) → ℂ, ∀ β ∈ Ou, m β α = locM i m β α := fun m β hβ => (if_pos ⟨sd β (Finset.mem_filter.1 hβ).2, hα'⟩).symm
    unfold aw; dsimp only
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_congr (g := fun β => ‖locM i (Y.m0 i) β α‖) rfl fun β hβ => by rw [e (Y.m0 i) β hβ], Finset.sum_congr (f := fun β => ‖Y.m1 i β α‖) (g := fun β => ‖locM i (Y.m1 i) β α‖) rfl fun β hβ => congrArg norm (e (Y.m1 i) β hβ)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have a := (col _ h0 α Ou).trans (mul_le_mul_of_nonneg_right hsq h0.1)
    have b := (col _ h1 α Ou).trans (mul_le_mul_of_nonneg_right hsq h1.1)
    linarith
  have an : ∀ v, 0 ≤ aw Y ex v := fun v => by unfold aw; positivity
  calc _ ≤ ∑ p ∈ In ×ˢ Ou, er (aw Y ex (i, p)) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset fun p hp => ?_
        obtain ⟨a1, a2⟩ := (Finset.mem_filter.1 hp).2
        exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx => (a1 x hx).2, fun x hx => (a2 x hx).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx => (a2 x hx).2⟩⟩
    _ = er (∑ α ∈ In, ∑ β ∈ Ou, aw Y ex (i, (α, β))) := by rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => an _, Finset.sum_product]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum key).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
        calc _ ≤ 4 ^ (Y.X i).card * (2 ^ (8 * (Y.X i).card) * (c + c') * ex ^ Y.deg i) := mul_le_mul_of_nonneg_right cI (by positivity)
          _ = _ := by rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul]; ring
omit hL h4 in
open Classical in
/-- letters of one degree at one site -/
lemma inc {ex : ℝ} (he : 0 ≤ ex) {c c' : Y.ι → ℝ} (h0 : ∀ i, 0 ≤ c i + c' i) (s : ℕ → ℕ) (hX : ∀ i, (Y.X i).card ≤ s (Y.deg i)) (x : S) (d : ℕ) {B : ℝ}
    (h : ∀ I : Finset Y.ι, (∀ i ∈ I, x ∈ Y.X i) → (∀ i ∈ I, Y.deg i = d) → ∑ i ∈ I, (c i + c' i) ≤ B) :
    ∑' i, (if Y.deg i = d ∧ x ∈ Y.X i then er (2 ^ (10 * (Y.X i).card) * (c i + c' i) * ex ^ Y.deg i) else 0) ≤ er (2 ^ (10 * s d) * ex ^ d * B) := by
  rw [ENNReal.tsum_eq_iSup_sum]; refine iSup_le fun I => ?_
  rw [← Finset.sum_filter]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (h0 i)) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := h (I.filter fun i => Y.deg i = d ∧ x ∈ Y.X i) (fun i hi => (Finset.mem_filter.1 hi).2.2) fun i hi => (Finset.mem_filter.1 hi).2.1
  refine le_trans (Finset.sum_le_sum (g := fun i => 2 ^ (10 * s d) * ex ^ d * (c i + c' i)) fun i hi => ?_) (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h2 (by positivity))
  obtain ⟨-, a, -⟩ := Finset.mem_filter.1 hi
  have := hX i; rw [a] at this; rw [a]
  have p : (2:ℝ) ^ (10 * (Y.X i).card) ≤ 2 ^ (10 * s d) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc _ = 2 ^ (10 * (Y.X i).card) * ((c i + c' i) * ex ^ d) := by ring
    _ ≤ 2 ^ (10 * s d) * ((c i + c' i) * ex ^ d) := mul_le_mul_of_nonneg_right p (mul_nonneg (h0 i) (by positivity))
    _ = _ := by ring
open Classical in
/-- **total outgoing rate of a state** -/
theorem rate_le {ex B1 B2 : ℝ} (he : 0 ≤ ex) {B : ℕ → ℝ} {c c' : Y.ι → ℝ} (nn : ∀ i, FH.A.OpLe (locM i (Y.m0 i)) (c i) ∧ FH.A.OpLe (locM i (Y.m1 i)) (c' i)) (s : ℕ → ℕ) (hX : ∀ i, (Y.X i).card ≤ s (Y.deg i)) (d1 : ∀ i, 1 ≤ Y.deg i) (ne : ∀ i, (Y.X i).Nonempty)
    (sand : ∀ i, Y.deg i ≤ 2 → ∀ β α, (Y.m0 i β α ≠ 0 ∨ Y.m1 i β α ≠ 0) → (∃ x ∈ Y.X i, Y.succ (α x) = false) ∧ ∃ x ∈ Y.X i, Y.succ (β x) = false)
    (h1 : ∀ x, ∀ I : Finset Y.ι, (∀ i ∈ I, x ∈ Y.X i) → (∀ i ∈ I, Y.deg i = 1) → ∑ i ∈ I, (c i + c' i) ≤ B1)
    (h2 : ∀ x, ∀ I : Finset Y.ι, (∀ i ∈ I, x ∈ Y.X i) → (∀ i ∈ I, Y.deg i = 2) → ∑ i ∈ I, (c i + c' i) ≤ B2)
    (h3 : ∀ x, ∀ d, 3 ≤ d → ∀ I : Finset Y.ι, (∀ i ∈ I, x ∈ Y.X i) → (∀ i ∈ I, Y.deg i = d) → ∑ i ∈ I, (c i + c' i) ≤ B d) (T : Finset S) (η : S → Option Y.Λ) :
    ∑' v : Y.V, (if Adm T v η then er (aw Y ex v) else 0) ≤ Nf η * (er (2 ^ (10 * s 1) * ex * B1) + er (2 ^ (10 * s 2) * ex ^ 2 * B2)) + T.card * ∑' d : ℕ, er (2 ^ (10 * s (d + 3)) * ex ^ (d + 3) * B (d + 3)) := by
  set w : Y.ι → ℝ≥0∞ := fun i => er (2 ^ (10 * (Y.X i).card) * (c i + c' i) * ex ^ Y.deg i) with hw
  set F : Finset S := Finset.univ.filter fun x => η x ≠ none with hF
  have c0 : ∀ i, 0 ≤ c i + c' i := fun i => add_nonneg (nn i).1.1 (nn i).2.1
  rw [ENNReal.tsum_prod']; simp only [tsum_fintype]
  have per : ∀ i, ∑ p : (S → Y.Λ) × (S → Y.Λ), (if Adm T (i, p) η then er (aw Y ex (i, p)) else 0) ≤
      (∑ x ∈ F, ((if Y.deg i = 1 ∧ x ∈ Y.X i then w i else 0) + if Y.deg i = 2 ∧ x ∈ Y.X i then w i else 0)) + ∑ x ∈ T, ∑' d : ℕ, if Y.deg i = d + 3 ∧ x ∈ Y.X i then w i else 0 := fun i => by
    by_cases z : ∑ p : (S → Y.Λ) × (S → Y.Λ), (if Adm T (i, p) η then er (aw Y ex (i, p)) else 0) = 0
    · rw [z]; exact zero_le _
    · have b := one_letter hL h4 he i (nn i).1 (nn i).2 T η
      obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
      have ad : Adm T (i, p) η := by by_contra c; exact hp (if_neg c)
      rw [if_pos ad] at hp
      have m : Y.m0 i p.2 p.1 ≠ 0 ∨ Y.m1 i p.2 p.1 ≠ 0 := by
        by_contra c; push_neg at c; apply hp; unfold aw; dsimp only; rw [c.1, c.2]; simp
      by_cases hd : Y.deg i ≤ 2
      · obtain ⟨⟨x, hx, hs⟩, -⟩ := sand i hd _ _ m
        have xF : x ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [(ad.1 x hx).2]; unfold mask; rw [if_neg (by simp [show Y.succ (p.1 x) = false from hs])]; simp⟩
        refine b.trans (le_trans ?_ (self_le_add_right _ _))
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le _) xF)
        have := d1 i
        rcases (by omega : Y.deg i = 1 ∨ Y.deg i = 2) with h | h
        · rw [if_pos ⟨h, hx⟩]; exact self_le_add_right _ _
        · rw [if_pos (show Y.deg i = 2 ∧ x ∈ Y.X i from ⟨h, hx⟩)]; exact self_le_add_left _ _
      · obtain ⟨x, hx⟩ := ne i
        refine b.trans (le_trans ?_ (self_le_add_left _ _))
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le _) (ad.1 x hx).1)
        refine le_trans ?_ (ENNReal.le_tsum (Y.deg i - 3))
        rw [if_pos ⟨by omega, hx⟩]
  refine (ENNReal.tsum_le_tsum per).trans ?_
  rw [ENNReal.tsum_add]
  refine add_le_add ?_ ?_
  · rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine (Finset.sum_le_card_nsmul F _ (er (2 ^ (10 * s 1) * ex * B1) + er (2 ^ (10 * s 2) * ex ^ 2 * B2)) fun x _ => ?_).trans (by rw [nsmul_eq_mul]; rfl)
    rw [ENNReal.tsum_add]
    refine add_le_add ((inc he c0 s hX x 1 (h1 x)).trans (le_of_eq ?_)) ((inc he c0 s hX x 2 (h2 x)).trans (le_of_eq ?_)) <;> simp
  · rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine (Finset.sum_le_card_nsmul T _ (∑' d : ℕ, er (2 ^ (10 * s (d + 3)) * ex ^ (d + 3) * B (d + 3))) fun x _ => ?_).trans (by rw [nsmul_eq_mul])
    rw [ENNReal.tsum_comm]
    exact ENNReal.tsum_le_tsum fun d => inc he c0 s hX x (d+3) (h3 x (d+3) (by omega))
end rate
/-! ## the total weight with prescribed footprint -/
lemma stk_fail {ω : Y.Ω} {per : Bool} (h : Valid per ω) : ∀ (k : ℕ) (x : S) (l : Y.Λ), stk ω.1.2.1 ω.1.2.2 k x = some l → Y.succ l = false
  | 0, x, l, e => h.fail x l e
  | k+1, x, l, e => by
    have ih := stk_fail h k x l
    change (if h : k < ω.1.1 then (if x ∈ Y.X (ω.1.2.1 ⟨k, h⟩).1 then mask ((ω.1.2.1 ⟨k, h⟩).2.2 x) else stk ω.1.2.1 ω.1.2.2 k x) else stk ω.1.2.1 ω.1.2.2 k x) = some l at e
    split_ifs at e
    · unfold mask at e; split_ifs at e with hs
      · have : _ = l := Option.some.inj e
        rw [← this]; simpa using hs
    · exact ih e
    · exact ih e
lemma sites_foot {τ : ℝ} (hτ : 0 < τ) {M : ℕ} (hM : 0 < M) {ω : Y.Ω} (hu : ω.2 ∈ Simp ω.1.1 (M*τ)) :
    (∀ k, ∀ x ∈ Y.X (ω.1.2.1 k).1, x ∈ zs τ (foot τ M ω) (ω.2 k)) ∧ ∀ x, ω.1.2.2 x ≠ none → x ∈ zs τ (foot τ M ω) 0 := by
  classical
  constructor
  · intro k x hx
    have h := hu.1 k
    have hj : ⌊ω.2 k / τ⌋ < M := Int.floor_lt.2 (by rw [div_lt_iff₀ hτ]; exact_mod_cast h.2)
    have h0 : 0 ≤ ⌊ω.2 k / τ⌋ := Int.floor_nonneg.2 (div_nonneg h.1.le hτ.le)
    let j : Fin M := ⟨⌊ω.2 k / τ⌋.toNat, by omega⟩
    have sj : ω.2 k ∈ slabS τ (j : ℕ) := (slab_fl hτ).2 (by show _ = ((⌊ω.2 k / τ⌋.toNat : ℕ) : ℤ); omega)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, j, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ⟨k, hx, sj⟩⟩, sj⟩
  · intro x hx
    have s0 : (0:ℝ) ∈ slabS τ ((⟨0, hM⟩ : Fin M) : ℕ) := by unfold slabS; simp [hτ]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨0, hM⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr ?_⟩, s0⟩
    obtain ⟨δ, d0, dτ, hd⟩ : ∃ δ, 0 < δ ∧ δ ≤ τ ∧ ∀ s < δ, Nt ω.2 s = 0 := by
      obtain ⟨⟨n, v, η⟩, u⟩ := ω
      cases n with
      | zero => exact ⟨τ, hτ, le_rfl, fun s _ => by unfold Nt; simp⟩
      | succ n => exact ⟨min τ (u 0), lt_min hτ (hu.1 0).1, min_le_left _ _, fun s hs => Nt_lt hu.2 (hs.trans_le (min_le_right _ _))⟩
    refine lt_of_lt_of_le (b := volume (Set.Ioo 0 δ)) (by rw [Real.volume_Ioo]; simpa using d0) (measure_mono fun s hs => ⟨?_, ?_⟩)
    · unfold slabS; exact ⟨by simpa using hs.1.le, by simpa using hs.2.trans_le dτ⟩
    · unfold stt; rw [hd s hs.2]; exact hx
open Classical in
/-- **total weight of the configurations with footprint `Z`**: decay `q` per failed site and time, rate at most `q|F| + c|Z_j|` -/
theorem foot_total {τ : ℝ} (hτ : 0 < τ) {M : ℕ} (hM : 0 < M) {q c : ℝ} (hq : 0 ≤ q) (hc : 0 ≤ c) (hL : Fintype.card Y.Λ ≤ 2^16) (h4 : (Finset.univ.filter fun l : Y.Λ => Y.succ l = true).card = 4) (a : Y.V → ℝ≥0∞)
    (R : ∀ (T : Finset S) (η : S → Option Y.Λ), ∑' v, (if Adm T v η then a v else 0) ≤ er (q * Nf η + c * T.card)) (Z : Finset (S × Fin M)) :
    ∫⁻ ω in {ω : Y.Ω | Valid true ω ∧ foot τ M ω = Z}, (∏ k, a (ω.1.2.1 k)) * er (Real.exp (-(q * Tfail (M*τ) ω))) ∂(Y.ref (M*τ)) ≤ er (2 ^ (16 * Z.card) * Real.exp (c * (τ * Z.card))) := by
  set β : ℝ := M*τ with hβ
  have hb : 0 ≤ β := by positivity
  set z := zs τ Z with hz
  set Ok : Finset (S → Option Y.Λ) := Finset.univ.filter fun η => ∀ x, (η x ≠ none → x ∈ z 0) ∧ ∀ l, η x = some l → Y.succ l = false with hOk
  have sS : ∀ n : ℕ, Simp n β = Sm n 0 β := fun n => rfl
  -- number of initial states
  have cZ : (z 0).card ≤ Z.card := by
    refine (Finset.card_le_card_of_injOn (t := Z.image Prod.fst) id (fun x hx => ?_) fun _ _ _ _ h => h).trans Finset.card_image_le
    obtain ⟨j, h1, -⟩ := (Finset.mem_filter.1 hx).2
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(x, j), h1, rfl⟩)
  have cOk : (Ok.card : ℝ≥0∞) ≤ er (2 ^ (16 * Z.card)) := by
    have fl : (Finset.univ.filter fun l : Y.Λ => Y.succ l = false).card + 4 ≤ 2 ^ 16 := by
      have := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset Y.Λ)) (p := fun l => Y.succ l = true)
      simp only [Bool.not_eq_true] at this; rw [h4, Finset.card_univ] at this; omega
    have h : Ok.card ≤ (2^16) ^ (z 0).card := by
      refine (Finset.card_le_card (t := Fintype.piFinset fun x => if x ∈ z 0 then insert none ((Finset.univ.filter fun l : Y.Λ => Y.succ l = false).image some) else {none}) fun η h => ?_).trans ?_
      · have h := (Finset.mem_filter.1 h).2
        rw [Fintype.mem_piFinset]; intro x
        cases e : η x with
        | none => split_ifs <;> simp
        | some l => rw [if_pos ((h x).1 (by rw [e]; simp))]; exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, (h x).2 l e⟩, rfl⟩)
      · rw [Fintype.card_piFinset]
        calc _ ≤ ∏ x : S, if x ∈ z 0 then 2^16 else 1 := Finset.prod_le_prod' fun x _ => by
              split_ifs
              · refine (Finset.card_insert_le _ _).trans ?_
                have := Finset.card_image_le (s := Finset.univ.filter fun l : Y.Λ => Y.succ l = false) (f := some); omega
              · simp
          _ = _ := by rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    have h' : (Ok.card : ℝ) ≤ 2 ^ (16 * Z.card) := by
      calc (Ok.card : ℝ) ≤ ((2^16) ^ (z 0).card : ℕ) := by exact_mod_cast h
        _ ≤ ((2^16) ^ Z.card : ℕ) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) cZ
        _ = _ := by push_cast; rw [pow_mul]; norm_num
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal h'
  -- the weights as the recursion
  have pt : ∀ ω : Y.Ω, ω.2 ∈ Simp ω.1.1 β → (Valid true ω ∧ foot τ M ω = Z) → (∏ k, a (ω.1.2.1 k)) * er (Real.exp (-(q * Tfail β ω))) = (if ω.1.2.2 ∈ Ok then 1 else 0) * Wr q β a z ω.1.1 ω.1.2.1 0 ω.1.2.2 ω.2 := fun ω hu hV => by
    obtain ⟨s1, s2⟩ := sites_foot hτ hM hu
    rw [hV.2] at s1 s2
    rw [if_pos (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x => ⟨s2 x, hV.1.fail x⟩⟩), one_mul, Wr_eq _ _ _ _ _ hu hb fun k => ⟨fun x hx => ⟨s1 k x hx, hV.1.inp k x hx⟩, fun x hx => hV.1.off k x hx⟩]
    rfl
  have mW : ∀ c' : Y.Disc, Measurable fun u : Fin c'.1 → ℝ => (if c'.2.2 ∈ Ok then 1 else 0) * Wr q β a z c'.1 c'.2.1 0 c'.2.2 u := fun c' =>
    ((Wr_meas (q := q) (β := β) (a := a) (zs_meas τ Z) c'.1 c'.2.1 c'.2.2).comp (measurable_const.prodMk measurable_id : Measurable fun u : Fin c'.1 → ℝ => ((0:ℝ), u))).const_mul _
  calc _ ≤ ∫⁻ ω, (if ω.1.2.2 ∈ Ok then 1 else 0) * Wr q β a z ω.1.1 ω.1.2.1 0 ω.1.2.2 ω.2 ∂(Y.ref β) := by
        rw [← lintegral_indicator (foot_meas' τ M Z)]
        refine lintegral_mono_ae ?_
        filter_upwards [ref_simp Y β] with ω hu
        by_cases h : ω ∈ {ω : Y.Ω | Valid true ω ∧ foot τ M ω = Z}
        · rw [Set.indicator_of_mem h]; exact (pt ω hu h).le
        · rw [Set.indicator_of_notMem h]; exact zero_le _
    _ = ∑' c' : Y.Disc, (if c'.2.2 ∈ Ok then 1 else 0) * ∫⁻ u in Sm c'.1 0 β, Wr q β a z c'.1 c'.2.1 0 c'.2.2 u := by
        unfold Sys.ref; rw [lintegral_sum_measure]
        refine tsum_congr fun c' => ?_
        rw [(FH.PA.emb_mk c' : MeasurableEmbedding (Sigma.mk (β := fun c : Y.Disc => Fin c.1 → ℝ) c')).lintegral_map]
        show ∫⁻ u in Sm c'.1 0 β, (if c'.2.2 ∈ Ok then 1 else 0) * Wr q β a z c'.1 c'.2.1 0 c'.2.2 u = _
        exact lintegral_const_mul' _ _ (by split_ifs; exacts [ENNReal.one_ne_top, ENNReal.zero_ne_top])
    _ = ∑ η ∈ Ok, ∑' n : ℕ, ∑' v : Fin n → Y.V, ∫⁻ u in Sm n 0 β, Wr q β a z n v 0 η u := by
        rw [ENNReal.tsum_sigma', ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine tsum_congr fun n => ?_
        rw [ENNReal.tsum_prod', ENNReal.tsum_comm, tsum_fintype]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun η => η ∈ Ok), Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [Finset.sum_eq_zero (s := Finset.univ.filter fun η => ¬ η ∈ Ok) fun η hη => ?_, add_zero]
        · exact Finset.sum_congr rfl fun η hη => tsum_congr fun v => by dsimp only; rw [if_pos hη, one_mul]
        · refine ENNReal.tsum_eq_zero.2 fun v => ?_
          dsimp only; rw [if_neg (Finset.mem_filter.1 hη).2, zero_mul]
    _ ≤ ∑ η ∈ Ok, er (Et c β z 0) := by
        refine Finset.sum_le_sum fun η _ => ENNReal.tsum_le_of_sum_range_le fun N => ?_
        exact total_le (zs_meas τ Z) hq hc R (fun p hp t h0 h1 => ftc_zs hτ Z hc p hp t h0 h1) N 0 le_rfl hb η
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul' cOk (le_of_eq ?_)
        unfold Et; rw [hz, hβ, card_total hτ Z]
/-! ## Lemma A.8 -/
open FH.A.Num in
/-- **Lemma A.8, (A22)** -/
theorem A_8_of : A_8 := by
  classical
  intro S _ _ Y nbr hO g τ ε hτ e0 e1 hB hA M hM Z hZ
  obtain ⟨⟨hL, h4⟩, gap, sand, c, c', nn, hN⟩ := hB
  set l := Real.log (1/ε) with hl
  have l0 : 0 < l := Real.log_pos (by rw [lt_div_iff₀ e0]; linarith)
  have a0 : (0:ℝ) < α := by unfold α; norm_num
  have el : ∀ s : ℝ, ε ^ s = Real.exp (-(s * l)) := fun s => by
    rw [Real.rpow_def_of_pos e0, hl, one_div, Real.log_inv]; congr 1; ring
  set ex : ℝ := Real.exp (7 * α * l) with hex
  have ex0 : 0 ≤ ex := (Real.exp_pos _).le
  set gt : ℝ := g / ε^2 with hgt
  set q : ℝ := gt / 2 with hq
  set cc : ℝ := Cc2 * ε ^ (1 - 21 * α) with hcc
  have cc0 : 0 ≤ cc := by rw [hcc]; unfold Cc2; positivity
  have ii : 2 ^ 20 * ex * (Dc1 / ε) + 2 ^ 30 * ex ^ 2 * Dc2 ≤ q := by
    have h := hA.ii
    have e1 : ε ^ (-1 - 7 * α) = ex * ε⁻¹ := by rw [show (-1 - 7 * α : ℝ) = -1 + -(7 * α) by ring, Real.rpow_add e0, Real.rpow_neg_one, el, hex, mul_comm]; congr 2; ring
    have e2 : ε ^ (-14 * α) = ex ^ 2 := by rw [el, hex, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e1, e2] at h
    calc _ = 2 ^ 20 * Dc1 * (ex * ε⁻¹) + 2 ^ 30 * Dc2 * ex ^ 2 := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := h
      _ = q := by rw [hq, hgt]; field_simp
  have hDc1 : 0 ≤ Dc1 := by unfold Dc1; norm_num
  have hDc2 : 0 ≤ Dc2 := by unfold Dc2; norm_num
  have q0 : 0 ≤ q := le_trans (by positivity) ii
  have gt0 : 0 ≤ gt := by rw [hq] at q0; linarith
  -- the letters of degree at least three
  have V : ∑' d : ℕ, er (2 ^ (10 * (d + 4)) * ex ^ (d + 3) * (CV ^ (d + 3) * ε ^ (((d + 3 : ℕ) : ℤ) - 2))) ≤ er cc := by
    set r : ℝ := 2 ^ 10 * CV * (ex * ε) with hr
    have r0 : 0 ≤ r := by rw [hr]; unfold CV; positivity
    have r1 : r ≤ 1 / 2 := by
      have := hA.iii
      rwa [show ε ^ (1 - 7 * α) = ex * ε by rw [show (1 - 7 * α : ℝ) = -(7 * α) + 1 by ring, Real.rpow_add e0, Real.rpow_one, el, hex]; congr 2; ring] at this
    have t : ∀ d : ℕ, 2 ^ (10 * (d + 4)) * ex ^ (d + 3) * (CV ^ (d + 3) * ε ^ (((d + 3 : ℕ) : ℤ) - 2)) = 2 ^ 10 * r ^ 3 / ε ^ 2 * r ^ d := fun d => by
      rw [show (((d + 3 : ℕ) : ℤ) - 2) = ((d + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, hr, show (2:ℝ) ^ (10 * (d + 4)) = (2^10)^(d+3) * 2^10 by rw [← pow_mul, ← pow_add]; congr 1]; field_simp; ring
    simp only [t]
    have hs : HasSum (fun d : ℕ => 2 ^ 10 * r ^ 3 / ε ^ 2 * r ^ d) (2 ^ 10 * r ^ 3 / ε ^ 2 * (1 - r)⁻¹) := (hasSum_geometric_of_lt_one r0 (by linarith)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun d => by positivity) hs.summable, hs.tsum_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have i2 : (1 - r)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have e3 : ε ^ (1 - 21 * α) = ex ^ 3 * ε := by rw [show (1 - 21 * α : ℝ) = -(21 * α) + 1 by ring, Real.rpow_add e0, Real.rpow_one, el, hex, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    calc _ ≤ 2 ^ 10 * r ^ 3 / ε ^ 2 * 2 := mul_le_mul_of_nonneg_left i2 (by positivity)
      _ = 2 * 2 ^ 10 * (2 ^ 10 * CV) ^ 3 * (ex ^ 3 * ε) := by rw [hr]; field_simp
      _ ≤ _ := by rw [hcc, e3]; exact mul_le_mul_of_nonneg_right C₂_ok (by positivity)
  have R : ∀ (T : Finset S) (η : S → Option Y.Λ), ∑' v, (if Adm T v η then er (aw Y ex v) else 0) ≤ er (q * Nf η + cc * T.card) := fun T η => by
    refine (rate_le hL h4 (B1 := Dc1 / ε) (B2 := Dc2) (B := fun d => CV ^ d * ε ^ ((d : ℤ) - 2)) ex0 nn (fun d => d + 1) hO.card hO.deg1 (fun i => (hO.conn i).1) sand (fun x I a b => (hN x I a).1 b) (fun x I a b => (hN x I a).2.1 b) (fun x d hd I a b => (hN x I a).2.2 d hd b) T η).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), mul_comm q, mul_comm cc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    refine add_le_add (mul_le_mul_left' ?_ _) (mul_le_mul_left' V _)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; exact ENNReal.ofReal_le_ofReal ii
  have hb : 0 ≤ (M:ℝ) * τ := by positivity
  have tot := foot_total hτ (by omega : 0 < M) q0 cc0 hL h4 (fun v => er (aw Y ex v)) R Z
  have hd : Measurable fun ω : Y.Ω => (dtot ω : ℝ) := disc_meas fun c : Y.Disc => ((∑ k, Y.deg (c.2.1 k).1 : ℕ) : ℝ)
  have mF : Measurable fun ω : Y.Ω => er (Real.exp (α * l * ((Z.card : ℝ) + dtot ω) + gt * Tfail (M*τ) ω / 4)) := by
    have := Tfail_meas (Y := Y) hb; fun_prop
  have mj := (jet_meas (Y := Y) 0 hb).ennreal_ofReal
  -- pointwise
  have pt : ∀ ω : Y.Ω, ω.2 ∈ Simp ω.1.1 (M*τ) → Valid true ω → foot τ M ω = Z →
      er (jet 0 (M*τ) ω) * er (Real.exp (α * l * ((Z.card : ℝ) + dtot ω) + gt * Tfail (M*τ) ω / 4)) ≤ er (Real.exp (-(2 * α * l * Z.card))) * ((∏ k, er (aw Y ex (ω.1.2.1 k))) * er (Real.exp (-(q * Tfail (M*τ) ω)))) := fun ω hu hV hf => by
    have a23 := A23 hτ hu.2 (M := M) hO.card hO.deg1
    rw [hf] at a23
    have gp : gt * Tfail (M*τ) ω ≤ ∫ t in (0:ℝ)..(M*τ), ∑ x, (stt ω t x).elim 0 fun l => Y.en l - 0 * Y.q l := by
      unfold Tfail; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hb ((nf_ii ω.1.2.1 ω.1.2.2 ω.2 (fun η => gt * ((Finset.univ.filter fun x => η x ≠ none).card : ℝ)) _ _)) (nf_ii ω.1.2.1 ω.1.2.2 ω.2 (fun η => ∑ x, (η x).elim 0 fun l => Y.en l - 0 * Y.q l) _ _) fun t _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      cases e : stt ω t x with
      | none => simp
      | some l => have := gap l (stk_fail hV _ x l e); simpa using this
    have pa : 0 ≤ ∏ k, (‖Y.m0 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖ + ‖Y.m1 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖) := by positivity
    have ep : ∏ k, aw Y ex (ω.1.2.1 k) = (∏ k, (‖Y.m0 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖ + ‖Y.m1 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖)) * Real.exp (7 * α * l * dtot ω) := by
      unfold aw; rw [Finset.prod_mul_distrib]; congr 1
      rw [Finset.prod_pow_eq_pow_sum, hex, ← Real.exp_nat_mul]; congr 1; unfold dtot; ring
    rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => by unfold aw; positivity, ← ENNReal.ofReal_mul (jet_nonneg _ _ _), ← ENNReal.ofReal_mul (by rw [ep]; positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ep]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold jet decay
    have ar : ∀ P a b c d e : ℝ, 0 ≤ P → a + b ≤ c + d + e → P * Real.exp a * Real.exp b ≤ Real.exp c * (P * Real.exp d * Real.exp e) := fun P a b c d e hP h => by
      calc _ = P * Real.exp (a + b) := by rw [Real.exp_add]; ring
        _ ≤ P * Real.exp (c + d + e) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h) hP
        _ = _ := by rw [Real.exp_add, Real.exp_add]; ring
    refine ar _ _ _ _ _ _ pa ?_
    have T0 := Tfail_nonneg hb ω
    have hi : 3 * α * l * (Tfail (M*τ) ω / τ) ≤ gt / 4 * Tfail (M*τ) ω := by
      have := mul_le_mul_of_nonneg_right hA.i T0
      calc _ = 3 * α * l / τ * Tfail (M*τ) ω := by ring
        _ ≤ _ := this
        _ = _ := by rw [hgt]; field_simp
    have h3 : 3 * α * l * Z.card ≤ 3 * α * l * (2 * dtot ω + Tfail (M*τ) ω / τ) := mul_le_mul_of_nonneg_left a23 (by positivity)
    rw [hq]; nlinarith
  show ∫⁻ ω, er (Real.exp (α * l * ((Z.card : ℝ) + dtot ω) + gt * Tfail (M*τ) ω / 4)) ∂(nu Y 0 τ M Z) ≤ er (Real.exp (-(α * l * Z.card)))
  unfold nu
  rw [lintegral_withDensity_eq_lintegral_mul _ mj mF]
  calc _ ≤ ∫⁻ ω in {ω : Y.Ω | Valid true ω ∧ foot τ M ω = Z}, er (Real.exp (-(2 * α * l * Z.card))) * ((∏ k, er (aw Y ex (ω.1.2.1 k))) * er (Real.exp (-(q * Tfail (M*τ) ω)))) ∂(Y.ref (M*τ)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem (μ := Y.ref (M*τ)) (foot_meas' τ M Z), ae_restrict_of_ae (ref_simp Y (M*τ))] with ω h1 h2
        exact pt ω h2 h1.1 h1.2
    _ = er (Real.exp (-(2 * α * l * Z.card))) * _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ er (Real.exp (-(2 * α * l * Z.card))) * er (2 ^ (16 * Z.card) * Real.exp (cc * (τ * Z.card))) := mul_le_mul_left' tot _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show (2:ℝ) ^ (16 * Z.card) = Real.exp ((16 * Z.card : ℕ) * Real.log 2) by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)], ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h := mul_le_mul_of_nonneg_right hA.iv (Nat.cast_nonneg (α := ℝ) Z.card)
        rw [hcc]; push_cast; nlinarith
end FH.PC.A8
#print axioms FH.PC.A8.A_8_of
