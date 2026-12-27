/-
FH.PD_Spl: the measure of free events (counting measure in the labels, Lebesgue measure on ordered times) splits at a fixed time: `PM t h = ∫∫ h(l₁ ++ shift l₂)` (`PM_split`), for functions of lists. First step of (b). No axioms, no `sorry`.
-/
import FH.AR_Mass
open MeasureTheory FH.AR
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PD
section app
lemma app_int {p q : ℕ} {F : (Fin (p+q) → ℝ) → ℝ≥0∞} (hF : Measurable F) : ∫⁻ u, F u = ∫⁻ a : Fin p → ℝ, ∫⁻ b : Fin q → ℝ, F (Fin.append a b) := by
  have h1 := volume_measurePreserving_piCongrLeft (fun _ : Fin (p+q) => ℝ) (finSumFinEquiv (m := p) (n := q))
  have h2 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin p ⊕ Fin q => ℝ)
  rw [← h1.lintegral_comp hF]; refine (h2.lintegral_comp (hF.comp h1.measurable)).symm.trans ?_
  rw [Measure.volume_eq_prod]; refine (lintegral_prod _ ((hF.comp h1.measurable).comp h2.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun a => lintegral_congr fun b => ?_
  show F _ = F _
  congr 1; funext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  refine (Equiv.piCongrLeft_apply_apply (fun _ : Fin (p+q) => ℝ) finSumFinEquiv _ j).trans ?_
  cases j with
  | inl j => simp; rfl
  | inr j => simp; rfl
lemma hit_null (n : ℕ) (s : ℝ) : ∀ᵐ u : Fin n → ℝ, ∀ i, u i ≠ s := by
  rw [ae_all_iff]; intro i
  have : (volume : Measure (Fin n → ℝ)) {u | u i = s} = 0 := by
    have := Measure.pi_hyperplane (fun _ : Fin n => (volume : Measure ℝ)) i s; simpa using this
  rw [ae_iff]; simpa using this
lemma lt_cc {p q : ℕ} {i j : Fin p} : (Fin.castAdd q i < Fin.castAdd q j) ↔ i < j := Iff.rfl
lemma lt_nn {p q : ℕ} {i j : Fin q} : (Fin.natAdd p i < Fin.natAdd p j) ↔ i < j := by rw [Fin.lt_def, Fin.lt_def, Fin.coe_natAdd, Fin.coe_natAdd]; omega
lemma lt_nc {p q : ℕ} {i : Fin q} {j : Fin p} : ¬ (Fin.natAdd p i < Fin.castAdd q j) := by rw [Fin.lt_def, Fin.coe_natAdd, Fin.coe_castAdd]; have := j.2; omega
/-- number of times before `s` -/
def nb {n : ℕ} (u : Fin n → ℝ) (s : ℝ) : ℕ := (Finset.univ.filter fun i => u i < s).card
lemma nb_app {p q : ℕ} {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (a : Fin p → ℝ) (b : Fin q → ℝ) (hs : ∀ i, Fin.append a b i ≠ s) :
    (Fin.append a b ∈ Simp (p+q) t ∧ nb (Fin.append a b) s = p) ↔ a ∈ Simp p s ∧ (fun i => -s + b i) ∈ Simp q (t - s) := by
  have ea : ∀ i, Fin.append a b (Fin.castAdd q i) = a i := fun i => Fin.append_left _ _ i
  have eb : ∀ i, Fin.append a b (Fin.natAdd p i) = b i := fun i => Fin.append_right _ _ i
  constructor
  · rintro ⟨⟨h1, h2⟩, hn⟩
    -- the filter is a lower set with p elements
    have key : ∀ i : Fin (p+q), Fin.append a b i < s ↔ (i : ℕ) < p := by
      set U := Fin.append a b with hU
      set A := Finset.univ.filter fun i => U i < s with hA
      have low : ∀ i j, i ≤ j → j ∈ A → i ∈ A := fun i j hij hj => by
        rw [hA, Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, (h2.monotone hij).trans_lt hj.2⟩
      have c1 : ∀ i ∈ A, (i : ℕ) < p := fun i hi => by
        have : (Finset.Iic i) ⊆ A := fun j hj => low j i (Finset.mem_Iic.1 hj) hi
        have := Finset.card_le_card this; rw [Fin.card_Iic] at this
        have hn' : A.card = p := hn; omega
      have c2 : A = Finset.univ.filter fun i : Fin (p+q) => (i : ℕ) < p := by
        refine Finset.eq_of_subset_of_card_le (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, c1 i hi⟩) ?_
        have hn' : A.card = p := hn; rw [hn']
        have : (Finset.univ.filter fun i : Fin (p+q) => (i : ℕ) < p) ⊆ (Finset.univ : Finset (Fin p)).map (Fin.castAddEmb q) := fun i hi => by
          rw [Finset.mem_map]; exact ⟨⟨i, (Finset.mem_filter.1 hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        exact (Finset.card_le_card this).trans (by simp)
      intro i
      have m1 : i ∈ A ↔ U i < s := by rw [hA, Finset.mem_filter]; simp
      rw [← m1, c2, Finset.mem_filter]; simp
    refine ⟨⟨fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩, fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩
    · rw [← ea]; exact (h1 _).1
    · rw [← ea]; exact (key _).2 i.2
    · rw [← ea, ← ea]; exact h2 (lt_cc.2 hij)
    · have := (key (Fin.natAdd p i)).not.2 (by simp); have ne := hs (Fin.natAdd p i); rw [eb] at this ne
      have := lt_of_le_of_ne (not_lt.1 this) (Ne.symm ne); show 0 < -s + b i; linarith
    · have := (h1 (Fin.natAdd p i)).2; rw [eb] at this; show -s + b i < t - s; linarith
    · have : Fin.append a b (Fin.natAdd p i) < Fin.append a b (Fin.natAdd p j) := h2 (lt_nn.2 hij)
      rw [eb, eb] at this; show -s + b i < -s + b j; linarith
  · rintro ⟨⟨a1, a2⟩, b1, b2⟩
    have b1' : ∀ i, s < b i ∧ b i < t := fun i => by have := b1 i; exact ⟨by linarith [this.1], by linarith [this.2]⟩
    refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [ea]; exact ⟨(a1 i).1, (a1 i).2.trans_le hst⟩
      · rw [eb]; exact ⟨h0.trans_lt (b1' i).1, (b1' i).2⟩
    · revert hij; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro hij
      · rw [ea, ea]; exact a2 (lt_cc.1 hij)
      · rw [ea, eb]; exact (a1 i).2.trans (b1' j).1
      · exact absurd hij lt_nc
      · rw [eb, eb]; have := b2 (lt_nn.1 hij); simp only at this; linarith
    · unfold nb
      have : (Finset.univ.filter fun i => Fin.append a b i < s) = (Finset.univ : Finset (Fin p)).map (Fin.castAddEmb q) := by
        ext i; rw [Finset.mem_filter, Finset.mem_map]
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · rw [ea]; exact ⟨fun _ => ⟨i, Finset.mem_univ _, rfl⟩, fun _ => ⟨Finset.mem_univ _, (a1 i).2⟩⟩
        · rw [eb]; refine ⟨fun h => absurd h.2 (not_lt.2 (b1' i).1.le), ?_⟩
          rintro ⟨j, -, hj⟩; have := congrArg Fin.val hj; simp at this; omega
      rw [this]; simp
end app
section PM
variable {Ev : Type} [Fintype Ev]
/-- the list of events -/
abbrev lst {n : ℕ} (u : Fin n → ℝ) (ev : Fin n → Ev) : List (ℝ × Ev) := List.ofFn fun i => (u i, ev i)
/-- integral of a function of lists against the free events in `(0,t)` -/
def PM (t : ℝ) (h : List (ℝ × Ev) → ℝ≥0∞) : ℝ≥0∞ := ∑' n : ℕ, ∑ ev : Fin n → Ev, ∫⁻ u in Simp n t, h (lst u ev)
def sh (s : ℝ) (l : List (ℝ × Ev)) : List (ℝ × Ev) := l.map fun a => (s + a.1, a.2)
def LM (h : List (ℝ × Ev) → ℝ≥0∞) : Prop := ∀ (n : ℕ) (ev : Fin n → Ev), Measurable fun u : Fin n → ℝ => h (lst u ev)
omit [Fintype Ev] in
lemma lst_app {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) (e : Fin p → Ev) (e' : Fin q → Ev) : lst (Fin.append a b) (Fin.append e e') = lst a e ++ lst b e' := by
  unfold lst; rw [← List.ofFn_fin_append]; congr 1; funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
omit [Fintype Ev] in
lemma lst_sh {q : ℕ} (s : ℝ) (b : Fin q → ℝ) (e : Fin q → Ev) : lst (fun i => s + b i) e = sh s (lst b e) := by
  unfold lst sh; rw [List.map_ofFn]; rfl
lemma nb_meas {n : ℕ} (s : ℝ) (p : ℕ) : MeasurableSet {u : Fin n → ℝ | nb u s = p} := by
  have : (fun u : Fin n → ℝ => nb u s) = fun u => ∑ i, Set.indicator {u : Fin n → ℝ | u i < s} (fun _ => 1) u := by
    funext u; unfold nb; rw [Finset.card_filter]; rfl
  have m : Measurable fun u : Fin n → ℝ => nb u s := by
    rw [this]; exact Finset.measurable_sum _ fun i _ => measurable_const.indicator (measurableSet_lt (measurable_pi_apply i) measurable_const)
  exact m (measurableSet_singleton p)
lemma LM_el {K : Type} (o : Option K) {h : K → List (ℝ × Ev) → ℝ≥0∞} (hh : ∀ γ, LM (h γ)) : LM fun l => o.elim 0 fun γ => h γ l := by
  cases o with
  | none => exact fun n ev => measurable_const
  | some γ => exact hh γ
lemma PM_el {K : Type} (T : ℝ) (o : Option K) (h : K → List (ℝ × Ev) → ℝ≥0∞) : PM T (fun l => o.elim 0 fun γ => h γ l) = o.elim 0 fun γ => PM T (h γ) := by
  cases o with
  | none => show PM T (fun _ => 0) = 0; unfold PM; simp
  | some γ => rfl
/-- **splitting of the free events at the time `s`** -/
theorem PM_split {h : List (ℝ × Ev) → ℝ≥0∞} (hm : LM h) {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) : PM t h = PM s fun l₁ => PM (t - s) fun l₂ => h (l₁ ++ sh s l₂) := by
  classical
  -- the piece with p events before s and q after
  let T : ℕ → ℕ → ℝ≥0∞ := fun p q => ∑ e : Fin p → Ev, ∑ e' : Fin q → Ev, ∫⁻ a in Simp p s, ∫⁻ b in Simp q (t - s), h (lst a e ++ sh s (lst b e'))
  have R : (PM s fun l₁ => PM (t - s) fun l₂ => h (l₁ ++ sh s l₂)) = ∑' p, ∑' q, T p q := by
    have mb : ∀ p q (e : Fin p → Ev) (e' : Fin q → Ev), Measurable fun z : (Fin p → ℝ) × (Fin q → ℝ) => h (lst z.1 e ++ sh s (lst z.2 e')) := fun p q e e' => by
      have : (fun z : (Fin p → ℝ) × (Fin q → ℝ) => h (lst z.1 e ++ sh s (lst z.2 e'))) = fun z => h (lst (Fin.append z.1 (fun i => s + z.2 i)) (Fin.append e e')) := by
        funext z; rw [lst_app, lst_sh]
      rw [this]; refine (hm _ _).comp (measurable_pi_lambda _ fun i => ?_)
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_left]; fun_prop
      · simp only [Fin.append_right]; fun_prop
    unfold PM; refine tsum_congr fun p => ?_
    have : ∀ e : Fin p → Ev, (∫⁻ a in Simp p s, ∑' q, ∑ e' : Fin q → Ev, ∫⁻ b in Simp q (t - s), h (lst a e ++ sh s (lst b e'))) = ∑' q, ∑ e' : Fin q → Ev, ∫⁻ a in Simp p s, ∫⁻ b in Simp q (t - s), h (lst a e ++ sh s (lst b e')) := fun e => by
      have m : ∀ q (e' : Fin q → Ev), Measurable fun a => ∫⁻ b in Simp q (t - s), h (lst a e ++ sh s (lst b e')) := fun q e' => (mb p q e e').lintegral_prod_right'
      rw [lintegral_tsum fun q => (Finset.measurable_sum _ fun e' _ => m q e').aemeasurable]
      exact tsum_congr fun q => lintegral_finset_sum _ fun e' _ => m q e'
    simp only [this]; rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  have key : ∀ p q, (∑ ev : Fin (p+q) → Ev, ∫⁻ u, Set.indicator (Simp (p+q) t ∩ {u | nb u s = p}) (fun u => h (lst u ev)) u) = T p q := fun p q => by
    rw [← (Fin.appendEquiv p q).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
    show (∫⁻ u, Set.indicator _ (fun u => h (lst u (Fin.append e e'))) u) = _
    have mm := (hm _ (Fin.append e e')).indicator ((simp_meas (p+q) t).inter (nb_meas s p))
    rw [app_int mm, ← lintegral_indicator (simp_meas _ _)]
    have ae1 : ∀ᵐ a : Fin p → ℝ, ∀ i, a i ≠ s := hit_null p s
    refine lintegral_congr_ae (ae1.mono fun a ha => ?_)
    dsimp only
    rw [← lintegral_add_left_eq_self _ (fun _ : Fin q => s)]
    have ae2 : ∀ᵐ b : Fin q → ℝ, ∀ i, b i ≠ 0 := hit_null q 0
    have : (∫⁻ b : Fin q → ℝ, Set.indicator (Simp (p+q) t ∩ {u | nb u s = p}) (fun u => h (lst u (Fin.append e e'))) (Fin.append a ((fun _ => s) + b))) =
        ∫⁻ b : Fin q → ℝ, Set.indicator (Simp p s) (fun a => Set.indicator (Simp q (t - s)) (fun b => h (lst a e ++ sh s (lst b e'))) b) a := by
      refine lintegral_congr_ae (ae2.mono fun b hb => ?_)
      dsimp only
      have hs : ∀ i, Fin.append a ((fun _ => s) + b) i ≠ s := fun i => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · rw [Fin.append_left]; exact ha i
        · rw [Fin.append_right]; intro k; exact hb i (by simpa using k)
      have N := nb_app h0 hst a ((fun _ => s) + b) hs
      have e2 : (fun i => -s + ((fun _ : Fin q => s) + b) i) = b := by funext i; simp
      rw [e2] at N
      have N' : Fin.append a ((fun _ => s) + b) ∈ Simp (p+q) t ∩ {u | nb u s = p} ↔ a ∈ Simp p s ∧ b ∈ Simp q (t - s) := N
      by_cases A : a ∈ Simp p s <;> by_cases B : b ∈ Simp q (t - s)
      · rw [Set.indicator_of_mem (N'.2 ⟨A, B⟩), Set.indicator_of_mem A, Set.indicator_of_mem B, lst_app]; congr 2; exact lst_sh s b e'
      · rw [Set.indicator_of_notMem fun k => B (N'.1 k).2, Set.indicator_of_mem A, Set.indicator_of_notMem B]
      · rw [Set.indicator_of_notMem fun k => A (N'.1 k).1, Set.indicator_of_notMem A]
      · rw [Set.indicator_of_notMem fun k => A (N'.1 k).1, Set.indicator_of_notMem A]
    rw [this]
    by_cases A : a ∈ Simp p s
    · simp only [Set.indicator_of_mem A]; rw [lintegral_indicator (simp_meas _ _)]
    · simp only [Set.indicator_of_notMem A, lintegral_zero]
  rw [R]
  have E : (∑' p, ∑' q, T p q) = ∑' n, ∑ x ∈ Finset.antidiagonal n, T x.1 x.2 := by
    rw [← ENNReal.tsum_prod (f := T), ← Finset.sigmaAntidiagonalEquivProd.tsum_eq, ENNReal.tsum_sigma']
    refine tsum_congr fun n => ?_
    rw [tsum_fintype, ← Finset.sum_coe_sort (Finset.antidiagonal n) (fun x => T x.1 x.2)]; rfl
  rw [E]; unfold PM; refine tsum_congr fun n => ?_
  have dec : ∀ ev : Fin n → Ev, (∫⁻ u in Simp n t, h (lst u ev)) = ∑ x ∈ Finset.antidiagonal n, ∫⁻ u, Set.indicator (Simp n t ∩ {u | nb u s = x.1}) (fun u => h (lst u ev)) u := fun ev => by
    rw [← lintegral_indicator (simp_meas _ _), ← lintegral_finset_sum _ fun x _ => (hm n ev).indicator ((simp_meas n t).inter (nb_meas s x.1))]
    refine lintegral_congr fun u => ?_
    have le : nb u s ≤ n := (Finset.card_le_univ _).trans (by simp)
    rw [Finset.sum_eq_single (nb u s, n - nb u s)]
    · by_cases A : u ∈ Simp n t
      · rw [Set.indicator_of_mem A, Set.indicator_of_mem (show u ∈ Simp n t ∩ {u' | nb u' s = (nb u s, n - nb u s).1} from ⟨A, rfl⟩)]
      · rw [Set.indicator_of_notMem A, Set.indicator_of_notMem fun k => A k.1]
    · intro x hx ne; refine Set.indicator_of_notMem (fun k => ne ?_) _
      have := Finset.mem_antidiagonal.1 hx; have k2 : nb u s = x.1 := k.2
      exact Prod.ext k2.symm (by show x.2 = n - nb u s; omega)
    · intro q; exact absurd (Finset.mem_antidiagonal.2 (by show nb u s + (n - nb u s) = n; omega)) q
  simp only [dec]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨p, q⟩ := x
  obtain rfl := Finset.mem_antidiagonal.1 hx
  exact key p q
end PM
end FH.PD
#print axioms FH.PD.PM_split
