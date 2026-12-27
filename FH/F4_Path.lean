/-
FH.F4_Path: sums over histories against a comparison family. `path_le`: the sum over all numbers, labels and ordered times of free events, with prescribed actions in between, is at most `E` for every family
`E` that satisfies the two integral inequalities `Cmp` (first event free, or first event prescribed). Only upper bounds of integrals are used, so no measurability is needed. No axioms, no `sorry`.
-/
import FH.HX_WV
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.F4
open FH FH.HX.Sh FH.HX.Cu
local notation "er" => ENNReal.ofReal
/-- sorted in the times -/
abbrev So (l : List Timed) : Prop := l.Pairwise fun a b => a.t ≤ b.t
open Classical in
/-- merge of two sorted lists, the first one first at equal times -/
def mg : List Timed → List Timed → List Timed
  | [], F => F
  | p :: π, [] => p :: π
  | p :: π, y :: F => if p.t ≤ y.t then p :: mg π (y :: F) else y :: mg (p :: π) F
termination_by π F => π.length + F.length
theorem mg_nil (F) : mg [] F = F := by rw [mg]
theorem mg_nil' (π) : mg π [] = π := by cases π <;> rw [mg]
theorem mg_le {p y : Timed} (h : p.t ≤ y.t) (π F) : mg (p :: π) (y :: F) = p :: mg π (y :: F) := by rw [mg, if_pos h]
theorem mg_gt {p y : Timed} (h : y.t < p.t) (π F) : mg (p :: π) (y :: F) = y :: mg (p :: π) F := by rw [mg, if_neg (not_le.2 h)]
theorem mg_mem {a : Timed} : ∀ {π F : List Timed}, a ∈ mg π F ↔ a ∈ π ∨ a ∈ F
  | [], F => by rw [mg_nil]; simp
  | p :: π, [] => by rw [mg_nil']; simp
  | p :: π, y :: F => by
    by_cases h : p.t ≤ y.t
    · rw [mg_le h, List.mem_cons, mg_mem (π := π) (F := y :: F)]; simp only [List.mem_cons]; tauto
    · rw [mg_gt (not_le.1 h), List.mem_cons, mg_mem (π := p :: π) (F := F)]; simp only [List.mem_cons]; tauto
termination_by π F => π.length + F.length
theorem mg_so : ∀ {π F : List Timed}, So π → So F → So (mg π F)
  | [], F, _, h => by rwa [mg_nil]
  | p :: π, [], h, _ => by rwa [mg_nil']
  | p :: π, y :: F, h1, h2 => by
    have a := List.pairwise_cons.1 h1; have b := List.pairwise_cons.1 h2
    by_cases h : p.t ≤ y.t
    · rw [mg_le h]; refine List.pairwise_cons.2 ⟨fun q hq => ?_, mg_so a.2 h2⟩
      rcases mg_mem.1 hq with hq | hq
      · exact a.1 q hq
      · rcases List.mem_cons.1 hq with rfl | hq; exacts [h, h.trans (b.1 q hq)]
    · have h := not_le.1 h
      rw [mg_gt h]; refine List.pairwise_cons.2 ⟨fun q hq => ?_, mg_so h1 b.2⟩
      rcases mg_mem.1 hq with hq | hq
      · rcases List.mem_cons.1 hq with rfl | hq; exacts [h.le, h.le.trans (a.1 q hq)]
      · exact b.1 q hq
termination_by π F => π.length + F.length
theorem fib_none {t : ℝ} {l : List Timed} (h : ∀ a ∈ l, t < a.t) : fib t l = [] := by
  unfold fib; rw [List.filter_eq_nil_iff]; intro a ha; have := h a ha; simp only [decide_eq_true_eq]; exact this.ne'
theorem fc (t : ℝ) (a : Timed) (l) : fib t (a :: l) = (if a.t = t then [a] else []) ++ fib t l := by
  unfold fib; rw [List.filter_cons]; by_cases h : a.t = t <;> simp [h]
theorem fib_mg (t : ℝ) : ∀ {π F : List Timed}, So π → fib t (mg π F) = fib t π ++ fib t F
  | [], F, _ => by rw [mg_nil]; simp [fib]
  | p :: π, [], _ => by rw [mg_nil']; simp [fib]
  | p :: π, y :: F, h1 => by
    have a := List.pairwise_cons.1 h1
    by_cases h : p.t ≤ y.t
    · rw [mg_le h, fc, fc t p π, fib_mg t a.2, List.append_assoc]
    · have h := not_le.1 h
      rw [mg_gt h, fc, fib_mg t h1, fc t y F]
      by_cases e : y.t = t
      · rw [fib_none (l := p :: π) fun q hq => ?_]; · simp
        rcases List.mem_cons.1 hq with rfl | hq
        · rw [← e]; exact h
        · rw [← e]; exact h.trans_le (a.1 q hq)
      · simp [e]
termination_by π F => π.length + F.length
theorem chron_mg {pres F : List Timed} (hF : So F) : chron (pres ++ F) = mg (chron pres) F :=
  fib_ext (R4.chron_le _) (mg_so (R4.chron_le _) hF) fun t => by rw [fib_chron, fib_append, fib_mg t (R4.chron_le _), fib_chron]

/-! ## The weight of a list, read from the left -/
/-- `f` after the units `us`, zero if a letter does not match -/
def stp (f : Word → ℝ≥0∞) (us : List Unit1) (w : Word) : ℝ≥0∞ := match runUnits us w with | some u => f u | none => 0
theorem stp_mono {f g : Word → ℝ≥0∞} (h : ∀ u, f u ≤ g u) (us w) : stp f us w ≤ stp g us w := by unfold stp; split; exacts [h _, le_rfl]
theorem stp_sum {ι : Type} (s : Finset ι) (f : ι → Word → ℝ≥0∞) (us w) : ∑ i ∈ s, stp (f i) us w = stp (fun u => ∑ i ∈ s, f i u) us w := by unfold stp; split <;> simp
variable (v : Word → ℝ) (R : Finset Site) (w' : Word) (b : ℝ)
/-- weight of the list `l` from time `a` to `b`: rate `v` along the path, end word `w'` on `R` -/
def Gw : ℝ → List Timed → Word → ℝ≥0∞
  | a, [], w => er (Real.exp (v w * (b - a))) * ind (∀ x ∈ R, w x = w' x)
  | a, y :: l, w => er (Real.exp (v w * (y.t - a))) * stp (Gw y.t l) y.us w
theorem run_pre {t : ℝ} : ∀ {l : List Timed}, So l → ∀ {w u : Word}, run l w = some u → ∃ u', run (l.filter fun a => decide (a.t ≤ t)) w = some u'
  | [], _, w, u, _ => ⟨w, rfl⟩
  | y :: l, h, w, u, hr => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    by_cases hy : y.t ≤ t
    · rw [List.filter_cons, if_pos (by simpa using hy)]
      simp only [run] at hr ⊢
      cases e : runUnits y.us w with
      | none => rw [e] at hr; simp at hr
      | some w1 => rw [e] at hr; exact run_pre h2 hr
    · rw [List.filter_eq_nil_iff.2]; · exact ⟨w, rfl⟩
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · simpa using hy
      · have := h1 a ha; simp only [decide_eq_true_eq]; linarith
/-- **occupation along a sorted list** -/
theorem occ_Gw (c : ℝ) : ∀ (l : List Timed), So l → ∀ (a : ℝ), (∀ y ∈ l, a ≤ y.t ∧ y.t ≤ b) → a ≤ b → ∀ (w u : Word), run l w = some u → (∀ x ∈ R, u x = w' x) →
    IntervalIntegrable (fun t => (count R (wordAt w l t) : ℝ)) volume a b ∧ er (Real.exp (c * ∫ t in a..b, (count R (wordAt w l t) : ℝ))) = Gw (fun w => c * count R w) R w' b a l w
  | [], _, a, _, hab, w, u, hr, hu => by
    have e : ∀ t, wordAt w [] t = w := fun t => by unfold wordAt; rw [List.filter_nil, chron_id List.Pairwise.nil]; rfl
    simp only [e]
    refine ⟨intervalIntegrable_const, ?_⟩
    have : w = u := by simpa [run] using hr
    subst this
    rw [Gw, ind_t hu, mul_one, intervalIntegral.integral_const, smul_eq_mul]; congr 2; ring
  | y :: l, h, a, hl, hab, w, u, hr, hu => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    obtain ⟨y1, y2⟩ := hl y List.mem_cons_self
    simp only [run] at hr
    cases e : runUnits y.us w with
    | none => rw [e] at hr; simp at hr
    | some w1 =>
      rw [e] at hr
      have hr : run l w1 = some u := hr
      obtain ⟨i1, i2⟩ := occ_Gw c l h2 y.t (fun z hz => ⟨h1 z hz, (hl z (List.mem_cons_of_mem _ hz)).2⟩) y2 w1 u hr hu
      have f1 : ∀ t, t < y.t → wordAt w (y :: l) t = w := fun t ht => by
        unfold wordAt
        rw [List.filter_eq_nil_iff.2, chron_id List.Pairwise.nil]; · rfl
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · simpa using ht
        · have := h1 z hz; simp only [decide_eq_true_eq]; linarith
      have f2 : ∀ t, y.t ≤ t → wordAt w (y :: l) t = wordAt w1 l t := fun t ht => by
        unfold wordAt
        have so : ∀ {l : List Timed}, So l → chron (l.filter fun a => decide (a.t ≤ t)) = l.filter fun a => decide (a.t ≤ t) := fun h => chron_id (h.filter _)
        rw [so h, so h2, List.filter_cons, if_pos (by simpa using ht)]
        obtain ⟨u', hu'⟩ := run_pre (t := t) h2 hr
        simp only [run, e, Option.bind_some, hu', Option.getD_some]
      have ne : ∀ᵐ t : ℝ, t ≠ y.t := by rw [ae_iff]; simp
      have g1 : ∀ᵐ t : ℝ, t ∈ Set.uIoc a y.t → (count R w : ℝ) = (count R (wordAt w (y :: l) t) : ℝ) := ne.mono fun t ht hm => by
        rw [Set.uIoc_of_le y1] at hm; rw [f1 t (lt_of_le_of_ne hm.2 ht)]
      have g2 : ∀ t ∈ Set.uIoc y.t b, (count R (wordAt w1 l t) : ℝ) = (count R (wordAt w (y :: l) t) : ℝ) := fun t hm => by
        rw [Set.uIoc_of_le y2] at hm; rw [f2 t hm.1.le]
      have j1 : IntervalIntegrable (fun t => (count R (wordAt w (y :: l) t) : ℝ)) volume a y.t :=
        (intervalIntegrable_const (c := (count R w : ℝ))).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 g1)
      have j2 : IntervalIntegrable (fun t => (count R (wordAt w (y :: l) t) : ℝ)) volume y.t b := i1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall g2))
      refine ⟨j1.trans j2, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals j1 j2, ← intervalIntegral.integral_congr_ae g1, ← intervalIntegral.integral_congr_ae (Eventually.of_forall g2), intervalIntegral.integral_const, smul_eq_mul, mul_add,
        Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, i2, Gw]
      unfold stp; rw [e]; congr 3; ring

/-! ## Comparison -/
variable (κ : FreeEvent → ℝ≥0∞)
/-- the two integral inequalities. `good`: what is known about the prescribed actions -/
structure Cmp (good : Timed → Prop) (E : List Timed → ℝ → Word → ℝ≥0∞) : Prop where
  nil : ∀ a w, a ≤ b → er (Real.exp (v w * (b - a))) * ind (∀ x ∈ R, w x = w' x) + ∫⁻ s in Set.Ioo a b, er (Real.exp (v w * (s - a))) * ∑' e, κ e * stp (E [] s) e.units w ≤ E [] a w
  cons : ∀ p π a w, So (p :: π) → (∀ q ∈ p :: π, good q ∧ a ≤ q.t ∧ q.t ≤ b) →
    er (Real.exp (v w * (p.t - a))) * stp (E π p.t) p.us w + ∫⁻ s in Set.Ioo a p.t, er (Real.exp (v w * (s - a))) * ∑' e, κ e * stp (E (p :: π) s) e.units w ≤ E (p :: π) a w
def tl {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : List Timed := List.ofFn fun i => ⟨ts i, (ev i).units, (ev i).isPin⟩
theorem tl_cons {n : ℕ} (s : ℝ) (r : Fin n → ℝ) (e : FreeEvent) (ev : Fin n → FreeEvent) : tl (Fin.cons s r : Fin (n + 1) → ℝ) (Fin.cons e ev : Fin (n + 1) → FreeEvent) = ⟨s, e.units, e.isPin⟩ :: tl r ev := by
  unfold tl; rw [List.ofFn_succ]; simp
/-- the sum over histories with `n` free events -/
def Tn (n : ℕ) (π : List Timed) (a : ℝ) (w : Word) : ℝ≥0∞ := ∑' ev : Fin n → FreeEvent, ∫⁻ ts in Sx a b n, (∏ i, κ (ev i)) * Gw v R w' b a (mg π (tl ts ev)) w
theorem tsum_lint {ι X : Type} [MeasurableSpace X] (μ : Measure X) (f : ι → X → ℝ≥0∞) : ∑' i, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑' i, f i x ∂μ := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => le_trans ?_ (lintegral_mono fun x => ENNReal.sum_le_tsum s)
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (add_le_add_left ih _).trans (le_lintegral_add _ _)
theorem cons_le {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) : ∫⁻ ts, f ts ≤ ∫⁻ x, ∫⁻ r : Fin n → ℝ, f (Fin.cons x r) := by
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  rw [← mp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _), Measure.volume_eq_prod]
  refine (lintegral_prod_le (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Fin n → ℝ))) (fun z => f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm z))).trans (le_of_eq ?_)
  refine lintegral_congr fun x => lintegral_congr fun r => congrArg f ?_
  exact Fin.insertNth_zero (α := fun _ : Fin (n + 1) => ℝ) x r
variable {v R w' b κ}
/-- first event free, in `(a,c)` -/
theorem first_free (hκ : ∀ e, κ e ≠ ⊤) {n : ℕ} {π : List Timed} {a c : ℝ} (hc : c ≤ b) (hπ : ∀ (y : Timed) F, y.t < c → mg π (y :: F) = y :: mg π F) (w : Word) :
    ∑' ev : Fin (n + 1) → FreeEvent, ∫⁻ ts in Sx a b (n + 1) ∩ {ts | ts 0 < c}, (∏ i, κ (ev i)) * Gw v R w' b a (mg π (tl ts ev)) w ≤
      ∫⁻ s in Set.Ioo a c, er (Real.exp (v w * (s - a))) * ∑' e, κ e * stp (Tn v R w' b κ n π s) e.units w := by
  have mS : MeasurableSet (Sx a b (n + 1) ∩ {ts | ts 0 < c}) := (Sx_meas _ _ _).inter (measurableSet_lt (measurable_pi_apply 0) measurable_const)
  have key : ∀ (e : FreeEvent) (ev : Fin n → FreeEvent), ∫⁻ ts in Sx a b (n + 1) ∩ {ts | ts 0 < c}, (∏ i, κ ((Fin.cons e ev : Fin (n + 1) → FreeEvent) i)) * Gw v R w' b a (mg π (tl ts (Fin.cons e ev : Fin (n + 1) → FreeEvent))) w ≤
      ∫⁻ s in Set.Ioo a c, er (Real.exp (v w * (s - a))) * (κ e * stp (fun u => ∫⁻ r in Sx s b n, (∏ i, κ (ev i)) * Gw v R w' b s (mg π (tl r ev)) u) e.units w) := fun e ev => by
    rw [← lintegral_indicator mS, ← lintegral_indicator measurableSet_Ioo]
    refine (cons_le _).trans (lintegral_mono fun s => ?_)
    by_cases hs : s ∈ Set.Ioo a c
    · rw [Set.indicator_of_mem hs]
      unfold stp
      cases h : runUnits e.units w with
      | none =>
        simp only [mul_zero, nonpos_iff_eq_zero]
        refine (lintegral_congr fun r => ?_).trans lintegral_zero
        rw [Set.indicator_apply_eq_zero]; intro _
        rw [tl_cons, hπ _ _ hs.2, Gw]; unfold stp; simp only [h, mul_zero]
      | some u =>
        dsimp only
        rw [← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hκ e)), ← lintegral_indicator (Sx_meas _ _ _)]
        refine lintegral_mono fun r => ?_
        by_cases hr : (Fin.cons s r : Fin (n + 1) → ℝ) ∈ Sx a b (n + 1) ∩ {ts | ts 0 < c}
        · have hr' : r ∈ Sx s b n := ⟨fun i j hij => by have := hr.1.1 (Fin.succ_lt_succ_iff.2 hij); simpa using this, fun i => ⟨by have := hr.1.1 (Fin.succ_pos i); simpa using this, by have := (hr.1.2 i.succ).2; simpa using this⟩⟩
          rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr', tl_cons, hπ _ _ hs.2, Gw, Fin.prod_univ_succ]
          unfold stp; simp only [h, Fin.cons_zero, Fin.cons_succ]
          exact le_of_eq (by ring)
        · rw [Set.indicator_of_notMem hr]; exact zero_le _
    · rw [Set.indicator_of_notMem hs, nonpos_iff_eq_zero]
      refine (lintegral_congr fun r => ?_).trans lintegral_zero
      rw [Set.indicator_apply_eq_zero]; intro h
      exact absurd ⟨by simpa using (h.1.2 0).1, by simpa using h.2⟩ hs
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => FreeEvent).tsum_eq, ENNReal.tsum_prod']
  refine (ENNReal.tsum_le_tsum fun e => ENNReal.tsum_le_tsum fun ev => key e ev).trans ?_
  refine (ENNReal.tsum_le_tsum fun e => tsum_lint _ _).trans ((tsum_lint _ _).trans (lintegral_mono fun s => le_of_eq ?_))
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun e => ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]; congr 2
  unfold stp; cases runUnits e.units w with
  | none => simp
  | some u => rfl
/-- first event prescribed -/
theorem first_pres (hκ : ∀ e, κ e ≠ ⊤) (n : ℕ) {p : Timed} {π : List Timed} {a : ℝ} (w : Word) :
    ∑' ev : Fin n → FreeEvent, ∫⁻ ts in Sx a b n ∩ {ts | ∀ i, p.t < ts i}, (∏ i, κ (ev i)) * Gw v R w' b a (mg (p :: π) (tl ts ev)) w ≤ er (Real.exp (v w * (p.t - a))) * stp (Tn v R w' b κ n π p.t) p.us w := by
  have h : ∀ (ts : Fin n → ℝ) ev, (∀ i, p.t < ts i) → mg (p :: π) (tl ts ev) = p :: mg π (tl ts ev) := fun ts ev h => by
    cases n with
    | zero => simp [tl, mg_nil']
    | succ n => unfold tl; rw [List.ofFn_succ, mg_le (h 0).le]
  have mS : MeasurableSet (Sx a b n ∩ {ts | ∀ i, p.t < ts i}) := (Sx_meas _ _ _).inter (by
    rw [show {ts : Fin n → ℝ | ∀ i, p.t < ts i} = ⋂ i, {ts | p.t < ts i} by ext; simp]; exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i))
  have e : ∀ ev : Fin n → FreeEvent, ∫⁻ ts in Sx a b n ∩ {ts | ∀ i, p.t < ts i}, (∏ i, κ (ev i)) * Gw v R w' b a (mg (p :: π) (tl ts ev)) w ≤
      er (Real.exp (v w * (p.t - a))) * stp (fun u => ∫⁻ ts in Sx p.t b n, (∏ i, κ (ev i)) * Gw v R w' b p.t (mg π (tl ts ev)) u) p.us w := fun ev => by
    unfold stp
    cases hu : runUnits p.us w with
    | none =>
      simp only [mul_zero, nonpos_iff_eq_zero]
      refine (setLIntegral_congr_fun mS fun ts hts => ?_).trans (lintegral_zero)
      dsimp only; rw [h ts ev hts.2, Gw]; unfold stp; simp only [hu, mul_zero]
    | some u =>
      dsimp only
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine le_trans (le_of_eq (setLIntegral_congr_fun mS fun ts hts => ?_)) (lintegral_mono_set (s := Sx a b n ∩ {ts | ∀ i, p.t < ts i}) (t := Sx p.t b n) fun ts hts => ⟨hts.1.1, fun i => ⟨hts.2 i, (hts.1.2 i).2⟩⟩)
      dsimp only; rw [h ts ev hts.2, Gw]; unfold stp; simp only [hu]; ring
  refine (ENNReal.tsum_le_tsum e).trans (le_of_eq ?_)
  rw [ENNReal.tsum_mul_left]; congr 1
  unfold stp; cases runUnits p.us w with
  | none => simp
  | some u => rfl
/-- **comparison for all numbers of free events** -/
theorem path_le (hκ : ∀ e, κ e ≠ ⊤) {good : Timed → Prop} {E : List Timed → ℝ → Word → ℝ≥0∞} (hE : Cmp v R w' b κ good E) : ∀ (N : ℕ) (π : List Timed), So π → ∀ (a : ℝ) (w : Word), a ≤ b → (∀ q ∈ π, good q ∧ a ≤ q.t ∧ q.t ≤ b) →
    ∑ n ∈ Finset.range N, Tn v R w' b κ n π a w ≤ E π a w := by
  intro N
  induction N with
  | zero => intro π _ a w _ _; simp
  | succ N ihN =>
    -- the integral over the first free event
    have int : ∀ (π : List Timed) (a c : ℝ) (w : Word), So π → c ≤ b → (∀ q ∈ π, good q ∧ c ≤ q.t ∧ q.t ≤ b) →
        ∑ n ∈ Finset.range N, ∫⁻ s in Set.Ioo a c, er (Real.exp (v w * (s - a))) * ∑' e, κ e * stp (Tn v R w' b κ n π s) e.units w ≤ ∫⁻ s in Set.Ioo a c, er (Real.exp (v w * (s - a))) * ∑' e, κ e * stp (E π s) e.units w := by
      intro π a c w so hc hg
      rw [← Finset.tsum_subtype]
      refine (tsum_lint _ _).trans (setLIntegral_mono' measurableSet_Ioo fun s hs => ?_)
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
      refine mul_le_mul_left' (ENNReal.tsum_le_tsum fun e => ?_) _
      rw [ENNReal.tsum_mul_left]
      refine mul_le_mul_left' ?_ _
      rw [Finset.tsum_subtype (Finset.range N) fun n => stp (Tn v R w' b κ n π s) e.units w, stp_sum]
      exact stp_mono (fun u => ihN π so s u (hs.2.le.trans hc) fun q hq => ⟨(hg q hq).1, hs.2.le.trans (hg q hq).2.1, (hg q hq).2.2⟩) _ _
    intro π
    induction π with
    | nil =>
      intro _ a w hab _
      refine le_trans ?_ (hE.nil a w hab)
      rw [Finset.sum_range_succ', add_comm]
      refine add_le_add ?_ (le_trans (Finset.sum_le_sum fun n _ => ?_) (int [] a b w List.Pairwise.nil le_rfl (by simp)))
      · unfold Tn
        rw [tsum_eq_single (Fin.elim0 : Fin 0 → FreeEvent) fun A h => absurd (Subsingleton.elim _ _) h]
        refine (setLIntegral_le_lintegral _ _).trans ?_
        have : ∀ ts : Fin 0 → ℝ, mg [] (tl ts (Fin.elim0 : Fin 0 → FreeEvent)) = [] := fun ts => by simp [tl, mg_nil]
        simp only [this, lintegral_const, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
        rw [volume_pi, Measure.pi_of_empty]; simp only [measure_univ, mul_one]; exact le_of_eq rfl
      · refine le_trans (le_of_eq ?_) (first_free (a := a) hκ (le_refl b) (fun y F _ => by rw [mg_nil, mg_nil]) w)
        unfold Tn
        refine tsum_congr fun ev => ?_
        rw [Set.inter_eq_self_of_subset_left fun ts hts => (hts.2 0).2]
    | cons p π ihπ =>
      intro so a w hab hg
      obtain ⟨so1, so2⟩ := List.pairwise_cons.1 so
      obtain ⟨g1, g2, g3⟩ := hg p List.mem_cons_self
      have hg' : ∀ q ∈ π, good q ∧ p.t ≤ q.t ∧ q.t ≤ b := fun q hq => ⟨(hg q (List.mem_cons_of_mem _ hq)).1, so1 q hq, (hg q (List.mem_cons_of_mem _ hq)).2.2⟩
      refine le_trans ?_ (hE.cons p π a w so hg)
      have t0 : Tn v R w' b κ 0 (p :: π) a w ≤ er (Real.exp (v w * (p.t - a))) * stp (Tn v R w' b κ 0 π p.t) p.us w := by
        refine le_trans (le_of_eq ?_) (first_pres (a := a) hκ 0 w)
        unfold Tn; refine tsum_congr fun ev => ?_
        rw [Set.inter_eq_self_of_subset_left (show Sx a b 0 ⊆ {ts | ∀ i, p.t < ts i} from fun ts _ i => Fin.elim0 i)]
      have t1 : ∀ n, Tn v R w' b κ (n + 1) (p :: π) a w ≤ er (Real.exp (v w * (p.t - a))) * stp (Tn v R w' b κ (n + 1) π p.t) p.us w +
          ∫⁻ s in Set.Ioo a p.t, er (Real.exp (v w * (s - a))) * ∑' e, κ e * stp (Tn v R w' b κ n (p :: π) s) e.units w := fun n => by
        refine le_trans ?_ (add_le_add (first_pres (a := a) hκ (n + 1) w) (first_free (a := a) hκ g3 (fun y F hy => mg_gt hy _ _) w))
        unfold Tn; rw [← ENNReal.tsum_add]
        refine ENNReal.tsum_le_tsum fun ev => le_trans (lintegral_mono_set' ?_) (lintegral_union_le _ _ _)
        filter_upwards [ne_ae' (l := n + 1) (S := {p.t}) (Set.countable_singleton _)] with ts hts hm
        rcases lt_or_ge p.t (ts 0) with h | h
        · exact Or.inl ⟨hm, fun i => h.trans_le (hm.1.monotone (Fin.zero_le i))⟩
        · exact Or.inr ⟨hm, lt_of_le_of_ne h fun e => hts 0 e⟩
      calc _ ≤ er (Real.exp (v w * (p.t - a))) * stp (Tn v R w' b κ 0 π p.t) p.us w + ∑ n ∈ Finset.range N, (er (Real.exp (v w * (p.t - a))) * stp (Tn v R w' b κ (n + 1) π p.t) p.us w +
            ∫⁻ s in Set.Ioo a p.t, er (Real.exp (v w * (s - a))) * ∑' e, κ e * stp (Tn v R w' b κ n (p :: π) s) e.units w) := by
            rw [Finset.sum_range_succ', add_comm]; exact add_le_add t0 (Finset.sum_le_sum fun n _ => t1 n)
        _ = er (Real.exp (v w * (p.t - a))) * stp (fun u => ∑ n ∈ Finset.range (N + 1), Tn v R w' b κ n π p.t u) p.us w + ∑ n ∈ Finset.range N, ∫⁻ s in Set.Ioo a p.t, er (Real.exp (v w * (s - a))) * ∑' e, κ e * stp (Tn v R w' b κ n (p :: π) s) e.units w := by
            rw [Finset.sum_add_distrib, ← add_assoc, ← stp_sum, Finset.sum_range_succ' (fun n => stp (Tn v R w' b κ n π p.t) p.us w), mul_add, Finset.mul_sum]; ring
        _ ≤ _ := add_le_add (mul_le_mul_left' (stp_mono (fun u => ihπ so2 p.t u g3 hg') _ _) _) (int (p :: π) a p.t w so g3 fun q hq => by
            rcases List.mem_cons.1 hq with rfl | hq
            · exact ⟨g1, le_rfl, g3⟩
            · exact hg' q hq)
/-- the whole series -/
theorem path_tsum (hκ : ∀ e, κ e ≠ ⊤) {good : Timed → Prop} {E : List Timed → ℝ → Word → ℝ≥0∞} (hE : Cmp v R w' b κ good E) {π : List Timed} (so : So π) {a : ℝ} (w : Word) (hab : a ≤ b) (hg : ∀ q ∈ π, good q ∧ a ≤ q.t ∧ q.t ≤ b) :
    ∑' n, Tn v R w' b κ n π a w ≤ E π a w := by
  rw [ENNReal.tsum_eq_iSup_nat]; exact iSup_le fun N => path_le hκ hE N π so a w hab hg
end FH.F4
#print axioms FH.F4.path_tsum
#print axioms FH.F4.occ_Gw
#print axioms FH.F4.chron_mg
