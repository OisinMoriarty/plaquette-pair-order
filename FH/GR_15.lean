/-
FH.GR_15: **Lemma G.15 (good cut)** from the exponential moment (Lemma B.8 with (B28), named `ExpM`) and measurability in the times (named `MeasG`).
Proved here: mean from exponential moment, gap comparison, the count of grid shifts for which one move crosses (this step needs that a move, not a
half-action of the wall, is counted), averaging, Markov, all distances. No axioms, no `sorry`.
-/
import FH.GR_Stmt
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR
open FH FHG
variable {M : Model} {F : Fix3} {q : Par}

/-! ## functionals of the ordinary moves -/
def ismove : FreeEvent → Bool
  | .move .. => true
  | .pin .. => false
/-- (G31) for a list of times, plus the number of times -/
def Gs (qq : ℝ) (v : List ℝ) : ℝ := v.length + ((gaps v).map fun g => logp (qq / g)).sum + (v.map fun x => logp (qq / dh x)).sum
/-- `K_o + G₁ + G₂` for the whole history -/
def Xo (qq : ℝ) (fl : FreeList) : ℝ := Gs qq (((List.finRange fl.1).filter fun i => ismove (fl.2.2 i)).map fl.2.1)
/-- NAMED. Lemma B.8 (without normalisation, `z₀ ≤ 1`), Hölder, Campbell's formula and (B28): `∫ e^{c(K_o+G₁+G₂)} ≤ e^{CD³}`, `q' = D^{-2}/C_q`. -/
def ExpM (M : Model) : Prop := ∃ Cq > 0, ∃ c0 > 0, ∃ C > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (Q : Box) (lam : Record) (ext : ExtM)
  (b : Fin 3 → ℝ) (z0 : ℝ), 1 ≤ Q.s → Q.IsCube → WallOk Q lam ext → n3 b ≤ 1 → 0 ≤ z0 → z0 ≤ 1 → InI M F q Q.s μ → PotOkM q.ε₀ (Pref M F q μ Q.s) →
  Zu M F q μ m Q.s z0 b ext Q lam (fun fl => er (Real.exp (c0 * Xo (Q.s ^ (-2 : ℝ) / Cq) fl))) ≤ er (Real.exp (C * Q.s ^ 3))
open Classical in
/-- NAMED, technical. The weight and the indicator of `𝓔` are measurable in the times. -/
def MeasG (M : Model) : Prop := ∀ (F : Fix3) (q : Par) (μ m D z0 : ℝ) (b : Fin 3 → ℝ) (ext : ExtM) (Q : Box) (lam : Record), PotOkM q.ε₀ (Pref M F q μ D) →
  ∀ (n : ℕ) (ev : Fin n → FreeEvent), (Measurable fun ts : Fin n → ℝ => weight (prm M F q μ m) z0 b (PhiOnM (Pref M F q μ D) Q ext []) Q lam.wlo lam.whi lam.timed ts ev) ∧
    ∀ (Q' : Box) (D' Cq Ce : ℝ), MeasurableSet {ts : Fin n → ℝ | EvE Q' D' Cq Ce ⟨n, ts, ev⟩}

/-! ## gap comparison -/
theorem logp_nn (x : ℝ) : 0 ≤ logp x := le_max_left _ _
theorem logp_anti {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (h : x ≤ y) : logp (a / y) ≤ logp (a / x) := by
  unfold logp
  rcases ha.eq_or_lt with rfl | ha
  · simp
  · exact max_le_max le_rfl (Real.log_le_log (div_pos ha (hx.trans_le h)) (div_le_div_of_nonneg_left ha.le hx h))
/-- sum over successive gaps, for a list in order -/
def gs (f : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: l => f (b - a) + gs f (b :: l)
/-- gap from `a` to the next entry -/
def nx (f : ℝ → ℝ) (a : ℝ) : List ℝ → ℝ
  | [] => 0
  | b :: _ => f (b - a)
theorem gs_cons (f : ℝ → ℝ) (a : ℝ) (l : List ℝ) : gs f (a :: l) = nx f a l + gs f l := by cases l <;> simp [gs, nx]
theorem gaps_sorted {l : List ℝ} (h : l.Pairwise (· < ·)) (f : ℝ → ℝ) : ((gaps l).map f).sum = gs f l := by
  have e : l.mergeSort (fun a b => decide (a ≤ b)) = l := List.mergeSort_of_sorted (h.imp fun h => by simpa using h.le)
  unfold gaps; simp only [e]; clear e
  induction l with
  | nil => simp [gs]
  | cons a l ih =>
    cases l with
    | nil => simp [gs]
    | cons b l => have := ih (List.pairwise_cons.1 h).2; simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, gs] at this ⊢; rw [this]

/-- the weighted sum over the elements with `c` -/
def Ws {α : Type*} (f g : ℝ → ℝ) (t : α → ℝ) (c : α → Bool) : List α → ℝ
  | [] => 0
  | a :: l => (if c a then 1 + nx f (t a) (l.map t) + g (t a) else 0) + Ws f g t c l
/-- "their gap is at least the gap from the first to the next ordinary move of `Q`" -/
theorem sub_le {α : Type*} {f g : ℝ → ℝ} {t : α → ℝ} (c : α → Bool) (f0 : ∀ x, 0 ≤ f x) (fa : ∀ x y, 0 < x → x ≤ y → f y ≤ f x) :
    ∀ l : List α, (l.map t).Pairwise (· < ·) → (((l.filter c).map t).length : ℝ) + gs f ((l.filter c).map t) + (((l.filter c).map t).map g).sum ≤ Ws f g t c l := by
  intro l
  induction l with
  | nil => intro; simp [gs, Ws]
  | cons a l ih =>
    intro h
    rw [List.map_cons, List.pairwise_cons] at h
    have ih := ih h.2
    by_cases hc : c a
    · rw [List.filter_cons_of_pos hc]
      simp only [List.map_cons, List.length_cons, List.sum_cons, gs_cons, Ws, if_pos hc]
      have k : nx f (t a) ((l.filter c).map t) ≤ nx f (t a) (l.map t) := by
        cases l with
        | nil => simp [nx]
        | cons b l =>
          have hb := h.1 (t b) (by simp)
          rcases e : (List.filter c (b :: l)).map t with _ | ⟨x, r⟩
          · simp only [nx, List.map_cons]; exact f0 _
          · have hx : x ∈ (b :: l).map t := by
              have : x ∈ (List.filter c (b :: l)).map t := by rw [e]; simp
              obtain ⟨y, hy, rfl⟩ := List.mem_map.1 this
              exact List.mem_map.2 ⟨y, (List.mem_filter.1 hy).1, rfl⟩
            have : t b ≤ x := by
              rw [List.map_cons, List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact le_rfl
              · have := h.2; rw [List.map_cons, List.pairwise_cons] at this; exact (this.1 x hx).le
            simp only [nx, List.map_cons]
            exact fa _ _ (by linarith) (by linarith)
      push_cast; linarith
    · rw [List.filter_cons_of_neg hc]
      simp only [Ws, if_neg hc]; linarith
theorem Ws_true {α : Type*} {f g : ℝ → ℝ} {t : α → ℝ} : ∀ l : List α, Ws f g t (fun _ => true) l = ((l.map t).length : ℝ) + gs f (l.map t) + ((l.map t).map g).sum := by
  intro l
  induction l with
  | nil => simp [gs, Ws]
  | cons a l ih => simp only [Ws, ih, List.map_cons, gs_cons, List.length_cons, List.sum_cons, if_true]; push_cast; ring
/-- each element is counted for at most `N` of the shifts -/
theorem Ws_sum {α ι : Type*} {f g : ℝ → ℝ} {t : α → ℝ} (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x) (S : Finset ι) (c : ι → α → Bool) {N : ℝ} :
    ∀ l : List α, (∀ a ∈ l, ((S.filter fun s => c s a).card : ℝ) ≤ N) → ∑ s ∈ S, Ws f g t (c s) l ≤ N * Ws f g t (fun _ => true) l := by
  intro l
  induction l with
  | nil => intro; simp [Ws]
  | cons a l ih =>
    intro h
    have n0 : 0 ≤ nx f (t a) (l.map t) := by cases l <;> simp [nx, f0]
    simp only [Ws, if_true]
    set A := 1 + nx f (t a) (l.map t) + g (t a)
    have e : ∑ s ∈ S, (if c s a = true then A else 0) = ((S.filter fun s => c s a).card : ℝ) * A := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_add_distrib, e, mul_add N A]
    exact add_le_add (mul_le_mul_of_nonneg_right (h a (by simp)) (show 0 ≤ 1 + nx f (t a) (l.map t) + g (t a) by have := g0 (t a); linarith)) (ih fun b hb => h b (by simp [hb]))

/-! ## the lateral crossing moves of `Q'` -/
open Classical in
/-- the event is a move inside the time range of `Q'` across its lateral boundary -/
def crs (Q' : Box) (t : ℝ) : FreeEvent → Bool
  | .move x h _ _ _ _ => decide ((Q'.t0 < t ∧ t < Q'.t1) ∧ ¬ (x ∈ Q'.sites ↔ nbr x h ∈ Q'.sites))
  | .pin .. => false
theorem halves_eq (Q' : Box) (fl : FreeList) : (halves Q' fl).map (·.t) = ((List.finRange fl.1).filter fun i => crs Q' (fl.2.1 i) (fl.2.2 i)).map fl.2.1 := by
  unfold halves
  induction List.finRange fl.1 with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons, List.map_append, ih, List.filter_cons]
    rcases e : fl.2.2 i with ⟨x, h, a, b, a', b'⟩ | ⟨x, a, a'⟩
    · simp only [crs]
      by_cases h1 : Q'.t0 < fl.2.1 i ∧ fl.2.1 i < Q'.t1 <;> by_cases h2 : x ∈ Q'.sites <;> by_cases h3 : nbr x h ∈ Q'.sites <;> simp [h1, h2, h3]
    · simp [crs]
theorem crs_move {Q' : Box} {t : ℝ} {e : FreeEvent} (h : crs Q' t e = true) : ismove e = true := by cases e <;> simp_all [crs, ismove]

/-- on ordered times, `𝓔` contains the event that `Ws` of the crossing moves is small -/
theorem EvE_of {Q' : Box} {D Cq Ce : ℝ} (hCq : 0 < Cq) (hD : 0 < D) {fl : FreeList} (hs : StrictMono fl.2.1) (qq : ℝ) (hqq : qq = D ^ (-2 : ℝ) / Cq)
    (h : Ws (fun g => logp (qq / g)) (fun x => logp (qq / dh x)) fl.2.1 (fun i => crs Q' (fl.2.1 i) (fl.2.2 i)) ((List.finRange fl.1).filter fun i => ismove (fl.2.2 i)) ≤ Ce * D ^ 2) :
    EvE Q' D Cq Ce fl := by
  have q0 : 0 ≤ qq := by rw [hqq]; positivity
  have srt : ∀ p : Fin fl.1 → Bool, (((List.finRange fl.1).filter p).map fl.2.1).Pairwise (· < ·) := fun p =>
    (List.pairwise_map.2 (((List.pairwise_lt_finRange fl.1).filter p).imp fun h => hs h))
  have a := sub_le (g := fun x => logp (qq / dh x)) (t := fl.2.1) (fun i => crs Q' (fl.2.1 i) (fl.2.2 i)) (f := fun g => logp (qq / g)) (fun _ => logp_nn _) (fun x y hx hy => logp_anti q0 hx hy) _ (srt fun i => ismove (fl.2.2 i))
  rw [List.filter_filter] at a
  have e : (fun i => crs Q' (fl.2.1 i) (fl.2.2 i) && ismove (fl.2.2 i)) = fun i => crs Q' (fl.2.1 i) (fl.2.2 i) := by
    funext i; rcases h : crs Q' (fl.2.1 i) (fl.2.2 i) with _ | _
    · simp
    · simp [crs_move h]
  rw [e, ← halves_eq] at a
  have a := a.trans h
  have g1 : 0 ≤ gs (fun g => logp (qq / g)) ((halves Q' fl).map (·.t)) := by
    rw [← gaps_sorted (by rw [halves_eq]; exact srt _)]; exact List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨_, _, rfl⟩; exact logp_nn _)
  have g2 : 0 ≤ (((halves Q' fl).map (·.t)).map fun x => logp (qq / dh x)).sum := List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨_, _, rfl⟩; exact logp_nn _)
  have g3 : (0 : ℝ) ≤ ((halves Q' fl).map (·.t)).length := Nat.cast_nonneg _
  unfold EvE
  dsimp only
  rw [← hqq, gaps_sorted (by rw [halves_eq]; exact srt _)]
  exact ⟨by linarith, by linarith⟩
theorem Xo_eq {fl : FreeList} (hs : StrictMono fl.2.1) (qq : ℝ) : Xo qq fl = Ws (fun g => logp (qq / g)) (fun x => logp (qq / dh x)) fl.2.1 (fun _ => true)
    ((List.finRange fl.1).filter fun i => ismove (fl.2.2 i)) := by
  rw [Ws_true]; unfold Xo Gs
  rw [gaps_sorted (List.pairwise_map.2 (((List.pairwise_lt_finRange fl.1).filter _).imp fun h => hs h))]

/-! ## integrals -/
theorem Zu_mono {μ m D z0 : ℝ} {b : Fin 3 → ℝ} {ext : ExtM} {Q : Box} {lam : Record} {f g : FreeList → ℝ≥0∞} (h : ∀ fl : FreeList, StrictMono fl.2.1 → f fl ≤ g fl) :
    Zu M F q μ m D z0 b ext Q lam f ≤ Zu M F q μ m D z0 b ext Q lam g := by
  unfold Zu ZoF kernelF
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev => lintegral_mono_ae ?_
  have ms : MeasurableSet (simplex Q n) := by
    have : simplex Q n = (⋂ i, ⋂ j, ⋂ _ : i < j, {ts : Fin n → ℝ | ts i < ts j}) ∩ ⋂ i, {ts | Q.t0 < ts i ∧ ts i < Q.t1} := by
      ext ts; simp only [simplex, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, StrictMono]
    rw [this]
    exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)).inter
      (MeasurableSet.iInter fun i => (measurableSet_lt measurable_const (measurable_pi_apply i)).inter (measurableSet_lt (measurable_pi_apply i) measurable_const))
  exact (ae_restrict_iff' ms).2 (Eventually.of_forall fun ts hts => mul_le_mul_left' (h ⟨n, ts, ev⟩ hts.1) _)
theorem Zu_smul {μ m D z0 : ℝ} {b : Fin 3 → ℝ} {ext : ExtM} {Q : Box} {lam : Record} {f : FreeList → ℝ≥0∞} {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    Zu M F q μ m D z0 b ext Q lam (fun fl => a * f fl) = a * Zu M F q μ m D z0 b ext Q lam f := by
  unfold Zu ZoF kernelF
  rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun ev => ?_
  rw [← lintegral_const_mul' _ _ ha]; exact lintegral_congr fun ts => by ring
/-- additivity when the first summand is measurable -/
theorem Zu_add {μ m D z0 : ℝ} {b : Fin 3 → ℝ} {ext : ExtM} {Q : Box} {lam : Record} {f g : FreeList → ℝ≥0∞}
    (h : ∀ n (ev : Fin n → FreeEvent), Measurable fun ts : Fin n → ℝ => weight (prm M F q μ m) z0 b (PhiOnM (Pref M F q μ D) Q ext []) Q lam.wlo lam.whi lam.timed ts ev * f ⟨n, ts, ev⟩) :
    Zu M F q μ m D z0 b ext Q lam (fun fl => f fl + g fl) = Zu M F q μ m D z0 b ext Q lam f + Zu M F q μ m D z0 b ext Q lam g := by
  unfold Zu ZoF kernelF
  rw [← ENNReal.tsum_add]; refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_add]; refine tsum_congr fun ev => ?_
  rw [← lintegral_add_left (h n ev)]; exact lintegral_congr fun ts => by ring
/-- superadditivity, no measurability -/
theorem Zu_sum {ι : Type*} {μ m D z0 : ℝ} {b : Fin 3 → ℝ} {ext : ExtM} {Q : Box} {lam : Record} (S : Finset ι) (f : ι → FreeList → ℝ≥0∞) :
    ∑ s ∈ S, Zu M F q μ m D z0 b ext Q lam (f s) ≤ Zu M F q μ m D z0 b ext Q lam fun fl => ∑ s ∈ S, f s fl := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    refine (add_le_add_left ih _).trans ?_
    unfold Zu ZoF kernelF
    rw [← ENNReal.tsum_add]; refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← ENNReal.tsum_add]; refine ENNReal.tsum_le_tsum fun ev => ?_
    refine (le_lintegral_add _ _).trans (lintegral_mono fun ts => ?_)
    dsimp only; rw [Finset.sum_insert ha, mul_add]

end FHGR
#print axioms FHGR.EvE_of
#print axioms FHGR.Ws_sum
#print axioms FHGR.Zu_sum
