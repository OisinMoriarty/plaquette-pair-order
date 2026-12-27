/-
FH.HX_WZD: **`Cut27 M` for every model `M`** (Lemma B.7(2) around the inner cube, l. 2981 ff.): the words at the time faces and the crossing moves of `Q'` are kept, the rest is cut along the 26 boxes. Of the prefix only
(A1) is used. No axioms, no `sorry`.
-/
import FH.HX_WZC
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.HX.Cu
open FHG FHGR FH.HX.Sh
local notation "er" => ENNReal.ofReal
/-- the event `𝓔` in terms of the half-actions -/
def EvL (D Cq Ce : ℝ) (l : List Action) : Prop :=
  let v := l.map (·.t)
  (v.length : ℝ) ≤ Ce * D ^ 2 ∧ ((gaps v).map fun g => logp (D ^ (-2 : ℝ) / Cq / g)).sum + (v.map fun x => logp (D ^ (-2 : ℝ) / Cq / FHGR.dh x)).sum ≤ Ce * D ^ 2
theorem EvE_iff (Q' : Box) (D Cq Ce : ℝ) {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : FHGR.EvE Q' D Cq Ce ⟨n, ts, ev⟩ ↔ EvL D Cq Ce (hv Q' (lst ts ev)) := by
  unfold FHGR.EvE; rw [halves_hv]; exact Iff.rfl
/-- the kept part as in `coreInt`, for one choice of the words -/
def cF (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : FHG.MPot) (Q' : Box) (E : FHG.FreeList → Prop) (c : Wd Q'.sites) (n : ℕ) (ev : Fin n → FreeEvent) (ts : Fin n → ℝ) : ℝ≥0∞ := open Classical in
  if (∀ i, FHGR.CrossEv Q' (ev i)) ∧ E ⟨n, ts, ev⟩ then
    er ((∏ i, amplitude P 0 (ev i)) * Real.exp (b 0 * current P Q' ev 0 0 + b 1 * current P Q' ev 0 1)) * FHG.Zo P g b Φ .open_ Q' ⟨c.1.1, c.1.2, FHG.halves Q' ⟨n, ts, ev⟩⟩ else 0
theorem cF_meas {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHG.PotOkM ε₀ Φ) (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Q' : Box) {E : FHG.FreeList → Prop} (c : Wd Q'.sites) (n : ℕ) (ev : Fin n → FreeEvent) (hE : MeasurableSet {ts : Fin n → ℝ | E ⟨n, ts, ev⟩}) :
    Measurable (cF P g b Φ Q' E c n ev) := by
  classical
  unfold cF
  refine Measurable.ite ((MeasurableSet.const _).inter hE) (Measurable.const_mul ?_ _) measurable_const
  have h := ker_meas hΦ P g b Q' c.1.1 c.1.2 (hv_tame Q' ev)
  have e : (fun ts : Fin n → ℝ => FHG.Zo P g b Φ .open_ Q' ⟨c.1.1, c.1.2, FHG.halves Q' ⟨n, ts, ev⟩⟩) = fun s => FHG.kernelF P g b (FHG.PhiOnM Φ Q' .open_ []) Q' c.1.1 c.1.2 ((hv Q' (lst s ev)).map toT) fun _ => 1 := by
    funext ts; rw [halves_hv]; rfl
  rw [e]; exact h
open Classical in
theorem core_le {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHG.PotOkM ε₀ Φ) {P : Params} {g : ℝ} (g0 : 0 ≤ g) (b : Fin 3 → ℝ) {Q Q' : Box} {lam : Record} (hl : ∀ a ∈ lam.acts, ¬ inB Q' a) {D Cq Ce : ℝ} (h0 : Q.t0 ≤ Q'.t0) (h1 : Q'.t1 ≤ Q.t1)
    (hE : ∀ (n : ℕ) (ev : Fin n → FreeEvent), MeasurableSet {ts : Fin n → ℝ | FHGR.EvE Q' D Cq Ce ⟨n, ts, ev⟩}) (T : ℝ≥0∞) :
    ∑' k : ℕ, ∑' e1 : Fin k → FreeEvent, ∫⁻ s in Sx Q.t0 Q.t1 k, T * coreF P g b Φ Q Q' lam (fun l => if EvL D Cq Ce l then 1 else 0) s e1 ≤
      T * ∑' c : Wd Q'.sites, ∑' n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex Q' n, cF P g b Φ Q' (FHGR.EvE Q' D Cq Ce) c n ev ts := by
  have pt : ∀ (k : ℕ) (e1 : Fin k → FreeEvent) (s : Fin k → ℝ), s ∈ Sx Q.t0 Q.t1 k → s ∉ simplex Q' k → coreF P g b Φ Q Q' lam (fun l => if EvL D Cq Ce l then 1 else 0) s e1 = 0 := fun k e1 s hs hn => by
    unfold coreF
    rw [ind_f fun h => hn ⟨hs.1, fun i => (h i).cross.1⟩, zero_mul, zero_mul]
  have pw : ∀ (k : ℕ) (e1 : Fin k → FreeEvent) (s : Fin k → ℝ), coreF P g b Φ Q Q' lam (fun l => if EvL D Cq Ce l then 1 else 0) s e1 ≤ ∑' c : Wd Q'.sites, cF P g b Φ Q' (FHGR.EvE Q' D Cq Ce) c k e1 s := fun k e1 s => by
    unfold coreF
    by_cases c1 : ∀ i, Kc Q' (s i) (e1 i)
    swap; · rw [ind_f c1, zero_mul, zero_mul]; exact zero_le _
    by_cases ok : ∀ i, (e1 i).ok Q.sites
    swap; · rw [ind_f ok, zero_mul, zero_mul, mul_zero, zero_mul]; exact zero_le _
    by_cases hv' : EvL D Cq Ce (hv Q' (lst s e1))
    swap; · beta_reduce; rw [if_neg hv', mul_zero, mul_zero, zero_mul]; exact zero_le _
    beta_reduce
    rw [ind_t c1, ind_t ok, if_pos hv', one_mul, one_mul, mul_one, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun c => ?_
    have cr : ∀ i, FHGR.CrossEv Q' (e1 i) := fun i => by
      obtain ⟨-, x, o, a, a2, a', a2', h, hn⟩ := (c1 i).cross
      have := ok i; rw [h] at this ⊢; exact ⟨this.2.2, hn⟩
    unfold cF
    rw [if_pos ⟨cr, (EvE_iff Q' D Cq Ce s e1).2 hv'⟩]
    refine mul_le_mul' (le_of_eq ?_) (le_of_eq ?_)
    · congr 1
      rw [List.map_ofFn, List.prod_ofFn]
      have a0 : ∀ i, (ampL P g b ∘ fun i => (s i, e1 i)) i = amplitude P 0 (e1 i) * Real.exp (BR.mvE b (e1 i)) := fun i => by
        obtain ⟨-, x, o, a, a2, a', a2', h, hn⟩ := (c1 i).cross
        simp only [Function.comp_def, ampL, h]; rfl
      rw [Finset.prod_congr rfl fun i _ => a0 i, Finset.prod_mul_distrib, ← Real.exp_sum]
      congr 2
      have := cur_eq P Q' b e1 0
      rw [Fin.sum_univ_three, show current P Q' e1 0 2 = 0 - P.ν * Q'.vol from rfl] at this
      linarith
    · have : recP Q' lam (lst s e1) c.1.1 c.1.2 = ⟨c.1.1, c.1.2, FHG.halves Q' ⟨k, s, e1⟩⟩ := by
        unfold recP; rw [List.filter_eq_nil_iff.2 fun a ha => by simpa using hl a ha, List.nil_append, halves_hv]
      rw [this]
  have mT : ∀ (c : Wd Q'.sites) n ev, Measurable (cF P g b Φ Q' (FHGR.EvE Q' D Cq Ce) c n ev) := fun c n ev => cF_meas hΦ P g b Q' c n ev (hE n ev)
  have st : ∀ (k : ℕ) (e1 : Fin k → FreeEvent), ∫⁻ s in Sx Q.t0 Q.t1 k, T * coreF P g b Φ Q Q' lam (fun l => if EvL D Cq Ce l then 1 else 0) s e1 ≤ T * ∑' c : Wd Q'.sites, ∫⁻ ts in simplex Q' k, cF P g b Φ Q' (FHGR.EvE Q' D Cq Ce) c k e1 ts := fun k e1 => by
    rw [← lintegral_tsum fun c => (mT c k e1).aemeasurable, ← lintegral_const_mul _ (Measurable.ennreal_tsum fun c => mT c k e1)]
    have mS : MeasurableSet (simplex Q' k) := Sx_meas Q'.t0 Q'.t1 k
    rw [← lintegral_indicator (Sx_meas _ _ _), ← lintegral_indicator mS]
    refine lintegral_mono fun s => ?_
    by_cases a : s ∈ Sx Q.t0 Q.t1 k
    · rw [Set.indicator_of_mem a]
      by_cases a' : s ∈ simplex Q' k
      · rw [Set.indicator_of_mem a']; exact mul_le_mul_left' (pw k e1 s) _
      · beta_reduce; rw [pt k e1 s a a', mul_zero]; exact zero_le _
    · rw [Set.indicator_of_notMem a]; exact zero_le _
  refine (ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun e1 => st k e1).trans (le_of_eq ?_)
  simp only [ENNReal.tsum_mul_left]
  congr 1
  rw [ENNReal.tsum_comm (α := Wd Q'.sites)]
  exact tsum_congr fun k => ENNReal.tsum_comm
variable [FHGR.U.Item3]
/-- the division: the inner cube itself and the 26 boxes -/
def Bx (Q Q' : Box) (w : ℝ) (i : Fin 3 × Fin 3 × Fin 3) : Box := if i = (1, 1, 1) then Q' else fbox Q Q' w i
theorem frame_le (M : FHG.Model) (F : FHG.Fix3) (q : FHG.Par) (μ m D z0 : ℝ) (b : Fin 3 → ℝ) (Q Q' : Box) (w : ℝ) (dd : DecidableEq (Fin 3 × Fin 3 × Fin 3)) :
    ∏ i ∈ @Finset.erase _ dd (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)) (1, 1, 1), (16 ^ (Bx Q Q' w i).sites.card * SS (prm M F q μ m) z0 b (Pref M F q μ D) (Bx Q Q' w i)) ≤
      er (Real.exp (4 * (∑ i ∈ (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ) : Finset (Fin 3 × Fin 3 × Fin 3)), (Bx Q Q' w i).sites.card : ℕ))) *
        ∏ i ∈ frI, ⨆ (lam' : Record) (_ : FHG.Unrestr (fbox Q Q' w i) lam'), FHGR.Zu M F q μ m D z0 b .open_ (fbox Q Q' w i) lam' (fun _ => 1) := by
  have eI : @Finset.erase _ dd (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)) (1, 1, 1) = frI := by ext i; simp [frI]
  have hsub : ∑ i ∈ frI, (Bx Q Q' w i).sites.card ≤ ∑ i ∈ (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ) : Finset (Fin 3 × Fin 3 × Fin 3)), (Bx Q Q' w i).sites.card :=
    Finset.sum_le_sum_of_subset fun i _ => by simp
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, eI]
  refine mul_le_mul' ((pow16 _).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))) (le_of_eq (Finset.prod_congr rfl fun i hi => ?_))
  · have := (Nat.cast_le (α := ℝ)).2 hsub; linarith
  · have h1 : i ≠ (1, 1, 1) := fun h => by rw [h] at hi; simp [frI] at hi
    have : Bx Q Q' w i = fbox Q Q' w i := if_neg h1
    rw [this]; rfl
set_option maxHeartbeats 2000000 in
open Classical in
/-- **`Cut27` for every model** -/
theorem cut27_all (M : FHG.Model) : FHGR.U.Cut27 M := by
  refine ⟨36 * (16 + 2112 * |M.τ|), by positivity, ?_⟩
  intro F hF hτ
  refine ⟨⟨0, fun _ _ _ _ => 0, 1, one_pos⟩, ?_⟩
  intro q hq μ m Q Q' e w Cq Ce lam ext b z0 e0 e1 hs hQ hin hW hb z00 z01 hI hΦ
  have s0 : 0 < Q.s := by nlinarith
  have s1 : 1280 ≤ Q.s := by nlinarith
  have hB := hin.inB e0 e1 s0
  have h32 : 32 ≤ e * Q.s / 2 := by linarith
  have l1 := hB.l1; have h1 := hB.h1; have l2 := hB.l2; have h2 := hB.h2; have l3 := hB.l3; have h3 := hB.h3; have m3 := hB.m3
  have tt : Q'.t1 - Q'.t0 = Q'.len := by unfold Box.t1; ring
  have tq : Q.t1 - Q.t0 = Q.len := by unfold Box.t1; ring
  have i1 : Q.x1 ≤ Q'.x1 := by have : (Q.x1 : ℝ) ≤ Q'.x1 := by linarith
                               exact_mod_cast this
  have i2 : Q.x2 ≤ Q'.x2 := by have : (Q.x2 : ℝ) ≤ Q'.x2 := by linarith
                               exact_mod_cast this
  have i3 : Q'.x1 + Q'.L1 ≤ Q.x1 + Q.L1 := by have : (Q'.x1 : ℝ) + Q'.L1 ≤ Q.x1 + Q.L1 := by linarith
                                              exact_mod_cast this
  have i4 : Q'.x2 + Q'.L2 ≤ Q.x2 + Q.L2 := by have : (Q'.x2 : ℝ) + Q'.L2 ≤ Q.x2 + Q.L2 := by linarith
                                              exact_mod_cast this
  have a1 := axZ_fr i1 i3
  have a2 := axZ_fr i2 i4
  have a3 := axR_fr (t := Q.t0) (s := Q.t1) (t' := Q'.t0) (s' := Q'.t1) (by linarith) (by linarith) (by linarith)
  rw [tq] at a3
  have hP : IsP (Bx Q Q' w) (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3)) (fun i => (axI Q.x1 Q.L1 Q'.x1 Q'.L1 i).1) (fun i => (axI Q.x1 Q.L1 Q'.x1 Q'.L1 i).2)
      (fun i => (axI Q.x2 Q.L2 Q'.x2 Q'.L2 i).1) (fun i => (axI Q.x2 Q.L2 Q'.x2 Q'.L2 i).2) (fun i => (axT Q.t0 Q.t1 Q'.t0 Q'.t1 i).1) (fun i => (axT Q.t0 Q.t1 Q'.t0 Q'.t1 i).2) := fun i hi => by
    unfold Bx
    by_cases h : i = (1, 1, 1)
    · rw [if_pos h, h]; simp [axI, axT, tt]
    · rw [if_neg h]; refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
      have := a3.one i.2.2 (Finset.mem_univ _)
      simp only [fbox]; exact if_pos (by linarith)
  have Dd := prod_dv a1 a2 a3 hP
  have hC := Csite_ok a1 a2 a3 hP
  set I : Finset (Fin 3 × Fin 3 × Fin 3) := Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ) with hII
  have hi0 : ((1, 1, 1) : Fin 3 × Fin 3 × Fin 3) ∈ I := by simp [I]
  have hB0 : Bx Q Q' w (1, 1, 1) = Q' := if_pos rfl
  have mE : ∀ (n : ℕ) (ev : Fin n → FreeEvent), MeasurableSet {ts : Fin n → ℝ | FHGR.EvE Q' Q.s Cq Ce ⟨n, ts, ev⟩} := fun n ev => ((FH.P.measG_X M) F q μ m Q.s z0 b ext Q lam hΦ n ev).2 Q' Q.s Cq Ce
  let φ : List Action → ℝ≥0∞ := fun l => if EvL Q.s Cq Ce l then 1 else 0
  have hφ : ∀ (n : ℕ) (ev : Fin n → FreeEvent), Measurable fun ts : Fin n → ℝ => φ (hv (Bx Q Q' w (1, 1, 1)) (lst ts ev)) := fun n ev => by
    rw [hB0]
    refine Measurable.ite ?_ measurable_const measurable_const
    have := mE n ev; simp only [EvE_iff] at this; exact this
  have hl : ∀ a ∈ lam.acts, ¬ inB Q' a := fun a ha ⟨b1, b2, b3⟩ => by
    obtain ⟨-, -, -, -, f, hf⟩ := hW.1 a ha
    obtain ⟨-, -, -, -, -, -, dep, -, -⟩ := hin
    have d1 := (dep _ b1 f).1; have d2 := (dep _ b1 f).2
    cases f <;> simp only [faceDepth] at d1 d2 hf <;> linarith
  have H := cut_int (P := prm M F q μ m) Dd hi0 z00 z01 hb hΦ hW.1 hW.2 φ hφ hC
  have eL : FHGR.Zu M F q μ m Q.s z0 b ext Q lam (fun fl => @ite _ (FHGR.EvE Q' Q.s Cq Ce fl) (Classical.propDecidable _) 1 0) =
      FHG.ZoF (prm M F q μ m) z0 b (Pref M F q μ Q.s) ext Q lam fun fl => φ (hv (Bx Q Q' w (1, 1, 1)) (lst fl.2.1 fl.2.2)) := by
    rw [hB0]; unfold FHGR.Zu; congr 1; funext fl
    simp only [φ]
    by_cases h : FHGR.EvE Q' Q.s Cq Ce fl
    · rw [if_pos h, if_pos ((EvE_iff Q' Q.s Cq Ce fl.2.1 fl.2.2).1 h)]
    · rw [if_neg h, if_neg fun h' => h ((EvE_iff Q' Q.s Cq Ce fl.2.1 fl.2.2).2 h')]
  rw [eL]
  refine H.trans ?_
  rw [hB0]
  refine (core_le hΦ.toPotOkM z00 b hl (by linarith) (by linarith) mE _).trans ?_
  have eC : ∑' c : Wd Q'.sites, ∑' n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex Q' n, cF (prm M F q μ m) z0 b (Pref M F q μ Q.s) Q' (FHGR.EvE Q' Q.s Cq Ce) c n ev ts = FHGR.coreInt M F q μ m Q.s z0 b Q' (FHGR.EvE Q' Q.s Cq Ce) := rfl
  rw [eC, mul_right_comm _ (∏ i ∈ _, _)]
  have hs2 : (Q.L1 : ℝ) ≤ 2 * Q.s := by have := (abs_le.1 hQ.2.2.1).2; norm_num [b₀] at this; linarith
  have hs3 : (Q.L2 : ℝ) ≤ 2 * Q.s := by rw [← hQ.2.1]; exact hs2
  have hs4 : Q.len ≤ 2 * Q.s := by rw [hQ.2.2.2]; linarith
  have n1 := bd_sum a1 a2 a3 hP hs2 hs3 hs4
  have n2 := ev_sum a1 a2 a3 hP hs2 hs3 hs4
  have n3 := wd_sum a1 a2 a3 hP (D := 2 * Q.s) hs2 hs3
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at n1 n2 n3
  have hτ' : (prm M F q μ m).τ = |M.τ| := by rw [← hτ, abs_of_pos F.X.P₀.hτ]; rfl
  have t0 : 0 ≤ |M.τ| := abs_nonneg _
  have hp := frame_le M F q μ m Q.s z0 b Q Q' w
  refine (mul_le_mul_left' (hp _) _).trans ?_
  set PP := ∏ i ∈ frI, ⨆ (lam' : Record) (_ : FHG.Unrestr (fbox Q Q' w i) lam'), FHGR.Zu M F q μ m Q.s z0 b .open_ (fbox Q Q' w i) lam' (fun _ => 1)
  set CI := FHGR.coreInt M F q μ m Q.s z0 b Q' (FHGR.EvE Q' Q.s Cq Ce)
  have E : ∀ x y z : ℝ, x + y + z ≤ 36 * (16 + 2112 * |M.τ|) * Q.s ^ 2 → er (Real.exp x) * er (Real.exp y) * CI * (er (Real.exp z) * PP) ≤ er (Real.exp (36 * (16 + 2112 * |M.τ|) * Q.s ^ 2)) * CI * PP := fun x y z h => by
    calc _ = er (Real.exp (x + y + z)) * CI * PP := by rw [← er_exp, ← er_exp]; ring
      _ ≤ _ := by gcongr
  refine E _ _ _ ?_
  have m1 := (mul_le_of_le_one_right (Nat.cast_nonneg _) hΦ.small).trans n1
  have m2 := mul_le_mul_of_nonneg_left n2 (show 0 ≤ 2 * |M.τ| by positivity)
  rw [← mul_assoc] at m2
  rw [hτ']
  have p0 : 0 ≤ |M.τ| * Q.s ^ 2 := by positivity
  nlinarith [sq_nonneg Q.s]
end FH.HX.Cu
#print axioms FH.HX.Cu.cut27_all
