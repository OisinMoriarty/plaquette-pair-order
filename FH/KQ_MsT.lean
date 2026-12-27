/-
FH.KQ_MsT: **the events of Lemma D.10.3 are measurable, jointly in the time phase of the placement and the times of the events** (`good_ms`). Needed for Fubini and Markov in the proof of D.13.3 (l. 3320): in Lean `∫⁻` of a
non-measurable function is a lower integral, and neither holds for it. No axioms, no `sorry`.
-/
import FH.K_Meas
import FH.DX_Torus
open MeasureTheory
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.KQ
open FH FH.K Classical
variable {Z : Type} [MeasurableSpace Z] {k : ℕ}
/-- a torus history from its word, times and events -/
def tH (w : Word) (ts : Fin k → ℝ) (ev : Fin k → FreeEvent) : THist := (w, List.ofFn fun i => (ts i, ev i))
theorem tH2 (w : Word) (ts : Fin k → ℝ) (ev : Fin k → FreeEvent) : (tH w ts ev).2 = (List.finRange k).map fun i => (ts i, ev i) := by unfold tH; rw [List.ofFn_eq_map]
def symT (m : ℕ) (ev : Fin k → FreeEvent) : List (ST k) := (List.finRange k).map fun i => (.inr i, unitsT m (ev i), false)
theorem timed_eq (m : ℕ) (w : Word) (ts : Fin k → ℝ) (ev : Fin k → FreeEvent) :
    (tH w ts ev).timed m = ((symT m ev).mergeSort fun a b => decide (tv ts a.1 ≤ tv ts b.1)).map (evT ts) := by
  unfold THist.timed; rw [tH2, ← chron_map, List.map_map]; unfold symT; rw [List.map_map]; rfl
theorem liftR_meas (m : ℕ) {o t : Z → ℝ} (ho : Measurable o) (ht : Measurable t) : Measurable fun z => liftR m (o z) (t z) := by
  unfold liftR
  exact ht.sub (measurable_const.mul ((show Measurable fun x : ℝ => ((⌊x⌋ : ℤ) : ℝ) from Monotone.measurable fun a b h => by exact_mod_cast Int.floor_mono h).comp ((ht.sub ho).div_const _)))
/-- the half-actions of one event -/
def symC (m : ℕ) (p : Site) (i : Fin k) : FreeEvent → List (SA k)
  | .move x hor a b a' b' =>
    let u : Site := (liftZ m p.1 x.1, liftZ m p.2 x.2)
    let v : Site := (liftZ m p.1 (nbr x hor).1, liftZ m p.2 (nbr x hor).2)
    if v = nbr u hor then []
    else if hor then [.inl (i, ⟨u, a, a'⟩, .x1hi, u, .half), .inl (i, ⟨v, b, b'⟩, .x1lo, v, .half)]
    else [.inl (i, ⟨u, a, a'⟩, .x2hi, u, .half), .inl (i, ⟨v, b, b'⟩, .x2lo, v, .half)]
  | .pin .. => []
theorem cutActs_eq (m : ℕ) (p : Site) (t : ℝ) (ts : Fin k → ℝ) (i : Fin k) (e : FreeEvent) :
    cutActs m (p, t) (ts i, e) = (symC m p i e).map (evA fun i => liftR m t (ts i)) := by
  cases e with
  | pin x a a' => rfl
  | move x hor a b a' b' => unfold cutActs symC; dsimp only; split_ifs <;> rfl
section
variable (m : ℕ) (hm : 0 < m) (p : Site) (w : Word) (ev : Fin k → FreeEvent)
abbrev ZT (k : ℕ) := ℝ × (Fin k → ℝ)
def TT' (z : ZT k) : Fin k → ℝ := fun i => liftR m z.1 (z.2 i)
theorem TT'_meas : Measurable (TT' m (k := k)) := measurable_pi_lambda _ fun i => liftR_meas m measurable_fst ((measurable_pi_apply i).comp measurable_snd)
theorem cut_QM : QM fun z : ZT k => cutBox m hm (p, z.1) where
  i := .const (p.1, p.2, m, m, (⟨p, false, false, false⟩ : FH.Phase))
  t0 := measurable_fst
  t1 := measurable_fst.add_const _
  s := measurable_const
  len := measurable_const
theorem cut_RM : RM (TT' m) (fun z : ZT k => cutRec m (p, z.1) (tH w z.2 ev)) fun _ => (List.finRange k).flatMap fun i => symC m p i (ev i) := by
  have wd : Dm fun z : ZT k => cutWord m (p, z.1) (tH w z.2 ev) := by
    have : Dm fun z : ZT k => (tH w z.2 ev).word m (liftR m 0 z.1) := by
      unfold THist.word; simp only [timed_eq]
      exact word_dm measurable_snd (liftR_meas m measurable_const measurable_fst) w (sort_dm measurable_snd _)
    exact this.comp fun (v : Word) (x : Site) => v (x.1 % m, x.2 % m)
  refine ⟨wd, wd, .const _, fun z => ?_⟩
  show ((tH w z.2 ev).2.map (cutActs m (p, z.1))).flatten = _
  rw [tH2, List.map_map, List.map_flatMap, List.flatMap_def]
  congr 1
  exact List.map_congr_left fun i _ => cutActs_eq m p z.1 z.2 i (ev i)
theorem fb_ms (P : Params) (CH a q : ℝ) : MeasurableSet {z : ZT k | FaceBounds P CH a m q (cutBox m hm (p, z.1)) (cutRec m (p, z.1) (tH w z.2 ev))} := by
  have hT := TT'_meas m (k := k)
  have hQ := cut_QM m hm p (k := k)
  have h := cut_RM m p w ev
  have e : {z : ZT k | FaceBounds P CH a m q (cutBox m hm (p, z.1)) (cutRec m (p, z.1) (tH w z.2 ev))} =
      {z | ∑ T ∈ allTiles P.B (cutBox m hm (p, z.1)), T.width (cutBox m hm (p, z.1)) ^ 3 * hfun (flux P (cutBox m hm (p, z.1)) (cutRec m (p, z.1) (tH w z.2 ev)) T / T.width (cutBox m hm (p, z.1)) ^ 2) ≤ CH * (a ^ 2 * (m : ℝ) ^ 3)} ∩
      ({z | ∀ T ∈ allTiles P.B (cutBox m hm (p, z.1)), Bad P P.h₀ (cutBox m hm (p, z.1)) (cutRec m (p, z.1) (tH w z.2 ev)) T → T.width (cutBox m hm (p, z.1)) < (m : ℝ) ^ (1 - 14 * P.σ)} ∩
      ({z | ∑ T ∈ allTiles P.B (cutBox m hm (p, z.1)), (if Bad P P.h₀ (cutBox m hm (p, z.1)) (cutRec m (p, z.1) (tH w z.2 ev)) T then T.width (cutBox m hm (p, z.1)) ^ 3 else 0) ≤ (m : ℝ) ^ (-(9 * P.σ)) * (a ^ 2 * (m : ℝ) ^ 3)} ∩
      ({z | ∑ T ∈ allTiles P.B (cutBox m hm (p, z.1)), (if T.width (cutBox m hm (p, z.1)) ≤ 3 * (m : ℝ) ^ (1 - 14 * P.σ) then
        T.width (cutBox m hm (p, z.1)) * max 0 (KP (cutBox m hm (p, z.1)) (cutRec m (p, z.1) (tH w z.2 ev)) T - P.C₀ * (cutBox m hm (p, z.1)).s ^ (2 * P.σ) * T.width (cutBox m hm (p, z.1)) ^ 2) else 0) ≤ (m : ℝ) ^ (-(9 * P.σ)) * (a ^ 2 * (m : ℝ) ^ 3)} ∩
      ({z | ((cutRec m (p, z.1) (tH w z.2 ev)).acts.length : ℝ) ≤ (m : ℝ) ^ (2 + 3 * P.σ)} ∩
      ({z | ∀ b ∈ (cutRec m (p, z.1) (tH w z.2 ev)).acts, ∀ k ≤ 2 ^ lastLevel P.B (cutBox m hm (p, z.1)).s, q ≤ |b.t - tplane (cutBox m hm (p, z.1)) (lastLevel P.B (cutBox m hm (p, z.1)).s) k|} ∩
      {z | ∀ f, ((gaps (((cutRec m (p, z.1) (tH w z.2 ev)).acts.filter fun b => b.f = f).map (·.t))).map fun g => logp (q / g)).sum ≤ (m : ℝ) ^ P.σ * (a ^ 2 * (m : ℝ) ^ 3) / m}))))) := by
    ext z; simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
      rw [Finset.sum_filter] at h3 h4
      exact ⟨h1, h2, by convert h3, h4, h5, h6, h7⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨h1, h2, ?_, ?_, h5, h6, h7⟩ <;> rw [Finset.sum_filter]
      · convert h3
      · exact h4
  rw [e]
  refine .inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ ?_)))))
  · exact measurableSet_le (all_sum hQ P.B (f := fun T z => _) fun T => ((width_meas hQ T).pow_const _).mul (hf_meas ((flux_dm hT hQ h P T).measb.div ((width_meas hQ T).pow_const _)))) measurable_const
  · refine (hQ.lev P.B).set (p := fun J z => ∀ T ∈ (Finset.range (J + 1)).biUnion tilesAt, Bad P P.h₀ (cutBox m hm (p, z.1)) (cutRec m (p, z.1) (tH w z.2 ev)) T → T.width (cutBox m hm (p, z.1)) < (m : ℝ) ^ (1 - 14 * P.σ)) fun J => ?_
    simp only [← Finset.mem_toList (s := (Finset.range (J + 1)).biUnion tilesAt)]
    exact ms_forall_list _ fun T => ms_imp (bad_ms hT hQ h P _ T) (measurableSet_lt (width_meas hQ T) measurable_const)
  · exact measurableSet_le (all_sum hQ P.B (f := fun T z => _) fun T => .ite (bad_ms hT hQ h P _ T) ((width_meas hQ T).pow_const _) measurable_const) measurable_const
  · refine measurableSet_le (all_sum hQ P.B (f := fun T z => _) fun T => .ite (measurableSet_le (width_meas hQ T) measurable_const)
      ((width_meas hQ T).mul (measurable_const.max (((KP_dm hT hQ h T).comp fun n => (n : ℝ)).measb.sub ((measurable_const.mul (hQ.s.pow_const _)).mul ((width_meas hQ T).pow_const _))))) measurable_const) measurable_const
  · simp only [h.acts, List.length_map]; exact .const _
  · exact ms_acts h (p := fun b z => ∀ k ≤ 2 ^ lastLevel P.B (cutBox m hm (p, z.1)).s, q ≤ |b.t - tplane (cutBox m hm (p, z.1)) (lastLevel P.B (cutBox m hm (p, z.1)).s) k|) fun b =>
      ms_all_nat (p := fun n i z => q ≤ |(evA (TT' m z) b).t - tplane (cutBox m hm (p, z.1)) n i|) (hQ.lev P.B) fun n i => measurableSet_le measurable_const (abs_m ((evA_t hT b).sub (tpl_meas hQ n i)))
  · rw [Set.setOf_forall]
    refine .iInter fun f => measurableSet_le ?_ measurable_const
    have ef : ∀ z : ZT k, ((cutRec m (p, z.1) (tH w z.2 ev)).acts.filter fun b => b.f = f).map (·.t) = (((List.finRange k).flatMap fun i => symC m p i (ev i)).filter fun b => b.f = f).map fun b => (evA (TT' m z) b).t := fun z => by
      rw [h.acts, List.filter_map, List.map_map]
      have : ((fun b : Action => decide (b.f = f)) ∘ evA (TT' m z)) = fun b => decide (b.f = f) := by funext b; simp
      rw [this]; rfl
    simp only [ef]
    generalize (((List.finRange k).flatMap fun i => symC m p i (ev i)).filter fun b => b.f = f) = l
    refine FH.P.gaps_meas ?_ (f := fun g => logp (q / g)) (measurable_const.max (Real.measurable_log.comp (measurable_const.div measurable_id)))
    have t := FH.P.Tame.of (l.map fun b => ((fun z : ZT k => (evA (TT' m z) b).t), ())) fun i hi => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hi; exact evA_t hT b
    have et : (fun z : ZT k => (l.map fun b => (evA (TT' m z) b).t).map fun t => (t, ())) = FH.P.evL (l.map fun b => ((fun z : ZT k => (evA (TT' m z) b).t), ())) := by
      funext z; unfold FH.P.evL; rw [List.map_map, List.map_map]; rfl
    rw [et]; exact t
theorem cur_meas (P : Params) (i : Fin 3) : Measurable fun ts : Fin k → ℝ => curT P m (tH w ts ev) i := by
  have oc : Measurable fun ts : Fin k → ℝ => occupation (cubeBox (m / b₀)) w ((tH w ts ev).timed m) := by
    simp only [timed_eq]
    exact (sort_dm (T := fun ts : Fin k → ℝ => ts) measurable_id (symT m ev)).meas (G := fun l ts => occupation (cubeBox (m / b₀)) w (l.map (evT ts))) fun l => occ_meas _ w l
  have di : ∀ (φ : FreeEvent → ℝ), Measurable fun ts : Fin k → ℝ => ((tH w ts ev).2.map fun e => φ e.2).sum := fun φ => by
    have : ∀ ts : Fin k → ℝ, ((tH w ts ev).2.map fun e => φ e.2).sum = ((List.finRange k).map fun i => φ (ev i)).sum := fun ts => by rw [tH2, List.map_map]; rfl
    simp only [this]; exact measurable_const
  unfold curT
  fin_cases i
  · exact di fun e => match e with | .move _ h' a _ a' _ => if h' = true then ((a.n - a'.n : ℤ) : ℝ) else 0 | .pin .. => 0
  · exact di fun e => match e with | .move _ h' a _ a' _ => if h' = false then ((a.n - a'.n : ℤ) : ℝ) else 0 | .pin .. => 0
  · exact oc.sub measurable_const
theorem ev10_ms (P : Params) (cp C' M₀ a : ℝ) (u : V3_D) : MeasurableSet {ts : Fin k → ℝ | Ev10 P cp C' M₀ a m u (tH w ts ev)} := by
  have v : ∀ i, Measurable fun ts : Fin k → ℝ => velT P a m (tH w ts ev) i := fun i => (cur_meas m w ev P i).div_const _
  refine (measurableSet_le (g := fun ts : Fin k → ℝ => dot3_D u (velT P a m (tH w ts ev))) measurable_const ?_).inter (measurableSet_le (f := fun ts : Fin k → ℝ => Real.sqrt (V3_D.sq (velT P a m (tH w ts ev)))) (Real.continuous_sqrt.measurable.comp ?_) measurable_const)
  · unfold dot3_D; exact Finset.measurable_sum _ fun i _ => measurable_const.mul (v i)
  · unfold V3_D.sq; exact Finset.measurable_sum _ fun i _ => (v i).pow_const 2
/-- the cyclic gap clause of D.10.3 -/
def GapSum (P : Params) (a : ℝ) (m : ℕ) (y : Site × ℝ) (h : THist) : Prop :=
  ((h.2.filter fun e => !(cutActs m y e).isEmpty).map fun e =>
    ((h.2.filter fun e' => decide (e'.1 ≠ e.1)).map fun e' => logp (qpr P m / |liftR m (e.1 - m / 2) e'.1 - e.1|)).foldr max 0).sum ≤ (m : ℝ) ^ P.σ * (a ^ 2 * (m : ℝ) ^ 3) / m
theorem foldr_meas {β : Type*} (l : List β) {f : β → Z → ℝ} (h : ∀ b, Measurable (f b)) : Measurable fun z => (l.map fun b => f b z).foldr max 0 := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih => exact (h a).max ih
def gI (q : ℝ) (m : ℕ) (i : Fin k) (ts : Fin k → ℝ) (j : Fin k) : ℝ := logp (q / |liftR m (ts i - m / 2) (ts j) - ts i|)
theorem gI_meas (q : ℝ) (i j : Fin k) : Measurable fun z : ZT k => gI q m i z.2 j := by
  have ti : ∀ i, Measurable fun z : ZT k => z.2 i := fun i => (measurable_pi_apply i).comp measurable_snd
  exact measurable_const.max (Real.measurable_log.comp (measurable_const.div (abs_m ((liftR_meas m ((ti i).sub_const _) (ti j)).sub (ti i)))))
theorem gap_eq (P : Params) (y : Site × ℝ) (ts : Fin k → ℝ) : (((tH w ts ev).2.filter fun e => !(cutActs m y e).isEmpty).map fun e =>
    (((tH w ts ev).2.filter fun e' => decide (e'.1 ≠ e.1)).map fun e' => logp (qpr P m / |liftR m (e.1 - m / 2) e'.1 - e.1|)).foldr max 0) =
    ((List.finRange k).filter fun i => !(symC m y.1 i (ev i)).isEmpty).map fun i => (((List.finRange k).filter fun j => decide (ts j ≠ ts i)).map fun j => gI (qpr P m) m i ts j).foldr max 0 := by
  rw [tH2, List.filter_map, List.map_map]
  have e1 : ((fun e : ℝ × FreeEvent => !(cutActs m y e).isEmpty) ∘ fun i => (ts i, ev i)) = fun i => !(symC m y.1 i (ev i)).isEmpty := by
    funext i; simp only [Function.comp]; rw [show y = (y.1, y.2) from rfl, cutActs_eq]; cases symC m y.1 i (ev i) <;> rfl
  rw [e1]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp]
  rw [List.filter_map, List.map_map]; rfl
theorem gap_msT (P : Params) (a : ℝ) : MeasurableSet {z : ZT k | GapSum P a m (p, z.1) (tH w z.2 ev)} := by
  have ti : ∀ i, Measurable fun z : ZT k => z.2 i := fun i => (measurable_pi_apply i).comp measurable_snd
  unfold GapSum
  simp only [gap_eq]
  refine measurableSet_le ?_ measurable_const
  refine meas_list_sum _ (f := fun i (z : ZT k) => (((List.finRange k).filter fun j => decide (z.2 j ≠ z.2 i)).map fun j => gI (qpr P m) m i z.2 j).foldr max 0) fun i => ?_
  have d : Dm fun z : ZT k => (List.finRange k).filter fun j => decide (z.2 j ≠ z.2 i) := Dm.lfilter _ (p := fun (z : ZT k) (j : Fin k) => z.2 j ≠ z.2 i) fun j => (measurableSet_eq_fun (ti j) (ti i)).compl
  exact d.meas (G := fun l z => (l.map fun j => gI (qpr P m) m i z.2 j).foldr max 0) fun l => foldr_meas l fun j => gI_meas m _ i j
/-- the good event of D.10.3 -/
def GoodT (P : Params) (cp C' M₀ CH a : ℝ) (m : ℕ) (hm : 0 < m) (u : V3_D) (y : Site × ℝ) (h : THist) : Prop :=
  Ev10 P cp C' M₀ a m u h ∧ FaceBounds P CH a m (qpr P m) (cutBox m hm y) (cutRec m y h) ∧ GapSum P a m y h
/-- **measurable in the phase and the times** -/
theorem good_ms (P : Params) (cp C' M₀ CH a : ℝ) (u : V3_D) : MeasurableSet {z : ZT k | GoodT P cp C' M₀ CH a m hm u (p, z.1) (tH w z.2 ev)} :=
  (measurable_snd (ev10_ms m w ev P cp C' M₀ a u)).inter ((fb_ms m hm p w ev P CH a _).inter (gap_msT m p w ev P a))
end
end FH.KQ
#print axioms FH.KQ.good_ms
