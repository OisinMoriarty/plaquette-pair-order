/-
FH.PA_Vac: **test of the definite path model**: the measure `μ_∅` and the density `w` of `pm` (FH.PA_PM) give the ordinary partition function. `vac`: at real fields the vacuum term of (C5) at `U = 0`, `∫ w_y dμ_∅`, is `FHG.Zper` at zero
potential, hence (`vac_pure`) the trace of the exponential of the pure generator. So the definition of `pm` is not empty, and the case "no primitives, no potential" of `Zrep = ZexP` is proved. No axioms, no `sorry`.
-/
import FH.PA_F0
import FH.P_All
open MeasureTheory FH.C FH.AR FH.HX.Pm
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PA
variable {d : ℕ} [NeZero d]

/-! ## events -/
lemma tp_pt (i : Pl d) : tp d (pt i) = i := by
  have h1 := i.1.2; have h2 := i.2.2
  ext
  · show (((i.1.1 : ℤ)) % d).toNat = i.1.1; rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
  · show (((i.2.1 : ℤ)) % d).toNat = i.2.1; rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
lemma pt_tp (x : Site) : pt (tp d x) = FHG.redT d x := by
  have := NeZero.pos d
  have h1 := Int.emod_nonneg x.1 (b := d) (by omega); have h2 := Int.emod_nonneg x.2 (b := d) (by omega)
  ext
  · show (((x.1 % d).toNat : ℕ) : ℤ) = x.1 % d; omega
  · show (((x.2 % d).toNat : ℕ) : ℤ) = x.2 % d; omega
lemma tun_uo (e : EvT d) : FHG.tunits d e.1 = (uo (Sum.inl e : Ac d)).map fun u => ⟨pt u.1, u.2.1, u.2.2⟩ := by
  unfold FHG.tunits uo; rw [List.map_map]; refine List.map_congr_left fun u _ => ?_
  simp only [Function.comp, pt_tp]
def fnd (us : List (Pl d × Letter × Letter)) (x : Pl d) : Option (Letter × Letter) := (us.find? fun u => decide (u.1 = x)).map (·.2)
lemma run_us : ∀ (us : List (Pl d × Letter × Letter)), (us.map Prod.fst).Nodup → ∀ w : Word, (runUnits (us.map fun u => ⟨pt u.1, u.2.1, u.2.2⟩) w).map (res d) =
    if ∀ x p, fnd us x = some p → res d w x = p.1 then some fun x => (fnd us x).elim (res d w x) Prod.snd else none
  | [], _, w => by simp [runUnits, fnd]
  | u :: us, hn, w => by
    rw [List.map_cons, List.nodup_cons] at hn
    have f1 : ∀ x, fnd (u :: us) x = if u.1 = x then some u.2 else fnd us x := fun x => by
      unfold fnd; rw [List.find?_cons]; by_cases h : u.1 = x <;> simp [h]
    have f2 : fnd us u.1 = none := by
      unfold fnd; rw [Option.map_eq_none_iff, List.find?_eq_none]; intro v hv h
      exact hn.1 (List.mem_map.2 ⟨v, hv, by simpa using h⟩)
    rw [List.map_cons]; unfold runUnits
    rw [app_pt]
    by_cases h : res d w u.1 = u.2.1
    · rw [if_pos h, Option.bind_some, run_us us hn.2, res_up]
      refine if_congr ?_ (congrArg some (funext fun x => ?_)) rfl
      · constructor
        · intro H x p hp; rw [f1] at hp; split_ifs at hp with k
          · subst k; obtain rfl := Option.some.inj hp; exact h
          · have := H x p hp; rwa [Function.update_of_ne (Ne.symm k)] at this
        · intro H x p hp
          have k : x ≠ u.1 := fun k => by rw [k, f2] at hp; cases hp
          rw [Function.update_of_ne k]; exact H x p (by rw [f1, if_neg (Ne.symm k)]; exact hp)
      · rw [f1]; split_ifs with k
        · subst k; rw [f2]; simp
        · rw [Function.update_of_ne (Ne.symm k)]
    · rw [if_neg h, Option.bind_none, if_neg fun H => h (H u.1 u.2 (by rw [f1, if_pos rfl]))]; rfl
lemma nodup_ev (h2 : 2 ≤ d) (e : EvT d) : ((uo (Sum.inl e : Ac d)).map Prod.fst).Nodup := by
  obtain ⟨e, he⟩ := e
  cases e with
  | pin x a a' => simp [uo, FreeEvent.units]
  | move x h a b a' b' =>
    simp only [uo, FreeEvent.units, List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    intro E
    have E' := congrArg pt E
    rw [pt_tp, pt_tp] at E'
    have a : ∀ z : ℤ, (z + 1) % (d:ℤ) ≠ z % d := fun z hz => by
      have := (Int.emod_emod_of_dvd z (dvd_refl (d:ℤ))); have := Int.emod_emod_of_dvd
      have h3 : (d:ℤ) ∣ (z + 1) - z := Int.ModEq.dvd (Eq.symm hz)
      rw [add_sub_cancel_left] at h3
      have := Int.le_of_dvd one_pos h3; omega
    cases h
    · have := congrArg Prod.snd E'; simp only [FHG.redT, nbr] at this; exact a _ this.symm
    · have := congrArg Prod.fst E'; simp only [FHG.redT, nbr] at this; exact a _ this.symm
lemma fT_tu (h2 : 2 ≤ d) (e : EvT d) (α : KT d) : fT e.1 α =
    if ∀ x p, tu (Sum.inl e : Ac d) x = some p → α x = p.1 then some fun x => (tu (Sum.inl e : Ac d) x).elim (α x) Prod.snd else none := by
  unfold fT; rw [tun_uo, run_us _ (nodup_ev h2 e), res_perW]; rfl

/-! ## the path -/
/-- the history with events `ev` at times `ts` -/
def hs (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → EvT d) (α : KT d) : Hs d := ⟨⟨n, α, fun i => Sum.inl (ev i)⟩, ts⟩
open Classical in
/-- last letter at `x` after the events at times in `Dq` -/
def Wq (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → EvT d) (α : KT d) (Dq : ℝ → Prop) (x : Pl d) : Letter :=
  let S := Finset.univ.filter fun i => Dq (ts i) ∧ (tu (Sum.inl (ev i) : Ac d) x).isSome = true
  if h : S.Nonempty then ((tu (Sum.inl (ev (S.max' h)) : Ac d) x).getD (.e, .e)).2 else α x
lemma vl_Wq (n ts ev) (α : KT d) (x t) : vl (hs n ts ev α) x t = Wq n ts ev α (· ≤ t) x := by unfold vl Wq hs; congr!
lemma vm_Wq (n ts ev) (α : KT d) (x t) : vm (hs n ts ev α) x t = Wq n ts ev α (· < t) x := by unfold vm Wq hs; congr!
lemma Wq_max {n ts ev} {α : KT d} {Dq x} (i : Fin n) (h1 : Dq (ts i)) (h2 : (tu (Sum.inl (ev i) : Ac d) x).isSome = true)
    (h : ∀ j, Dq (ts j) → (tu (Sum.inl (ev j) : Ac d) x).isSome = true → j ≤ i) : Wq n ts ev α Dq x = ((tu (Sum.inl (ev i) : Ac d) x).getD (.e, .e)).2 := by
  classical
  unfold Wq; dsimp only
  have ne : (Finset.univ.filter fun i => Dq (ts i) ∧ (tu (Sum.inl (ev i) : Ac d) x).isSome = true).Nonempty := ⟨i, by simp [h1, h2]⟩
  rw [dif_pos ne]
  have : (Finset.univ.filter fun i => Dq (ts i) ∧ (tu (Sum.inl (ev i) : Ac d) x).isSome = true).max' ne = i :=
    le_antisymm (Finset.max'_le _ _ _ fun j hj => by have := (Finset.mem_filter.1 hj).2; exact h j this.1 this.2) (Finset.le_max' _ _ (by simp [h1, h2]))
  rw [this]
lemma Wq_none {n ts ev} {α : KT d} {Dq x} (h : ∀ j, Dq (ts j) → (tu (Sum.inl (ev j) : Ac d) x).isSome = true → False) : Wq n ts ev α Dq x = α x := by
  classical
  unfold Wq; dsimp only
  refine dif_neg fun ⟨j, hj⟩ => ?_
  have := (Finset.mem_filter.1 hj).2; exact h j this.1 this.2
open Classical in
lemma Wq_succ (n) (ts : Fin (n+1) → ℝ) (ev : Fin (n+1) → EvT d) (α : KT d) (Dq x) : Wq (n+1) ts ev α Dq x =
    if Dq (ts (Fin.last n)) then (tu (Sum.inl (ev (Fin.last n)) : Ac d) x).elim (Wq n (Fin.init ts) (Fin.init ev) α Dq x) Prod.snd else Wq n (Fin.init ts) (Fin.init ev) α Dq x := by
  have key : ¬ (Dq (ts (Fin.last n)) ∧ (tu (Sum.inl (ev (Fin.last n)) : Ac d) x).isSome = true) → Wq (n+1) ts ev α Dq x = Wq n (Fin.init ts) (Fin.init ev) α Dq x := fun k => by
    by_cases ne : (Finset.univ.filter fun i : Fin n => Dq (Fin.init ts i) ∧ (tu (Sum.inl (Fin.init ev i) : Ac d) x).isSome = true).Nonempty
    · set i := (Finset.univ.filter fun i : Fin n => Dq (Fin.init ts i) ∧ (tu (Sum.inl (Fin.init ev i) : Ac d) x).isSome = true).max' ne with hi
      have hm := (Finset.mem_filter.1 (Finset.max'_mem _ ne)).2; rw [← hi] at hm
      have hl : ∀ j : Fin n, Dq (Fin.init ts j) → (tu (Sum.inl (Fin.init ev j) : Ac d) x).isSome = true → j ≤ i := fun j a b => Finset.le_max' _ _ (by simp [a, b])
      rw [Wq_max i hm.1 hm.2 hl]
      refine Wq_max (ts := ts) (ev := ev) i.castSucc hm.1 hm.2 fun j => Fin.lastCases (fun a b => absurd ⟨a, b⟩ k) (fun j a b => ?_) j
      exact Fin.castSucc_le_castSucc_iff.2 (hl j a b)
    · have hl : ∀ j : Fin n, Dq (Fin.init ts j) → (tu (Sum.inl (Fin.init ev j) : Ac d) x).isSome = true → False := fun j a b => ne ⟨j, by simp [a, b]⟩
      rw [Wq_none hl]
      exact Wq_none fun j => Fin.lastCases (fun a b => k ⟨a, b⟩) (fun j a b => hl j a b) j
  by_cases h1 : Dq (ts (Fin.last n))
  · rw [if_pos h1]
    cases h2 : tu (Sum.inl (ev (Fin.last n)) : Ac d) x with
    | none => exact key fun h => by rw [h2] at h; simp at h
    | some p => rw [Wq_max (Fin.last n) h1 (by rw [h2]; rfl) fun j _ _ => Fin.le_last j, h2]; rfl
  · rw [if_neg h1]; exact key fun h => h1 h.1
lemma Wq_zero (ts ev) (α : KT d) (Dq x) : Wq 0 ts ev α Dq x = α x := Wq_none fun j => j.elim0
lemma Wq_congr {n ts ev} {α : KT d} {D1 D2 : ℝ → Prop} {x} (h : ∀ i : Fin n, D1 (ts i) ↔ D2 (ts i)) : Wq n ts ev α D1 x = Wq n ts ev α D2 x := by
  classical
  by_cases ne : (Finset.univ.filter fun i : Fin n => D2 (ts i) ∧ (tu (Sum.inl (ev i) : Ac d) x).isSome = true).Nonempty
  · set i := (Finset.univ.filter fun i : Fin n => D2 (ts i) ∧ (tu (Sum.inl (ev i) : Ac d) x).isSome = true).max' ne with hi
    have hm := (Finset.mem_filter.1 (Finset.max'_mem _ ne)).2; rw [← hi] at hm
    have hl : ∀ j : Fin n, D2 (ts j) → (tu (Sum.inl (ev j) : Ac d) x).isSome = true → j ≤ i := fun j a b => Finset.le_max' _ _ (by simp [a, b])
    rw [Wq_max i hm.1 hm.2 hl, Wq_max i ((h i).2 hm.1) hm.2 fun j a b => hl j ((h j).1 a) b]
  · have hl : ∀ j : Fin n, D2 (ts j) → (tu (Sum.inl (ev j) : Ac d) x).isSome = true → False := fun j a b => ne ⟨j, by simp [a, b]⟩
    rw [Wq_none hl, Wq_none fun j a b => hl j ((h j).1 a) b]
/-- consistency -/
def Cn (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → EvT d) (α : KT d) : Prop := ∀ i x p, tu (Sum.inl (ev i) : Ac d) x = some p → Wq n ts ev α (· < ts i) x = p.1
lemma init_mono {n} {ts : Fin (n+1) → ℝ} (h : StrictMono ts) : StrictMono (Fin.init ts : Fin n → ℝ) := fun i j k => h (Fin.castSucc_lt_castSucc_iff.2 k)
lemma Cn_succ {n} {ts : Fin (n+1) → ℝ} (h : StrictMono ts) (ev : Fin (n+1) → EvT d) (α : KT d) : Cn (n+1) ts ev α ↔
    Cn n (Fin.init ts) (Fin.init ev) α ∧ ∀ x p, tu (Sum.inl (ev (Fin.last n)) : Ac d) x = some p → Wq n (Fin.init ts) (Fin.init ev) α (fun _ => True) x = p.1 := by
  have a : ∀ x, Wq (n+1) ts ev α (· < ts (Fin.last n)) x = Wq n (Fin.init ts) (Fin.init ev) α (fun _ => True) x := fun x => by
    rw [Wq_succ, if_neg (lt_irrefl _)]; exact Wq_congr fun i => iff_true_intro (h (Fin.castSucc_lt_last i))
  have b : ∀ (i : Fin n) x, Wq (n+1) ts ev α (· < ts i.castSucc) x = Wq n (Fin.init ts) (Fin.init ev) α (· < Fin.init ts i) x := fun i x => by
    rw [Wq_succ, if_neg (not_lt.2 (h (Fin.castSucc_lt_last i)).le)]; rfl
  unfold Cn
  constructor
  · exact fun H => ⟨fun i x p hp => by rw [← b]; exact H i.castSucc x p hp, fun x p hp => by rw [← a]; exact H _ x p hp⟩
  · rintro ⟨H1, H2⟩ i
    refine Fin.lastCases (fun x p hp => ?_) (fun i x p hp => ?_) i
    · rw [a]; exact H2 x p hp
    · rw [b]; exact H1 i x p hp
open Classical in
/-- the state of the recursion is the last letter -/
theorem rn_Wq (h2 : 2 ≤ d) : ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → EvT d) (α : KT d), StrictMono ts →
    rn (fun e : EvT d => fT e.1) n ev α = if Cn n ts ev α then some (Wq n ts ev α fun _ => True) else none
  | 0, ts, ev, α, _ => by
    rw [if_pos (show Cn 0 ts ev α from fun i => i.elim0)]; unfold rn; exact congrArg some (funext fun x => (Wq_zero ts ev α _ x).symm)
  | n+1, ts, ev, α, h => by
    unfold rn; rw [rn_Wq h2 n (Fin.init ts) (Fin.init ev) α (init_mono h)]
    simp only [Cn_succ h]
    by_cases c : Cn n (Fin.init ts) (Fin.init ev) α
    · rw [if_pos c, Option.bind_some, fT_tu h2]
      refine if_congr (by simp only [c, true_and]) (congrArg some (funext fun x => ?_)) rfl
      rw [Wq_succ, if_pos trivial]
    · rw [if_neg c, if_neg fun k => c k.1]; rfl
lemma Wq_meas : ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → EvT d) (α : KT d) (x), Measurable fun t : ℝ => ((Wq n ts ev α (· ≤ t) x).n : ℝ)
  | 0, ts, ev, α, x => by simp only [Wq_zero]; exact measurable_const
  | n+1, ts, ev, α, x => by
    classical
    simp only [Wq_succ]
    have m := Wq_meas n (Fin.init ts) (Fin.init ev) α x
    have : (fun t : ℝ => (((if ts (Fin.last n) ≤ t then (tu (Sum.inl (ev (Fin.last n)) : Ac d) x).elim (Wq n (Fin.init ts) (Fin.init ev) α (· ≤ t) x) Prod.snd else Wq n (Fin.init ts) (Fin.init ev) α (· ≤ t) x)).n : ℝ)) =
        fun t => if ts (Fin.last n) ≤ t then (tu (Sum.inl (ev (Fin.last n)) : Ac d) x).elim ((Wq n (Fin.init ts) (Fin.init ev) α (· ≤ t) x).n : ℝ) fun p => (p.2.n : ℝ) else ((Wq n (Fin.init ts) (Fin.init ev) α (· ≤ t) x).n : ℝ) := by
      funext t; split_ifs
      · cases tu (Sum.inl (ev (Fin.last n)) : Ac d) x <;> rfl
      · rfl
    rw [this]
    refine Measurable.ite measurableSet_Ici ?_ m
    cases tu (Sum.inl (ev (Fin.last n)) : Ac d) x with
    | none => exact m
    | some p => exact measurable_const
lemma n_bd (a : Letter) : |(a.n : ℝ)| ≤ 2 := by cases a <;> norm_num [Letter.n]
lemma Wq_int (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → EvT d) (α : KT d) (x) (a b : ℝ) : IntervalIntegrable (fun t : ℝ => ((Wq n ts ev α (· ≤ t) x).n : ℝ)) volume a b :=
  (intervalIntegrable_const (c := (2:ℝ))).mono_fun' (Wq_meas n ts ev α x).aestronglyMeasurable (Filter.Eventually.of_forall fun t => n_bd _)
/-- occupation -/
theorem oc_Wq (h2 : 2 ≤ d) : ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → EvT d) (α : KT d) (T : ℝ), StrictMono ts → (∀ i, 0 < ts i ∧ ts i < T) → 0 ≤ T → Cn n ts ev α →
    ∑ x, ∫ t in (0:ℝ)..T, ((Wq n ts ev α (· ≤ t) x).n : ℝ) = oc cn (fun e : EvT d => fT e.1) n ts ev α T
  | 0, ts, ev, α, T, _, _, _, _ => by
    simp only [Wq_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; unfold oc cn; rw [Finset.mul_sum]
  | n+1, ts, ev, α, T, h, hT, T0, c => by
    have c' := (Cn_succ h ev α).1 c
    have l := hT (Fin.last n)
    have I1 : ∀ x, ∫ t in (0:ℝ)..ts (Fin.last n), ((Wq (n+1) ts ev α (· ≤ t) x).n : ℝ) = ∫ t in (0:ℝ)..ts (Fin.last n), ((Wq n (Fin.init ts) (Fin.init ev) α (· ≤ t) x).n : ℝ) := fun x => by
      refine intervalIntegral.integral_congr_ae ?_
      have : ∀ᵐ t : ℝ, t ≠ ts (Fin.last n) := by simp [ae_iff, measure_singleton]
      filter_upwards [this] with t ht hm
      rw [Set.uIoc_of_le l.1.le] at hm
      rw [Wq_succ, if_neg (not_le.2 (lt_of_le_of_ne hm.2 ht))]
    have I2 : ∀ x, ∫ t in ts (Fin.last n)..T, ((Wq (n+1) ts ev α (· ≤ t) x).n : ℝ) = (T - ts (Fin.last n)) * ((Wq (n+1) ts ev α (fun _ => True) x).n : ℝ) := fun x => by
      rw [intervalIntegral.integral_congr (g := fun _ => ((Wq (n+1) ts ev α (fun _ => True) x).n : ℝ))]
      · simp
      · intro t ht; rw [Set.uIcc_of_le l.2.le] at ht
        have : Wq (n+1) ts ev α (· ≤ t) x = Wq (n+1) ts ev α (fun _ => True) x := Wq_congr fun i => iff_true_intro ((h.monotone (Fin.le_last i)).trans ht.1)
        simp only [this]
    have ih := oc_Wq h2 n (Fin.init ts) (Fin.init ev) α (ts (Fin.last n)) (init_mono h) (fun i => ⟨(hT i.castSucc).1, h (Fin.castSucc_lt_last i)⟩) l.1.le c'.1
    unfold oc
    rw [← ih, rn_Wq h2 (n+1) ts ev α h, if_pos c]
    show _ = (T - ts (Fin.last n)) * (∑ x, _) + _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals (Wq_int (n+1) ts ev α x 0 (ts (Fin.last n))) (Wq_int (n+1) ts ev α x _ T), I1, I2, add_comm]

/-! ## the measure -/
lemma emb_mk {ι : Type} {β : ι → Type} [∀ i, MeasurableSpace (β i)] (i : ι) : MeasurableEmbedding (Sigma.mk i : β i → Σ i, β i) where
  injective := sigma_mk_injective
  measurable := fun s hs => (MeasurableSpace.measurableSet_iInf.1 hs) i
  measurableSet_image' := fun s hs => by
    refine MeasurableSpace.measurableSet_iInf.2 fun j => ?_
    show MeasurableSet (Sigma.mk j ⁻¹' (Sigma.mk i '' s))
    by_cases h : j = i
    · subst h; rwa [Set.preimage_image_eq _ sigma_mk_injective]
    · convert MeasurableSet.empty (α := β j)
      ext z; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
      rintro ⟨w, -, e⟩; exact h (congrArg Sigma.fst e).symm
lemma srt_hs {n} {ts : Fin n → ℝ} (h : StrictMono ts) (ev : Fin n → EvT d) (α : KT d) : srt α ((List.ofFn fun i => (ts i, (Sum.inl (ev i) : Ac d))) ++ unl ∅) = hs n ts ev α := by
  have e0 : unl (∅ : Finset (Mrk d)) = [] := by simp [unl]
  have e1 : (List.ofFn fun i => (ts i, (Sum.inl (ev i) : Ac d))).mergeSort (fun a b => decide (a.1 ≤ b.1)) = List.ofFn fun i => (ts i, (Sum.inl (ev i) : Ac d)) := by
    refine List.mergeSort_of_sorted ?_
    rw [List.pairwise_ofFn]; intro i j k; simpa using (h k).le
  let Φ : (Σ n, Fin n → ℝ × Ac d) → Hs d := fun p => ⟨⟨p.1, α, fun i => (p.2 i).2⟩, fun i => (p.2 i).1⟩
  have e2 : (⟨(List.ofFn fun i => (ts i, (Sum.inl (ev i) : Ac d))).length, (List.ofFn fun i => (ts i, (Sum.inl (ev i) : Ac d))).get⟩ : Σ n, Fin n → ℝ × Ac d) = ⟨n, fun i => (ts i, Sum.inl (ev i))⟩ :=
    List.equivSigmaTuple.apply_symm_apply ⟨n, fun i => (ts i, (Sum.inl (ev i) : Ac d))⟩
  unfold srt; rw [e0, List.append_nil]; dsimp only; rw [e1]
  exact congrArg Φ e2
/-- one component of `muT` -/
lemma comp_int {n : ℕ} (ev : Fin n → EvT d) (α : KT d) {T : ℝ} {s : Set (Hs d)} {ρ F : Hs d → ℝ≥0∞} {p : Prop} [Decidable p] {ρ' F' : (Fin n → ℝ) → ℝ≥0∞} (mρ : Measurable ρ') (mF : Measurable F')
    (hp : ∀ ts ∈ Simp n T, hs n ts ev α ∈ s ↔ p) (h1 : p → ∀ ts ∈ Simp n T, ρ (hs n ts ev α) = ρ' ts) (h2 : p → ∀ ts ∈ Simp n T, F (hs n ts ev α) = F' ts) :
    ∫⁻ ω, F ω ∂((((volume : Measure (Fin n → ℝ)).restrict (Simp n T)).map fun t => srt α ((List.ofFn fun i => (t i, (Sum.inl (ev i) : Ac d))) ++ unl ∅)).restrict s).withDensity ρ =
      ∫⁻ ts in Simp n T, if p then ρ' ts * F' ts else 0 := by
  set ν := (volume : Measure (Fin n → ℝ)).restrict (Simp n T)
  have em : MeasurableEmbedding fun ts => hs n ts ev α := emb_mk (β := fun c : (Σ n : ℕ, (Pl d → Letter) × (Fin n → Ac d)) => Fin c.1 → ℝ) ⟨n, α, fun i => Sum.inl (ev i)⟩
  have e1 : ν.map (fun t => srt α ((List.ofFn fun i => (t i, (Sum.inl (ev i) : Ac d))) ++ unl ∅)) = ν.map fun ts => hs n ts ev α :=
    Measure.map_congr ((ae_restrict_iff' (simp_meas n T)).2 (Filter.Eventually.of_forall fun ts ht => srt_hs ht.2 ev α))
  rw [e1, em.restrict_map]
  by_cases k : p
  · have e2 : ν.restrict ((fun ts => hs n ts ev α) ⁻¹' s) = ν := Measure.restrict_eq_self_of_ae_mem ((ae_restrict_iff' (simp_meas n T)).2 (Filter.Eventually.of_forall fun ts ht => (hp ts ht).2 k))
    have e3 : (ν.map fun ts => hs n ts ev α).withDensity ρ = (ν.withDensity ρ').map fun ts => hs n ts ev α := by
      ext u hu
      rw [withDensity_apply _ hu, em.restrict_map, em.lintegral_map, em.map_apply, withDensity_apply _ (em.measurable hu)]
      refine lintegral_congr_ae (ae_restrict_of_ae ((ae_restrict_iff' (simp_meas n T)).2 (Filter.Eventually.of_forall fun ts ht => h1 k ts ht)))
    rw [e2, e3, em.lintegral_map]
    have e4 : ∫⁻ ts, F (hs n ts ev α) ∂ν.withDensity ρ' = ∫⁻ ts, F' ts ∂ν.withDensity ρ' :=
      lintegral_congr_ae ((withDensity_absolutelyContinuous ν ρ').ae_le ((ae_restrict_iff' (simp_meas n T)).2 (Filter.Eventually.of_forall fun ts ht => h2 k ts ht)))
    rw [e4, lintegral_withDensity_eq_lintegral_mul _ mρ mF]
    simp only [if_pos k]; rfl
  · have e2 : ν.restrict ((fun ts => hs n ts ev α) ⁻¹' s) = 0 := by
      rw [Measure.restrict_eq_zero, measure_eq_zero_iff_ae_notMem]
      exact (ae_restrict_iff' (simp_meas n T)).2 (Filter.Eventually.of_forall fun ts ht h => k ((hp ts ht).1 h))
    simp [e2, if_neg k]
lemma ta_rt (P : Params) (y : FHG.Fld) (g : ℝ) (e : EvT d) : ta y.hor (FH.W.cx y) (Sum.inl e : Ac d) = ((Real.exp (dsp y e.1) * (1 + y.s * FHG.skw y.hor e.1) : ℝ) : ℂ) := by
  have : (FH.W.cx y 0 * dpl true e.1 + FH.W.cx y 1 * dpl false e.1 : ℂ) = ((dsp y e.1 : ℝ) : ℂ) := by
    show ((y.b1 : ℂ) * _ + (y.b2 : ℂ) * _) = _
    cases e.1 with
    | pin x a a' => simp [dpl, dsp]
    | move x h a b a' b' => cases h <;> simp [dpl, dsp]
  show Complex.exp (FH.W.cx y 0 * dpl true e.1 + FH.W.cx y 1 * dpl false e.1) * (1 + (y.s : ℂ) * FHG.skw y.hor e.1) = _
  rw [this]; push_cast; rfl
set_option maxHeartbeats 1000000 in
open Classical in
/-- **the vacuum term of (C5) for the definite path model** -/
theorem vac (h2 : 2 ≤ d) {J : ℕ} [NeZero J] (P : Params) {g : ℝ} (hg : 0 ≤ g) (y : FHG.Fld) (hs' : |y.s| ≤ 1 / 2) :
    ∫⁻ ω, FHG.er ((pm P y.hor d J).w (FH.W.cx y) ω).re ∂(pm P y.hor d J).mu g ∅ = FHG.Zper P g y (fun _ _ _ => 0) d J := by
  have hJ : 0 < J := NeZero.pos J
  have pos : ∀ α, 0 ≤ (FH.HX.Pm.E (((J : ℝ) : ℂ) • GT (d := d) P g y) α α).re := fun α => by
    obtain ⟨X, hX⟩ := isExp_exists (GT (d := d) P g y) (J : ℝ)
    have e0 : FH.HX.Pm.E (((J : ℝ) : ℂ) • GT (d := d) P g y) α α = X α α := by rw [isExp_eq hX α α]; rfl
    rw [e0]
    refine (kernel_nonneg _ _ (fun β γ => ⟨?_, Complex.ofReal_im _⟩) (Nat.cast_nonneg J) hX α α).1
    show 0 ≤ (((∑ e : EvT d, _ : ℝ)) : ℂ).re
    rw [Complex.ofReal_re]
    exact Finset.sum_nonneg fun e _ => by split_ifs; exacts [rt_nonneg P hg y hs' (evo_mem.mp e.2), le_rfl]
  have R : FHG.Zper P g y (fun _ _ _ => 0) d J = ∑ α : KT d, ∑' n : ℕ, ∑ ev : Fin n → EvT d, ∫⁻ u in Simp n J,
      if rn (fun e : EvT d => fT e.1) n ev α = some α then FHG.er (Real.exp (-(y.v * P.ν * FHG.tvol d J))) * FHG.er (we (fun α : KT d => -(P.τ * P.μ + y.v) * cn α) (fun e : EvT d => fT e.1) (fun e => rt P g y e.1) n u ev α J) else 0 := by
    rw [Zper_trace (by omega) hJ P hg y hs']
    show ENNReal.ofReal _ = _
    rw [Matrix.trace, Complex.re_sum, ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp only [Matrix.diag_apply]
    rw [ENNReal.ofReal_sum_of_nonneg fun α _ => pos α, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    unfold GT
    rw [dyson_ev (fun α : KT d => -(P.τ * P.μ + y.v) * cn α) (fun e : EvT d => fT e.1) (fun e => rt P g y e.1) (fun e => rt_nonneg P hg y hs' (evo_mem.mp e.2)) (Nat.cast_nonneg J) α α, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ev _ => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun u => ?_
    split_ifs
    · rfl
    · rw [mul_zero]
  rw [R]
  show ∫⁻ ω, FHG.er (wT P y.hor J (FH.W.cx y) ω).re ∂muT P J g ∅ = _
  unfold muT
  rw [Measure.restrict_sum_of_countable, withDensity_sum, lintegral_sum_measure, ENNReal.tsum_sigma']
  have T : ∀ (n : ℕ) (α : KT d) (ev : Fin n → EvT d), _ = _ := fun n α ev => comp_int (T := (J:ℝ)) ev α (s := {ω | cls J ω})
    (ρ := fun ω => FHG.er ((∏ i, am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True))) (F := fun ω => FHG.er (wT P y.hor J (FH.W.cx y) ω).re)
    (p := rn (fun e : EvT d => fT e.1) n ev α = some α)
    (ρ' := fun u => FHG.er ((∏ i, amplitude P g (ev i).1) * Real.exp (P.τ * P.μ * oc cn (fun e : EvT d => fT e.1) n u ev α J)))
    (F' := fun u => FHG.er ((∏ i, (Real.exp (dsp y (ev i).1) * (1 + y.s * FHG.skw y.hor (ev i).1))) * Real.exp (y.v * (oc cn (fun e : EvT d => fT e.1) n u ev α J - P.ν * (d ^ 2 * J)))))
    ?_ ?_ ?_ ?_ ?_
  · refine (tsum_congr fun n => (ENNReal.tsum_prod' (f := fun q : (Pl d → Letter) × (Fin n → EvT d) => _)).trans (tsum_fintype _)).trans ?_
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine Finset.sum_congr rfl fun α _ => tsum_congr fun n => (tsum_fintype _).trans (Finset.sum_congr rfl fun ev _ => ?_)
    refine (T n α ev).trans (lintegral_congr fun u => if_congr Iff.rfl ?_ rfl)
    show ENNReal.ofReal _ * ENNReal.ofReal _ = ENNReal.ofReal _ * ENNReal.ofReal _
    have hτ := P.hτ
    have a0 : 0 ≤ ∏ i, amplitude P g (ev i).1 := Finset.prod_nonneg fun i _ => by cases (ev i).1 <;> unfold amplitude <;> positivity
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    unfold we rt FHG.tvol
    have o1 : oc (fun α : KT d => -(P.τ * P.μ + y.v) * cn α) (fun e : EvT d => fT e.1) n u ev α J = -(P.τ * P.μ + y.v) * oc cn (fun e : EvT d => fT e.1) n u ev α J := by
      rw [oc_sub, oc_sub, oc_smul]
    rw [o1]
    have m1 : ∀ i, amplitude P g (ev i).1 * Real.exp (dsp y (ev i).1) * (1 + y.s * FHG.skw y.hor (ev i).1) = amplitude P g (ev i).1 * (Real.exp (dsp y (ev i).1) * (1 + y.s * FHG.skw y.hor (ev i).1)) := fun i => mul_assoc _ _ _
    simp only [m1, Finset.prod_mul_distrib]
    have ex : Real.exp (P.τ * P.μ * oc cn (fun e : EvT d => fT e.1) n u ev α J) * Real.exp (y.v * (oc cn (fun e : EvT d => fT e.1) n u ev α J - P.ν * (d ^ 2 * J))) =
        Real.exp (-(y.v * P.ν * (d ^ 2 * J))) * Real.exp (-(-(P.τ * P.μ + y.v) * oc cn (fun e : EvT d => fT e.1) n u ev α J)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination ((∏ i, amplitude P g (ev i).1) * ((∏ i, Real.exp (dsp y (ev i).1)) * ∏ i, (1 + y.s * FHG.skw y.hor (ev i).1))) * ex
  · have c := (oc_cont cn (fun e : EvT d => fT e.1) n ev α).comp (f := fun u : Fin n → ℝ => (u, (J:ℝ))) (by fun_prop)
    exact ENNReal.measurable_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul c))).measurable
  · have c := (oc_cont cn (fun e : EvT d => fT e.1) n ev α).comp (f := fun u : Fin n → ℝ => (u, (J:ℝ))) (by fun_prop)
    exact ENNReal.measurable_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (c.sub continuous_const)))).measurable
  · intro ts ht
    rw [rn_Wq h2 n ts ev α ht.2]
    have c1 : Cons (hs n ts ev α) (fun _ _ => True) ↔ Cn n ts ev α := by
      unfold Cons Cn
      constructor
      · intro H i x p hp; rw [← vm_Wq]; exact H i x p hp trivial
      · intro H i x p hp _; rw [vm_Wq]; exact H i x p hp
    have c2 : (∀ x, vl (hs n ts ev α) x J = α x) ↔ (Wq n ts ev α fun _ => True) = α := by
      rw [funext_iff]; refine forall_congr' fun x => ?_
      rw [vl_Wq, Wq_congr (D2 := fun _ => True) fun i => iff_true_intro (ht.1 i).2.le]
    show (Cons (hs n ts ev α) (fun _ _ => True) ∧ ∀ x, vl (hs n ts ev α) x J = α x) ↔ _
    rw [c1, c2]
    split_ifs with c
    · simp [c]
    · simp [c]
  all_goals
    intro hp ts ht
    have c : Cn n ts ev α := by
      by_contra c; rw [rn_Wq h2 n ts ev α ht.2, if_neg c] at hp; cases hp
    have o : ocR J (hs n ts ev α) (fun _ _ => True) = oc cn (fun e : EvT d => fT e.1) n ts ev α J := by
      rw [← oc_Wq h2 n ts ev α J ht.2 ht.1 (Nat.cast_nonneg J) c]
      unfold ocR; simp only [if_true, vl_Wq]
  · dsimp only; rw [o]; rfl
  · dsimp only; congr 1
    unfold wT; rw [o]
    have t1 : (∏ i, ta y.hor (FH.W.cx y) ((hs n ts ev α).1.2.2 i)) = ((∏ i, (Real.exp (dsp y (ev i).1) * (1 + y.s * FHG.skw y.hor (ev i).1)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun i _ => ta_rt P y g (ev i)
    rw [t1]
    show (_ * Complex.exp ((y.v : ℂ) * _)).re = _
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
/-- **the zero-potential case on the path model of Part C**: the vacuum term is the trace of the exponential of the pure generator -/
theorem vac_pure {L : ℕ} [NeZero L] (h2 : 2 ≤ L) {J : ℕ} [NeZero J] (P : Params) {g : ℝ} (hg : 0 ≤ g) (y : FHG.Fld) (hs : |y.s| ≤ 1 / 2) :
    ∫⁻ ω, FHG.er ((pm P y.hor L J).w (FH.W.cx y) ω).re ∂(pm P y.hor L J).mu g ∅ = ENNReal.ofReal (Zpure L P.τ P.μ P.ν J y g) := by
  rw [vac h2 P hg y hs]; exact Zper_pure h2 (NeZero.pos J) P hg y hs
end FH.PA
#print axioms FH.PA.vac
#print axioms FH.PA.vac_pure
