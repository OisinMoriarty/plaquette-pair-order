/-
FH.PD_His: histories of FH.PA_PM with free events AND marks (several one-site marks may have the same time, at different sites): the last letters, consistency `Cons` and the occupation `ocR` are given by the recursion over the list of actions (`rn_Wa`, `oc_Wa`). The lemmas of FH.PA_Vac are the case without marks. No axioms, no `sorry`.
-/
import FH.PD_Go
import FH.PA_Vac
open MeasureTheory FH.AR FH.PA
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PD
variable {d : ℕ} [NeZero d]
open Classical in
/-- step of an action on letters -/
def stA (e : Ac d) (α : KT d) : Option (KT d) := if ∀ x p, tu e x = some p → α x = p.1 then some fun x => (tu e x).elim (α x) Prod.snd else none
def hG (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → Ac d) (α : KT d) : Hs d := ⟨⟨n, α, ev⟩, ts⟩
/-- ordered times; simultaneous actions at different sites -/
def Tm' (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → Ac d) : Prop := Monotone ts ∧ ∀ i j, i < j → ts i = ts j → ∀ x, (tu (ev i) x).isSome = true → (tu (ev j) x).isSome = true → False
open Classical in
def Wa (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → Ac d) (α : KT d) (Dq : ℝ → Prop) (x : Pl d) : Letter :=
  let S := Finset.univ.filter fun i => Dq (ts i) ∧ (tu (ev i) x).isSome = true
  if h : S.Nonempty then ((tu (ev (S.max' h)) x).getD (.e, .e)).2 else α x
lemma vl_Wa (n ts ev) (α : KT d) (x t) : vl (hG n ts ev α) x t = Wa n ts ev α (· ≤ t) x := by unfold vl Wa hG; congr!
lemma vm_Wa (n ts ev) (α : KT d) (x t) : vm (hG n ts ev α) x t = Wa n ts ev α (· < t) x := by unfold vm Wa hG; congr!
lemma Wa_max {n ts ev} {α : KT d} {Dq x} (i : Fin n) (h1 : Dq (ts i)) (h2 : (tu (ev i) x).isSome = true)
    (h : ∀ j, Dq (ts j) → (tu (ev j) x).isSome = true → j ≤ i) : Wa n ts ev α Dq x = ((tu (ev i) x).getD (.e, .e)).2 := by
  classical
  unfold Wa; dsimp only
  have ne : (Finset.univ.filter fun i => Dq (ts i) ∧ (tu (ev i) x).isSome = true).Nonempty := ⟨i, by simp [h1, h2]⟩
  have e : (Finset.univ.filter fun i => Dq (ts i) ∧ (tu (ev i) x).isSome = true).max' ne = i :=
    le_antisymm (Finset.max'_le _ _ _ fun j hj => h j (Finset.mem_filter.1 hj).2.1 (Finset.mem_filter.1 hj).2.2) (Finset.le_max' _ _ (by simp [h1, h2]))
  rw [dif_pos ne, e]
lemma Wa_none {n ts ev} {α : KT d} {Dq x} (h : ∀ j, Dq (ts j) → (tu (ev j) x).isSome = true → False) : Wa n ts ev α Dq x = α x := by
  classical
  unfold Wa; dsimp only
  refine dif_neg fun ⟨j, hj⟩ => ?_
  have := (Finset.mem_filter.1 hj).2; exact h j this.1 this.2
open Classical in
lemma Wa_succ (n) (ts : Fin (n+1) → ℝ) (ev : Fin (n+1) → Ac d) (α : KT d) (Dq x) : Wa (n+1) ts ev α Dq x =
    if Dq (ts (Fin.last n)) then (tu (ev (Fin.last n)) x).elim (Wa n (Fin.init ts) (Fin.init ev) α Dq x) Prod.snd else Wa n (Fin.init ts) (Fin.init ev) α Dq x := by
  have key : ¬ (Dq (ts (Fin.last n)) ∧ (tu (ev (Fin.last n)) x).isSome = true) → Wa (n+1) ts ev α Dq x = Wa n (Fin.init ts) (Fin.init ev) α Dq x := fun k => by
    by_cases ne : (Finset.univ.filter fun i : Fin n => Dq (Fin.init ts i) ∧ (tu (Fin.init ev i : Ac d) x).isSome = true).Nonempty
    · set i := (Finset.univ.filter fun i : Fin n => Dq (Fin.init ts i) ∧ (tu (Fin.init ev i : Ac d) x).isSome = true).max' ne with hi
      have hm := (Finset.mem_filter.1 (Finset.max'_mem _ ne)).2; rw [← hi] at hm
      have hl : ∀ j : Fin n, Dq (Fin.init ts j) → (tu (Fin.init ev j : Ac d) x).isSome = true → j ≤ i := fun j a b => Finset.le_max' _ _ (by simp [a, b])
      rw [Wa_max i hm.1 hm.2 hl]
      refine Wa_max (ts := ts) (ev := ev) i.castSucc hm.1 hm.2 fun j => Fin.lastCases (fun a b => absurd ⟨a, b⟩ k) (fun j a b => ?_) j
      exact Fin.castSucc_le_castSucc_iff.2 (hl j a b)
    · have hl : ∀ j : Fin n, Dq (Fin.init ts j) → (tu (Fin.init ev j : Ac d) x).isSome = true → False := fun j a b => ne ⟨j, by simp [a, b]⟩
      rw [Wa_none hl]
      exact Wa_none fun j => Fin.lastCases (fun a b => k ⟨a, b⟩) (fun j a b => hl j a b) j
  by_cases h1 : Dq (ts (Fin.last n))
  · rw [if_pos h1]
    cases h2 : tu (ev (Fin.last n)) x with
    | none => exact key fun h => by rw [h2] at h; simp at h
    | some p => rw [Wa_max (Fin.last n) h1 (by rw [h2]; rfl) fun j _ _ => Fin.le_last j, h2]; rfl
  · rw [if_neg h1]; exact key fun h => h1 h.1
lemma Wa_zero (ts ev) (α : KT d) (Dq x) : Wa 0 ts ev α Dq x = α x := Wa_none fun j => j.elim0
/-- only the actions at `x` count -/
lemma Wa_congr {n ts ev} {α : KT d} {D1 D2 : ℝ → Prop} {x} (h : ∀ i : Fin n, (tu (ev i) x).isSome = true → (D1 (ts i) ↔ D2 (ts i))) : Wa n ts ev α D1 x = Wa n ts ev α D2 x := by
  classical
  by_cases ne : (Finset.univ.filter fun i : Fin n => D2 (ts i) ∧ (tu (ev i) x).isSome = true).Nonempty
  · set i := (Finset.univ.filter fun i : Fin n => D2 (ts i) ∧ (tu (ev i) x).isSome = true).max' ne with hi
    have hm := (Finset.mem_filter.1 (Finset.max'_mem _ ne)).2; rw [← hi] at hm
    have hl : ∀ j : Fin n, D2 (ts j) → (tu (ev j) x).isSome = true → j ≤ i := fun j a b => Finset.le_max' _ _ (by simp [a, b])
    rw [Wa_max i hm.1 hm.2 hl, Wa_max i ((h i hm.2).2 hm.1) hm.2 fun j a b => hl j ((h j b).1 a) b]
  · have hl : ∀ j : Fin n, D2 (ts j) → (tu (ev j) x).isSome = true → False := fun j a b => ne ⟨j, by simp [a, b]⟩
    rw [Wa_none hl, Wa_none fun j a b => hl j ((h j b).1 a) b]
def Ca (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → Ac d) (α : KT d) : Prop := ∀ i x p, tu (ev i) x = some p → Wa n ts ev α (· < ts i) x = p.1
lemma Tm'.init {n} {ts : Fin (n+1) → ℝ} {ev : Fin (n+1) → Ac d} (h : Tm' (n+1) ts ev) : Tm' n (Fin.init ts) (Fin.init ev) :=
  ⟨fun i j k => h.1 (Fin.castSucc_le_castSucc_iff.2 k), fun i j k e => h.2 i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.2 k) e⟩
lemma Ca_succ {n} {ts : Fin (n+1) → ℝ} {ev : Fin (n+1) → Ac d} (h : Tm' (n+1) ts ev) (α : KT d) : Ca (n+1) ts ev α ↔
    Ca n (Fin.init ts) (Fin.init ev) α ∧ ∀ x p, tu (ev (Fin.last n)) x = some p → Wa n (Fin.init ts) (Fin.init ev) α (fun _ => True) x = p.1 := by
  have a : ∀ x, (tu (ev (Fin.last n)) x).isSome = true → Wa (n+1) ts ev α (· < ts (Fin.last n)) x = Wa n (Fin.init ts) (Fin.init ev) α (fun _ => True) x := fun x hx => by
    rw [Wa_succ, if_neg (lt_irrefl _)]
    exact Wa_congr fun i hi => iff_true_intro (lt_of_le_of_ne (h.1 (Fin.castSucc_lt_last i).le) fun e => h.2 _ _ (Fin.castSucc_lt_last i) e x hi hx)
  have b : ∀ (i : Fin n) x, Wa (n+1) ts ev α (· < ts i.castSucc) x = Wa n (Fin.init ts) (Fin.init ev) α (· < Fin.init ts i) x := fun i x => by
    rw [Wa_succ, if_neg (not_lt.2 (h.1 (Fin.castSucc_lt_last i).le))]; rfl
  unfold Ca
  constructor
  · exact fun H => ⟨fun i x p hp => by rw [← b]; exact H i.castSucc x p hp, fun x p hp => by rw [← a x (by rw [hp]; rfl)]; exact H _ x p hp⟩
  · rintro ⟨H1, H2⟩ i
    refine Fin.lastCases (fun x p hp => ?_) (fun i x p hp => ?_) i
    · rw [a x (by rw [hp]; rfl)]; exact H2 x p hp
    · rw [b]; exact H1 i x p hp
open Classical in
/-- the state of the recursion is the last letter -/
theorem rn_Wa : ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → Ac d) (α : KT d), Tm' n ts ev → rn stA n ev α = if Ca n ts ev α then some (Wa n ts ev α fun _ => True) else none
  | 0, ts, ev, α, _ => by
    rw [if_pos (show Ca 0 ts ev α from fun i => i.elim0)]; unfold rn; exact congrArg some (funext fun x => (Wa_zero ts ev α _ x).symm)
  | n+1, ts, ev, α, h => by
    unfold rn; rw [rn_Wa n (Fin.init ts) (Fin.init ev) α h.init]
    simp only [Ca_succ h]
    by_cases c : Ca n (Fin.init ts) (Fin.init ev) α
    · rw [if_pos c, Option.bind_some]; unfold stA
      refine if_congr (by simp only [c, true_and]) (congrArg some (funext fun x => ?_)) rfl
      rw [Wa_succ, if_pos trivial]
    · rw [if_neg c, if_neg fun k => c k.1]; rfl
lemma Wa_meas : ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → Ac d) (α : KT d) (x), Measurable fun t : ℝ => ((Wa n ts ev α (· ≤ t) x).n : ℝ)
  | 0, ts, ev, α, x => by simp only [Wa_zero]; exact measurable_const
  | n+1, ts, ev, α, x => by
    classical
    simp only [Wa_succ]
    have m := Wa_meas n (Fin.init ts) (Fin.init ev) α x
    have : (fun t : ℝ => (((if ts (Fin.last n) ≤ t then (tu (ev (Fin.last n)) x).elim (Wa n (Fin.init ts) (Fin.init ev) α (· ≤ t) x) Prod.snd else Wa n (Fin.init ts) (Fin.init ev) α (· ≤ t) x)).n : ℝ)) =
        fun t => if ts (Fin.last n) ≤ t then (tu (ev (Fin.last n)) x).elim ((Wa n (Fin.init ts) (Fin.init ev) α (· ≤ t) x).n : ℝ) fun p => (p.2.n : ℝ) else ((Wa n (Fin.init ts) (Fin.init ev) α (· ≤ t) x).n : ℝ) := by
      funext t; split_ifs
      · cases tu (ev (Fin.last n)) x <;> rfl
      · rfl
    rw [this]
    refine Measurable.ite measurableSet_Ici ?_ m
    cases tu (ev (Fin.last n)) x with
    | none => exact m
    | some p => exact measurable_const
lemma Wa_int (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → Ac d) (α : KT d) (x) (a b : ℝ) : IntervalIntegrable (fun t : ℝ => ((Wa n ts ev α (· ≤ t) x).n : ℝ)) volume a b :=
  (intervalIntegrable_const (c := (2:ℝ))).mono_fun' (Wa_meas n ts ev α x).aestronglyMeasurable (Filter.Eventually.of_forall fun t => n_bd _)
/-- occupation -/
theorem oc_Wa : ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → Ac d) (α : KT d) (T : ℝ), Tm' n ts ev → (∀ i, 0 < ts i ∧ ts i ≤ T) → 0 ≤ T → Ca n ts ev α →
    ∑ x, ∫ t in (0:ℝ)..T, ((Wa n ts ev α (· ≤ t) x).n : ℝ) = oc cn stA n ts ev α T
  | 0, ts, ev, α, T, _, _, _, _ => by
    simp only [Wa_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; unfold oc cn; rw [Finset.mul_sum]
  | n+1, ts, ev, α, T, h, hT, T0, c => by
    have c' := (Ca_succ h α).1 c
    have l := hT (Fin.last n)
    have I1 : ∀ x, ∫ t in (0:ℝ)..ts (Fin.last n), ((Wa (n+1) ts ev α (· ≤ t) x).n : ℝ) = ∫ t in (0:ℝ)..ts (Fin.last n), ((Wa n (Fin.init ts) (Fin.init ev) α (· ≤ t) x).n : ℝ) := fun x => by
      refine intervalIntegral.integral_congr_ae ?_
      have : ∀ᵐ t : ℝ, t ≠ ts (Fin.last n) := by simp [ae_iff, measure_singleton]
      filter_upwards [this] with t ht hm
      rw [Set.uIoc_of_le l.1.le] at hm
      rw [Wa_succ, if_neg (not_le.2 (lt_of_le_of_ne hm.2 ht))]
    have I2 : ∀ x, ∫ t in ts (Fin.last n)..T, ((Wa (n+1) ts ev α (· ≤ t) x).n : ℝ) = (T - ts (Fin.last n)) * ((Wa (n+1) ts ev α (fun _ => True) x).n : ℝ) := fun x => by
      rw [intervalIntegral.integral_congr (g := fun _ => ((Wa (n+1) ts ev α (fun _ => True) x).n : ℝ))]
      · simp
      · intro t ht; rw [Set.uIcc_of_le l.2] at ht
        have : Wa (n+1) ts ev α (· ≤ t) x = Wa (n+1) ts ev α (fun _ => True) x := Wa_congr fun i _ => iff_true_intro ((h.1 (Fin.le_last i)).trans ht.1)
        simp only [this]
    unfold oc
    have ih := oc_Wa n (Fin.init ts) (Fin.init ev) α (ts (Fin.last n)) h.init (fun i => ⟨(hT i.castSucc).1, h.1 (Fin.castSucc_lt_last i).le⟩) l.1.le c'.1
    rw [← ih, rn_Wa (n+1) ts ev α h, if_pos c]
    show _ = (T - ts (Fin.last n)) * (∑ x, _) + _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals (Wa_int (n+1) ts ev α x 0 (ts (Fin.last n))) (Wa_int (n+1) ts ev α x _ T), I1, I2, add_comm]
end FH.PD
#print axioms FH.PD.oc_Wa
