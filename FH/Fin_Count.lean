/-
FH.Fin_Count: count and parity along a history for `run`, `weight`, `kernel`, `Zcirc` (Lemma B.5(1), line 697),
and the inventory bound behind condition (Q) (lines 3431–3435). 
-/
import FH.Potential
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open MeasureTheory
open scoped ENNReal
namespace FH.Fin
open FH Letter

/-! ## One unit, a list of units, a history -/

theorem app_count {u : Unit1} {w v : Word} {R : Finset Site} (h : u.app w = some v) (hx : u.x ∈ R) :
    count R v = count R w + u.dn ∧ parity R v = parity R w + u.dpar := by
  unfold Unit1.app at h
  split at h
  · next hu =>
    obtain rfl := (Option.some.injEq _ _).mp h
    constructor
    · unfold count Unit1.dn
      rw [← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase R (fun x => (w x).n) hx]
      rw [Finset.sum_congr rfl fun y hy => by rw [Function.update_of_ne (Finset.mem_erase.1 hy).1]]
      simp only [Function.update_self, hu]; ring
    · unfold parity Unit1.dpar
      rw [← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase R (fun x => (w x).par) hx]
      rw [Finset.sum_congr rfl fun y hy => by rw [Function.update_of_ne (Finset.mem_erase.1 hy).1]]
      simp only [Function.update_self, hu]; ring
  · exact absurd h (by simp)

def unitsDn (us : List Unit1) : ℤ := (us.map Unit1.dn).sum
def unitsPar (us : List Unit1) : ZMod 2 := (us.map Unit1.dpar).sum

theorem runUnits_count {R : Finset Site} : ∀ (us : List Unit1) (w v : Word), runUnits us w = some v →
    (∀ u ∈ us, u.x ∈ R) → count R v = count R w + unitsDn us ∧ parity R v = parity R w + unitsPar us
  | [], w, v, h, _ => by
    obtain rfl := (Option.some.injEq _ _).mp h
    simp [unitsDn, unitsPar]
  | u :: us, w, v, h, hR => by
    simp only [runUnits, Option.bind_eq_some_iff] at h
    obtain ⟨w', h1, h2⟩ := h
    have h3 := app_count h1 (hR u (by simp))
    have h4 := runUnits_count us w' v h2 fun x hx => hR x (by simp [hx])
    simp only [unitsDn, unitsPar, List.map_cons, List.sum_cons] at h4 ⊢
    rw [h4.1, h4.2, h3.1, h3.2]
    exact ⟨by ring, by ring⟩

def listDn (l : List Timed) : ℤ := (l.map fun a => unitsDn a.us).sum
def listPar (l : List Timed) : ZMod 2 := (l.map fun a => unitsPar a.us).sum

/-- **Conservation along `run`.** -/
theorem run_count {R : Finset Site} : ∀ (l : List Timed) (w v : Word), run l w = some v →
    (∀ a ∈ l, ∀ u ∈ a.us, u.x ∈ R) → count R v = count R w + listDn l ∧ parity R v = parity R w + listPar l
  | [], w, v, h, _ => by
    obtain rfl := (Option.some.injEq _ _).mp h
    simp [listDn, listPar]
  | a :: l, w, v, h, hR => by
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨w', h1, h2⟩ := h
    have h3 := runUnits_count a.us w w' h1 (hR a (by simp))
    have h4 := run_count l w' v h2 fun x hx => hR x (by simp [hx])
    simp only [listDn, listPar, List.map_cons, List.sum_cons] at h4 ⊢
    rw [h4.1, h4.2, h3.1, h3.2]
    exact ⟨by ring, by ring⟩

theorem run_append : ∀ (l₁ l₂ : List Timed) (w : Word), run (l₁ ++ l₂) w = (run l₁ w).bind (run l₂)
  | [], _, _ => by simp [run]
  | a :: l₁, l₂, w => by
    simp only [List.cons_append, run]
    cases h : runUnits a.us w with
    | none => simp
    | some w' => simp [run_append l₁ l₂ w']

theorem chron_perm (l : List Timed) : (chron l).Perm l := List.mergeSort_perm _ _
theorem listDn_perm {l l' : List Timed} (h : l.Perm l') : listDn l = listDn l' := (h.map _).sum_eq
theorem listPar_perm {l l' : List Timed} (h : l.Perm l') : listPar l = listPar l' := (h.map _).sum_eq
theorem listDn_append (l l' : List Timed) : listDn (l ++ l') = listDn l + listDn l' := by simp [listDn]
theorem listPar_append (l l' : List Timed) : listPar (l ++ l') = listPar l + listPar l' := by simp [listPar]

/-- Every prefix of a history without zero matrix element has `0 ≤ count ≤ 2|R|`. -/
theorem run_prefix {R : Finset Site} {l₁ l₂ : List Timed} {w v : Word} (h : run (l₁ ++ l₂) w = some v)
    (hR : ∀ a ∈ l₁, ∀ u ∈ a.us, u.x ∈ R) :
    0 ≤ count R w + listDn l₁ ∧ count R w + listDn l₁ ≤ 2 * R.card := by
  rw [run_append, Option.bind_eq_some_iff] at h
  obtain ⟨w', h1, _⟩ := h
  rw [← (run_count l₁ w w' h1 hR).1]
  constructor
  · exact Finset.sum_nonneg fun x _ => by cases w' x <;> decide
  · have := Finset.sum_le_card_nsmul R (fun x => (w' x).n) 2 fun x _ => by
      show (w' x).n ≤ 2
      cases w' x <;> decide
    simpa [count, mul_comm] using this

/-! ## Time order -/

theorem chron_sorted (l : List Timed) : (chron l).Pairwise fun a b => a.t ≤ b.t := by
  have := List.sorted_mergeSort (le := fun a b : Timed => decide (a.t ≤ b.t))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact h1.trans h2)
    (fun a b => by simpa using le_total a.t b.t) l
  exact this.imp fun h => by simpa using h

/-- in a chronological list the actions up to time `θ` are an initial segment -/
theorem sorted_split (θ : ℝ) : ∀ l : List Timed, (l.Pairwise fun a b => a.t ≤ b.t) →
    l = l.filter (fun a => decide (a.t ≤ θ)) ++ l.filter (fun a => decide (¬ a.t ≤ θ))
  | [], _ => rfl
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    by_cases ha : a.t ≤ θ
    · have := sorted_split θ l h.2
      simp only [List.filter_cons, ha, decide_true, if_true, List.cons_append, not_true_eq_false, decide_false]
      simp only [Bool.false_eq_true, if_false]
      rw [← this]
    · have h1 : (a :: l).filter (fun a => decide (a.t ≤ θ)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · simpa using ha
        · have := h.1 b hb; simp only [decide_eq_true_eq]; intro h2; exact ha (this.trans h2)
      have h2 : (a :: l).filter (fun a => decide (¬ a.t ≤ θ)) = a :: l := by
        rw [List.filter_eq_self]
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · simpa using ha
        · have := h.1 b hb; simp only [decide_eq_true_eq]; intro h2; exact ha (this.trans h2)
      rw [h1, h2]; rfl

/-! ## Free events -/

/-- sign `ς` of a free pin, `0` for an ordinary move -/
def pinSign : FreeEvent → ℤ | .pin _ a a' => a'.n - a.n | .move .. => 0

theorem free_units {R : Finset Site} (ev : FreeEvent) (h : ev.ok R) :
    unitsDn ev.units = pinSign ev ∧ unitsPar ev.units = 0 ∧ (∀ u ∈ ev.units, u.x ∈ R) ∧
      |pinSign ev| = if ev.isPin then 1 else 0 := by
  cases ev with
  | move x hor a b a' b' =>
    obtain ⟨h1, h2, h3⟩ := h
    have h4 : a'.n + b'.n = a.n + b.n ∧ a'.par + b'.par = a.par + b.par := by
      revert h3; cases a <;> cases b <;> cases a' <;> cases b' <;> decide
    refine ⟨?_, ?_, ?_, by simp [pinSign, FreeEvent.isPin]⟩
    · simp only [unitsDn, FreeEvent.units, Unit1.dn, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, pinSign]; linarith [h4.1]
    · simp only [unitsPar, FreeEvent.units, Unit1.dpar, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have : a'.par - a.par + (b'.par - b.par + 0) = (a'.par + b'.par) - (a.par + b.par) := by ring
      rw [this, h4.2, sub_self]
    · simp [FreeEvent.units, h1, h2]
  | pin x a a' =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨by simp [unitsDn, FreeEvent.units, Unit1.dn, pinSign], ?_, by simp [FreeEvent.units, h1], ?_⟩
    · revert h2; cases a <;> cases a' <;> simp [pinMove, unitsPar, FreeEvent.units, Unit1.dpar, par]
    · revert h2; cases a <;> cases a' <;> simp [pinMove, pinSign, FreeEvent.isPin, n]

/-! ## The weight and the kernel -/

section kern
variable {P : Params} {g : ℝ} {b : Fin 3 → ℝ} {Φ : History → ℝ} {Q : Box} {w w' : Word} {pres : List Timed}

theorem weight_ne {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    (h : weight P g b Φ Q w w' pres ts ev ≠ 0) :
    (∀ i, (ev i).ok Q.sites) ∧ (∃ v, run (allActs pres ts ev) w = some v ∧ ∀ x ∈ Q.sites, v x = w' x) ∧
      ∀ i, amplitude P g (ev i) ≠ 0 := by
  unfold weight at h
  simp only at h
  split at h
  · next hc =>
    refine ⟨hc.1, hc.2, fun i hi => h ?_⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_mul, ENNReal.ofReal_zero]
  · exact absurd rfl h

/-- a nonzero kernel has a history of nonzero weight at ordered times in the box -/
theorem kernel_ne (h : kernel P g b Φ Q w w' pres ≠ 0) :
    ∃ (n : ℕ) (ev : Fin n → FreeEvent) (ts : Fin n → ℝ), ts ∈ simplex Q n ∧
      weight P g b Φ Q w w' pres ts ev ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  apply h
  unfold kernel
  rw [ENNReal.tsum_eq_zero]; intro n
  rw [ENNReal.tsum_eq_zero]; intro ev
  have hm : MeasurableSet (simplex Q n) := by
    have : simplex Q n = (⋂ i, ⋂ j, {ts : Fin n → ℝ | i < j → ts i < ts j}) ∩
        ⋂ i, ({ts | Q.t0 < ts i} ∩ {ts | ts i < Q.t1}) := by
      ext ts
      simp only [simplex, StrictMono, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [this]
    refine MeasurableSet.inter (.iInter fun i => .iInter fun j => ?_) (.iInter fun i => ?_)
    · by_cases hij : i < j
      · simp only [hij, true_imp_iff]
        exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
      · simp [hij]
    · exact (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
        (measurableSet_lt (measurable_pi_apply i) measurable_const)
  exact setLIntegral_eq_zero hm fun ts hts => hcon n ev ts hts

theorem allActs_perm {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    (allActs pres ts ev).Perm (pres ++ List.ofFn fun i => ⟨ts i, (ev i).units, (ev i).isPin⟩) := chron_perm _

theorem free_sum {n : ℕ} {R : Finset Site} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (h : ∀ i, (ev i).ok R) :
    listDn (List.ofFn fun i => (⟨ts i, (ev i).units, (ev i).isPin⟩ : Timed)) = ∑ i, pinSign (ev i) ∧
    listPar (List.ofFn fun i => (⟨ts i, (ev i).units, (ev i).isPin⟩ : Timed)) = 0 := by
  constructor
  · simp only [listDn, List.map_ofFn, List.sum_ofFn, Function.comp_def]
    exact Finset.sum_congr rfl fun i _ => (free_units _ (h i)).1
  · simp only [listPar, List.map_ofFn, List.sum_ofFn, Function.comp_def]
    exact Finset.sum_eq_zero fun i _ => (free_units _ (h i)).2.1

/-- **Count and parity along a history of the kernel.** Final count = initial count + increments of the
prescribed actions + pin signs; parity the same without the pins. Only the sites of the prescribed actions
are restricted (they lie in the box). -/
theorem history_count {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    (hpres : ∀ a ∈ pres, ∀ u ∈ a.us, u.x ∈ Q.sites) (h : weight P g b Φ Q w w' pres ts ev ≠ 0) :
    count Q.sites w' = count Q.sites w + listDn pres + ∑ i, pinSign (ev i) ∧
    parity Q.sites w' = parity Q.sites w + listPar pres := by
  obtain ⟨hok, ⟨v, hv, hvw⟩, _⟩ := weight_ne h
  have hp := allActs_perm (pres := pres) ts ev
  have h1 := run_count (R := Q.sites) _ w v hv (by
    intro a ha u hu
    rcases List.mem_append.1 (hp.mem_iff.1 ha) with h2 | h2
    · exact hpres a h2 u hu
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h2
      exact (free_units _ (hok i)).2.2.1 u hu)
  rw [listDn_perm hp, listPar_perm hp, listDn_append, listPar_append, (free_sum ts ev hok).1,
    (free_sum ts ev hok).2] at h1
  have e1 : count Q.sites v = count Q.sites w' := Finset.sum_congr rfl fun x hx => by rw [hvw x hx]
  have e2 : parity Q.sites v = parity Q.sites w' := Finset.sum_congr rfl fun x hx => by rw [hvw x hx]
  rw [← e1, ← e2]
  exact ⟨by rw [h1.1]; ring, by rw [h1.2]; ring⟩

/-- **Inventory.** Along a history of nonzero weight, at every time `θ`, the count is between `0` and `2|R|`;
it is the initial count plus the increments of the prescribed actions and the pins up to `θ`. -/
theorem history_inventory {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    (hpres : ∀ a ∈ pres, ∀ u ∈ a.us, u.x ∈ Q.sites) (h : weight P g b Φ Q w w' pres ts ev ≠ 0) (θ : ℝ) :
    let N := count Q.sites w + listDn (pres.filter fun a => decide (a.t ≤ θ)) +
      ∑ i, if ts i ≤ θ then pinSign (ev i) else 0
    0 ≤ N ∧ N ≤ 2 * Q.sites.card := by
  obtain ⟨hok, ⟨v, hv, _⟩, _⟩ := weight_ne h
  have hp := allActs_perm (pres := pres) ts ev
  have hs := sorted_split θ (allActs pres ts ev) (chron_sorted _)
  rw [hs] at hv
  have h1 := run_prefix (R := Q.sites) hv (by
    intro a ha u hu
    rcases List.mem_append.1 (hp.mem_iff.1 (List.mem_filter.1 ha).1) with h2 | h2
    · exact hpres a h2 u hu
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h2
      exact (free_units _ (hok i)).2.2.1 u hu)
  have e : listDn ((allActs pres ts ev).filter fun a => decide (a.t ≤ θ)) =
      listDn (pres.filter fun a => decide (a.t ≤ θ)) + ∑ i, if ts i ≤ θ then pinSign (ev i) else 0 := by
    rw [listDn_perm (hp.filter _), List.filter_append, listDn_append]
    congr 1
    have gen : ∀ l : List Timed, listDn (l.filter fun a => decide (a.t ≤ θ)) =
        (l.map fun a => if a.t ≤ θ then unitsDn a.us else 0).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        by_cases ha : a.t ≤ θ
        · simp only [listDn, List.filter_cons, ha, decide_true, if_true, List.map_cons, List.sum_cons] at ih ⊢
          rw [ih]
        · simp only [listDn, List.filter_cons, ha, decide_false, Bool.false_eq_true, if_false,
            List.map_cons, List.sum_cons, zero_add] at ih ⊢
          exact ih
    rw [gen, List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_def]
    rw [(free_units _ (hok i)).1]
  rw [e, ← add_assoc] at h1
  exact h1
end kern

/-! ## Wall records: Lemma B.5(1) -/

section rec
variable {P : Params} {g : ℝ} {b : Fin 3 → ℝ} {Φ : History → ℝ} {Q : Box} {lam : Record}

theorem timed_sums (lam : Record) : listDn lam.timed = sumDn lam.acts ∧
    listPar lam.timed = (lam.acts.map fun a => a.u.dpar).sum := by
  constructor <;> simp [listDn, listPar, Record.timed, sumDn, unitsDn, unitsPar, Function.comp_def]

theorem timed_sites (h : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites) :
    ∀ a ∈ lam.timed, ∀ u ∈ a.us, u.x ∈ Q.sites := by
  intro a ha u hu
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
  simp only [List.mem_singleton] at hu
  exact hu ▸ h c hc

/-- **Lemma B.5(1)** (line 698) for `Z_∘`, history by history: the signs of the free pins add up to `m_Q`; the number
of free pins is at least `|m_Q|`; the total parity is even. Actions inside the box is the only hypothesis on `λ`.
Prescribed pins enter, as added actions, on the side of `m_Q` (). The marked kernel is not treated here. -/
theorem B_5_1 (hs : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites) {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    (h : weight P g b Φ Q lam.wlo lam.whi lam.timed ts ev ≠ 0) :
    ∑ i, pinSign (ev i) = netCount Q lam ∧
    |netCount Q lam| ≤ ((Finset.univ.filter fun i => (ev i).isPin = true).card : ℤ) ∧ netParity Q lam = 0 := by
  have h1 := history_count (timed_sites hs) h
  rw [(timed_sums lam).1, (timed_sums lam).2] at h1
  have h2 : ∑ i, pinSign (ev i) = netCount Q lam := by unfold netCount; linarith [h1.1]
  refine ⟨h2, ?_, by unfold netParity; rw [h1.2]; ring⟩
  rw [← h2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun i _ => (free_units _ ((weight_ne h).1 i)).2.2.2

/-- the parity of `λ` is even whenever the kernel is nonzero -/
theorem parity_of_Zcirc_ne (hs : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites) (h : Zcirc P g b Φ Q lam ≠ 0) :
    netParity Q lam = 0 := by
  obtain ⟨n, ev, ts, _, hw⟩ := kernel_ne h
  exact (B_5_1 hs hw).2.2

/-- without pins (`g = 0`) a nonzero kernel has net count zero -/
theorem netCount_of_Zcirc_ne (hs : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites) (h : Zcirc P 0 b Φ Q lam ≠ 0) :
    netCount Q lam = 0 ∧ netParity Q lam = 0 := by
  obtain ⟨n, ev, ts, _, hw⟩ := kernel_ne h
  obtain ⟨h1, _, h3⟩ := B_5_1 hs hw
  refine ⟨?_, h3⟩
  rw [← h1]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h4 := (weight_ne hw).2.2 i
  cases hev : ev i with
  | move => rfl
  | pin => rw [hev] at h4; simp [amplitude] at h4

/-- **Inventory of a record at `g = 0`.** If the kernel is nonzero then at every time the initial count plus the
increments of the record's actions so far lies in `[0, 2|R|]`. -/
theorem inventory_of_Zcirc_ne (hs : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites) (h : Zcirc P 0 b Φ Q lam ≠ 0) (θ : ℝ) :
    0 ≤ count Q.sites lam.wlo + sumDn (lam.acts.filter fun a => decide (a.t ≤ θ)) ∧
    count Q.sites lam.wlo + sumDn (lam.acts.filter fun a => decide (a.t ≤ θ)) ≤ 2 * Q.sites.card := by
  obtain ⟨n, ev, ts, _, hw⟩ := kernel_ne h
  have h1 := history_inventory (timed_sites hs) hw θ
  have h2 : ∑ i, (if ts i ≤ θ then pinSign (ev i) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h4 := (weight_ne hw).2.2 i
    cases hev : ev i with
    | move => simp [pinSign]
    | pin => rw [hev] at h4; simp [amplitude] at h4
  have h3 : listDn (lam.timed.filter fun a => decide (a.t ≤ θ)) =
      sumDn (lam.acts.filter fun a => decide (a.t ≤ θ)) := by
    simp [listDn, Record.timed, sumDn, unitsDn, List.filter_map, Function.comp_def]
  simp only [h2, h3, add_zero] at h1
  exact h1

/-- A record whose count leaves `[0, 2|R|]` at some time has zero kernel at `g = 0`, for every potential,
field and exterior. -/
theorem Zcirc_eq_zero_of_overfull (hs : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites) (θ : ℝ)
    (h : 2 * (Q.sites.card : ℤ) < count Q.sites lam.wlo + sumDn (lam.acts.filter fun a => decide (a.t ≤ θ))) :
    Zcirc P 0 b Φ Q lam = 0 := by
  by_contra hne
  exact absurd (inventory_of_Zcirc_ne hs hne θ).2 (not_le.2 h)
end rec

#print axioms B_5_1
#print axioms parity_of_Zcirc_ne
#print axioms netCount_of_Zcirc_ne
#print axioms Zcirc_eq_zero_of_overfull
end FH.Fin
