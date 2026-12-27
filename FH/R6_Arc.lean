/-
FH.R6_Arc: the time interval of a cube on the circle, and the letters along one site. `inT_iff`: for `0 < τ < J` the interval is `(t_-,t_+)` or, around the seam, `(0,t_+) ∪ (t_-,J)`, with `t_- = md J t0 ∈ [0,J)`, `t_+ = mdR J t1 ∈ (0,J]`; this includes `t_- = 0` and `t_+ = J`.
`tele`: along a consistent stretch the letter changes by the sum of the units. No axioms, no `sorry`.
-/
import FH.R6_PmC
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
lemma inT_ex (Q : Box) (t : ℝ) : inT Q J t ↔ ∃ k : ℤ, Q.t0 < t + J * k ∧ t + J * k < Q.t1 := by
  unfold inT Box.t1
  constructor
  · intro h
    refine ⟨-round ((t - (Q.t0 + Q.len / 2)) / J), ?_⟩
    unfold cdf at h; have h := abs_lt.1 h; push_cast; constructor <;> linarith [h.1, h.2]
  · rintro ⟨k, h1, h2⟩
    refine (cdf_min (p := J) dpos (t - (Q.t0 + Q.len / 2)) (-k)).trans_lt (abs_lt.2 ?_)
    push_cast; constructor <;> linarith
/-- the two forms of the interval -/
lemma arc (Q : Box) (hl : Q.len < J) : (mdR J Q.t1 = md J Q.t0 + Q.len ∧ ¬ inT Q J 0) ∨ (mdR J Q.t1 = md J Q.t0 + Q.len - J ∧ inT Q J 0) := by
  obtain ⟨k0, h0⟩ := md_ex (J := J) Q.t0
  obtain ⟨k1, h1⟩ := mdR_ex (J := J) Q.t1
  have a := md_pos (J := J) Q.t0; have b := mdR_pos (J := J) Q.t1
  have hJ : (0:ℝ) < J := dpos
  have len := Q.hlen
  have t1 : Q.t1 = Q.t0 + Q.len := rfl
  have e : mdR J Q.t1 - md J Q.t0 = Q.len + J * ((k1 - k0 : ℤ) : ℝ) := by rw [h0, h1, t1]; push_cast; ring
  have r1 : (-2:ℝ) < ((k1 - k0 : ℤ) : ℝ) := by
    by_contra h; push_neg at h
    have : (J:ℝ) * ((k1 - k0 : ℤ) : ℝ) ≤ J * (-2) := mul_le_mul_of_nonneg_left h hJ.le
    linarith [a.1, a.2, b.1, b.2]
  have r2 : ((k1 - k0 : ℤ) : ℝ) < 1 := by
    by_contra h; push_neg at h
    have : (J:ℝ) * 1 ≤ J * ((k1 - k0 : ℤ) : ℝ) := mul_le_mul_of_nonneg_left h hJ.le
    linarith [a.1, a.2, b.1, b.2]
  have r1' : -2 < k1 - k0 := by exact_mod_cast r1
  have r2' : k1 - k0 < 1 := by exact_mod_cast r2
  rcases (by omega : k1 - k0 = 0 ∨ k1 - k0 = -1) with h | h
  · refine .inl ⟨by rw [h] at e; push_cast at e; linarith, fun hi => ?_⟩
    obtain ⟨k, u, v⟩ := (inT_ex Q 0).1 hi
    -- `t0 < J k < t1`, shifted by `J k0`: `md < J (k + k0) < mdR ≤ J`
    have e1 : k1 = k0 := by omega
    have u' : 0 < (J:ℝ) * ((k + k0 : ℤ) : ℝ) := by push_cast; rw [mul_add]; linarith [a.1]
    have v' : (J:ℝ) * ((k + k0 : ℤ) : ℝ) < J := by push_cast; rw [mul_add]; rw [e1] at h1; linarith [b.2]
    have p1 : (0:ℝ) < ((k + k0 : ℤ) : ℝ) := by by_contra q; push_neg at q; nlinarith
    have p2 : ((k + k0 : ℤ) : ℝ) < 1 := by by_contra q; push_neg at q; nlinarith
    have p1' : 0 < k + k0 := by exact_mod_cast p1
    have p2' : k + k0 < 1 := by exact_mod_cast p2
    omega
  · refine .inr ⟨by rw [h] at e; push_cast at e; linarith, (inT_ex Q 0).2 ⟨-k1, ?_, ?_⟩⟩
    · have e1 : k1 = k0 - 1 := by omega
      rw [e1]; push_cast; linarith [a.2]
    · push_cast; linarith [b.1]
open Classical in
lemma inT_iff (Q : Box) (hl : Q.len < J) {t : ℝ} (h0 : 0 < t) (h1 : t < J) : inT Q J t ↔
    if inT Q J 0 then md J Q.t0 < t ∨ t < mdR J Q.t1 else md J Q.t0 < t ∧ t < mdR J Q.t1 := by
  classical
  obtain ⟨k0, e0⟩ := md_ex (J := J) Q.t0
  have a := md_pos (J := J) Q.t0; have b := mdR_pos (J := J) Q.t1
  have hJ : (0:ℝ) < J := dpos
  have len := Q.hlen
  have t1 : Q.t1 = Q.t0 + Q.len := rfl
  have bd : ∀ k : ℤ, Q.t0 < t + J * k ∧ t + J * k < Q.t1 → k + k0 = 0 ∨ k + k0 = 1 := fun k ⟨u, v⟩ => by
    have p1 : (-1:ℝ) < ((k + k0 : ℤ) : ℝ) := by
      by_contra q; push_neg at q
      have : (J:ℝ) * ((k + k0 : ℤ) : ℝ) ≤ J * (-1) := mul_le_mul_of_nonneg_left q hJ.le
      push_cast at this; rw [mul_add] at this; linarith [a.1]
    have p2 : ((k + k0 : ℤ) : ℝ) < 2 := by
      by_contra q; push_neg at q
      have : (J:ℝ) * 2 ≤ J * ((k + k0 : ℤ) : ℝ) := mul_le_mul_of_nonneg_left q hJ.le
      push_cast at this; rw [mul_add] at this; linarith [a.2]
    have p1' : -1 < k + k0 := by exact_mod_cast p1
    have p2' : k + k0 < 2 := by exact_mod_cast p2
    omega
  rw [inT_ex]
  rcases arc (J := J) Q hl with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [if_neg h']
    constructor
    · rintro ⟨k, u⟩
      rcases bd k u with q | q
      · have : (k:ℝ) = -k0 := by exact_mod_cast (by omega : k = -k0)
        rw [this] at u; constructor <;> linarith [u.1, u.2]
      · have : (k:ℝ) = 1 - k0 := by exact_mod_cast (by omega : k = 1 - k0)
        rw [this] at u; exfalso; have := u.2; rw [t1] at this; linarith [b.2]
    · rintro ⟨u, v⟩; refine ⟨-k0, ?_, ?_⟩ <;> push_cast <;> linarith
  · rw [if_pos h']
    constructor
    · rintro ⟨k, u⟩
      rcases bd k u with q | q
      · have : (k:ℝ) = -k0 := by exact_mod_cast (by omega : k = -k0)
        rw [this] at u; left; linarith [u.1]
      · have : (k:ℝ) = 1 - k0 := by exact_mod_cast (by omega : k = 1 - k0)
        rw [this] at u; right; linarith [u.2]
    · rintro (u | u)
      · refine ⟨-k0, ?_, ?_⟩ <;> push_cast <;> linarith [b.1]
      · refine ⟨1 - k0, ?_, ?_⟩ <;> push_cast <;> linarith [a.2]
/-- measure of the interval -/
lemma inT_vol (Q : Box) (hl : Q.len < J) : volume ({t | inT Q J t} ∩ Set.Ioo 0 (J:ℝ)) ≤ ENNReal.ofReal Q.len := by
  classical
  have a := md_pos (J := J) Q.t0; have b := mdR_pos (J := J) Q.t1
  rcases arc (J := J) Q hl with ⟨h, h'⟩ | ⟨h, h'⟩
  · refine (measure_mono fun t ht => show t ∈ Set.Ioo (md J Q.t0) (mdR J Q.t1) from ?_).trans ?_
    · have := (inT_iff Q hl ht.2.1 ht.2.2).1 ht.1; rwa [if_neg h'] at this
    · rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine (measure_mono fun t ht => show t ∈ Set.Ioo (md J Q.t0) J ∪ Set.Ioo 0 (mdR J Q.t1) from ?_).trans ((measure_union_le _ _).trans ?_)
    · have := (inT_iff Q hl ht.2.1 ht.2.2).1 ht.1; rw [if_pos h'] at this
      exact this.imp (fun h => ⟨h, ht.2.2⟩) fun h => ⟨ht.2.1, h⟩
    · rw [Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_add (by linarith [a.2]) (by linarith [b.1])]; exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ## letters along one site -/
section one
variable (ω : Hs d) (x : Pl d)
/-- actions at `x` -/
def At (i : Fin ω.1.1) : Prop := (tu (ω.1.2.2 i) x).isSome = true
instance (i) : Decidable (At ω x i) := inferInstanceAs (Decidable (_ = _))
def outL (i : Fin ω.1.1) : Letter := ((tu (ω.1.2.2 i) x).getD (.e, .e)).2
def inL (i : Fin ω.1.1) : Letter := ((tu (ω.1.2.2 i) x).getD (.e, .e)).1
/-- change of charge at `x` -/
def dnx (i : Fin ω.1.1) : ℤ := if At ω x i then (outL ω x i).n - (inL ω x i).n else 0
variable {ω x}
lemma vl_last {t : ℝ} {i : Fin ω.1.1} (h1 : ω.2 i ≤ t) (h2 : At ω x i) (h3 : ∀ j, ω.2 j ≤ t → At ω x j → j ≤ i) : vl ω x t = outL ω x i := by
  have hS : (Finset.univ.filter fun i => ω.2 i ≤ t ∧ (tu (ω.1.2.2 i) x).isSome = true).Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩
  have e : (Finset.univ.filter fun i => ω.2 i ≤ t ∧ (tu (ω.1.2.2 i) x).isSome = true).max' hS = i :=
    le_antisymm (by have := (Finset.mem_filter.1 (Finset.max'_mem _ hS)).2; exact h3 _ this.1 this.2) (Finset.le_max' _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩))
  unfold vl; dsimp only; rw [dif_pos hS, e]; rfl
lemma vl_none {t : ℝ} (h : ∀ j, ω.2 j ≤ t → ¬ At ω x j) : vl ω x t = ω.1.2.1 x := by
  have hS : ¬ (Finset.univ.filter fun i => ω.2 i ≤ t ∧ (tu (ω.1.2.2 i) x).isSome = true).Nonempty := fun ⟨i, hi⟩ => h i (Finset.mem_filter.1 hi).2.1 (Finset.mem_filter.1 hi).2.2
  unfold vl; dsimp only; rw [dif_neg hS]
lemma vm_last {t : ℝ} {i : Fin ω.1.1} (h1 : ω.2 i < t) (h2 : At ω x i) (h3 : ∀ j, ω.2 j < t → At ω x j → j ≤ i) : vm ω x t = outL ω x i := by
  have hS : (Finset.univ.filter fun i => ω.2 i < t ∧ (tu (ω.1.2.2 i) x).isSome = true).Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩
  have e : (Finset.univ.filter fun i => ω.2 i < t ∧ (tu (ω.1.2.2 i) x).isSome = true).max' hS = i :=
    le_antisymm (by have := (Finset.mem_filter.1 (Finset.max'_mem _ hS)).2; exact h3 _ this.1 this.2) (Finset.le_max' _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩))
  unfold vm; dsimp only; rw [dif_pos hS, e]; rfl
lemma vm_none {t : ℝ} (h : ∀ j, ω.2 j < t → ¬ At ω x j) : vm ω x t = ω.1.2.1 x := by
  have hS : ¬ (Finset.univ.filter fun i => ω.2 i < t ∧ (tu (ω.1.2.2 i) x).isSome = true).Nonempty := fun ⟨i, hi⟩ => h i (Finset.mem_filter.1 hi).2.1 (Finset.mem_filter.1 hi).2.2
  unfold vm; dsimp only; rw [dif_neg hS]
/-- the last action at `x` before (or at) a time, if there is one -/
lemma last_ex (p : ℝ → Prop) (h : ∃ i, p (ω.2 i) ∧ At ω x i) : ∃ i, p (ω.2 i) ∧ At ω x i ∧ ∀ j, p (ω.2 j) → At ω x j → j ≤ i := by
  classical
  obtain ⟨i, h⟩ := h
  have hS : (Finset.univ.filter fun i => p (ω.2 i) ∧ At ω x i).Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  have := (Finset.mem_filter.1 (Finset.max'_mem _ hS)).2
  exact ⟨_, this.1, this.2, fun j h1 h2 => Finset.le_max' _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)⟩
/-- no action at `x` in `(a,b)`: the letter does not change -/
lemma vm_eq_vl {a b : ℝ} (hab : a < b) (h : ∀ i, a < ω.2 i → ω.2 i < b → ¬ At ω x i) : vm ω x b = vl ω x a := by
  by_cases hs : ∃ i, ω.2 i ≤ a ∧ At ω x i
  · obtain ⟨i, h1, h2, h3⟩ := last_ex (· ≤ a) hs
    rw [vl_last h1 h2 h3]
    refine vm_last (h1.trans_lt hab) h2 fun j hj ha => h3 j ?_ ha
    by_contra hn; exact h j (not_le.1 hn) hj ha
  · push_neg at hs
    rw [vl_none hs]
    refine vm_none fun j hj ha => ?_
    rcases le_or_gt (ω.2 j) a with h' | h'
    · exact hs j h' ha
    · exact h j h' hj ha
lemma can_mono (hc : Can J ω) {i j : Fin ω.1.1} (h : ω.2 i < ω.2 j) : i < j := by
  by_contra hn
  rcases (not_lt.1 hn).eq_or_lt with h' | h'
  · rw [h'] at h; exact lt_irrefl _ h
  · have := Prod.Lex.toLex_lt_toLex.1 (hc.ord h'); rcases this with q | q
    · exact lt_asymm h q
    · exact absurd q.1 h.ne'
lemma can_le (hc : Can J ω) {i j : Fin ω.1.1} (h : i ≤ j) : ω.2 i ≤ ω.2 j := by by_contra hn; exact absurd (can_mono hc (not_le.1 hn)) (not_lt.2 h)
lemma tu_mem {a : Ac d} {p} (h : tu a x = some p) : (x, p) ∈ uo a := by
  unfold tu at h
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
  have h1 := List.mem_of_find?_eq_some hu
  have h2 : u.1 = x := by simpa using List.find?_some hu
  rw [← h2]; exact h1
lemma at_mem {i : Fin ω.1.1} (h : At ω x i) : (x, inL ω x i, outL ω x i) ∈ uo (ω.1.2.2 i) := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
  have : (inL ω x i, outL ω x i) = p := by unfold inL outL; rw [hp]; rfl
  rw [this]; exact tu_mem hp
/-- two actions at `x` have different times -/
lemma at_uniq (hc : Can J ω) {i j : Fin ω.1.1} (h : ω.2 i = ω.2 j) (hi : At ω x i) (hj : At ω x j) : i = j := by
  by_contra hn; exact hc.dj i j hn h _ (at_mem hi) _ (at_mem hj) rfl
/-- just after an action -/
lemma vl_at (hc : Can J ω) {i : Fin ω.1.1} (hi : At ω x i) : vl ω x (ω.2 i) = outL ω x i :=
  vl_last le_rfl hi fun j hj ha => by
    rcases hj.eq_or_lt with h | h
    · exact (at_uniq hc h ha hi).le
    · exact (can_mono hc h).le
/-- **telescoping** along a consistent stretch -/
theorem tele (hc : Can J ω) {a : ℝ} : ∀ (n : ℕ) {b : ℝ}, a < b → (Finset.univ.filter fun i => (a < ω.2 i ∧ ω.2 i < b) ∧ At ω x i).card = n → (∀ i, a < ω.2 i → ω.2 i < b → At ω x i → vm ω x (ω.2 i) = inL ω x i) →
    ((vm ω x b).n - (vl ω x a).n : ℤ) = ∑ i, if a < ω.2 i ∧ ω.2 i < b then dnx ω x i else 0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b hab hn hC
    by_cases hs : ∃ i, (a < ω.2 i ∧ ω.2 i < b) ∧ At ω x i
    · obtain ⟨m, h1, h2, h3⟩ := last_ex (fun t => a < t ∧ t < b) hs
      have e1 : vm ω x b = outL ω x m := vm_last h1.2 h2 fun j hj ha => by
        by_cases q : a < ω.2 j
        · exact h3 j ⟨q, hj⟩ ha
        · exact (can_mono hc ((not_lt.1 q).trans_lt h1.1)).le
      have sub : (Finset.univ.filter fun i => (a < ω.2 i ∧ ω.2 i < ω.2 m) ∧ At ω x i) ⊂ Finset.univ.filter fun i => (a < ω.2 i ∧ ω.2 i < b) ∧ At ω x i := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun i hi => ?_, fun he => ?_⟩
        · have := (Finset.mem_filter.1 hi).2; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨this.1.1, this.1.2.trans h1.2⟩, this.2⟩
        · have : m ∈ Finset.univ.filter fun i => (a < ω.2 i ∧ ω.2 i < ω.2 m) ∧ At ω x i := he ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩
          exact lt_irrefl _ (Finset.mem_filter.1 this).2.1.2
      have h := ih _ (hn ▸ Finset.card_lt_card sub) h1.1 rfl fun i p q => hC i p (q.trans h1.2)
      rw [hC m h1.1 h1.2 h2] at h
      have key : ∀ i, (if a < ω.2 i ∧ ω.2 i < b then dnx ω x i else 0) = (if a < ω.2 i ∧ ω.2 i < ω.2 m then dnx ω x i else 0) + if i = m then dnx ω x i else 0 := fun i => by
        by_cases him : i = m
        · subst him; rw [if_pos h1, if_neg fun h => lt_irrefl _ h.2, if_pos rfl, zero_add]
        rw [if_neg him, add_zero]
        by_cases ha : At ω x i
        · by_cases q : a < ω.2 i ∧ ω.2 i < b
          · have le := can_le hc (h3 i q ha)
            have : ω.2 i < ω.2 m := lt_of_le_of_ne le fun h => him (at_uniq hc h ha h2)
            rw [if_pos q, if_pos ⟨q.1, this⟩]
          · rw [if_neg q, if_neg fun h => q ⟨h.1, h.2.trans h1.2⟩]
        · have : dnx ω x i = 0 := if_neg ha
          simp [this]
      rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, ← h, Finset.sum_ite_eq' Finset.univ m, if_pos (Finset.mem_univ _), e1]
      have : dnx ω x m = (outL ω x m).n - (inL ω x m).n := if_pos h2
      rw [this]; ring
    · push_neg at hs
      rw [vm_eq_vl hab fun i p q => hs i ⟨p, q⟩, sub_self]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      split_ifs with q
      · exact if_neg (hs i q)
      · rfl
end one
end FH.R6
#print axioms FH.R6.inT_iff
#print axioms FH.R6.inT_vol
#print axioms FH.R6.tele
