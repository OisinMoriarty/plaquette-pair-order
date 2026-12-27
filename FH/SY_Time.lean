/-
FH.SY_Time: **change of times that keeps the order type**, for the measurability clause of C.11(c). If two lists of times have the same order among themselves and with the integers, a strictly increasing bijection `ph` of `ℝ` that fixes the integers carries one to the other; for a fixed argument it is measurable in the target list.
It carries histories to histories (`tr`) and a history that shows `h(ts₀)` in `X` to one that shows `h(ts)` (`shw_tr`). No axioms, no `sorry`.
-/
import FH.R6_Pref
open MeasureTheory
set_option linter.all false
noncomputable section
namespace FH.SY
open FH.C FH.PA FH.PB
open FHG hiding Fld C17
open FH (Unit1 Timed runUnits run chron wordAt cellTime History)
/-! ## the bijection -/
section ph
variable {n : ℕ}
/-- integers and times -/
def pt (ts : Fin n → ℝ) : ℤ ⊕ Fin n → ℝ | .inl m => m | .inr i => ts i
def SameT (t0 t1 : Fin n → ℝ) : Prop := ∀ a b, pt t0 a ≤ pt t0 b ↔ pt t1 a ≤ pt t1 b
structure Br (p : ℤ ⊕ Fin n → ℝ) (s : ℝ) (lo hi : ℤ ⊕ Fin n) : Prop where
  l : p lo ≤ s
  h : s < p hi
  lm : ∀ a, p a ≤ s → p a ≤ p lo
  hm : ∀ a, s < p a → p hi ≤ p a
lemma br_ex (ts : Fin n → ℝ) (s : ℝ) : ∃ lo hi, Br (pt ts) s lo hi := by
  classical
  let A : Finset (ℤ ⊕ Fin n) := insert (.inl ⌊s⌋) ((Finset.univ.filter fun i => ts i ≤ s).image .inr)
  let B : Finset (ℤ ⊕ Fin n) := insert (.inl (⌊s⌋ + 1)) ((Finset.univ.filter fun i => s < ts i).image .inr)
  obtain ⟨lo, hl, lm⟩ := A.exists_max_image (pt ts) ⟨_, Finset.mem_insert_self _ _⟩
  obtain ⟨hi, hh, hm⟩ := B.exists_min_image (pt ts) ⟨_, Finset.mem_insert_self _ _⟩
  refine ⟨lo, hi, ?_, ?_, ?_, ?_⟩
  · rcases Finset.mem_insert.1 hl with rfl | h
    · exact Int.floor_le s
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h; exact (Finset.mem_filter.1 hi).2
  · rcases Finset.mem_insert.1 hh with rfl | h
    · show s < ((⌊s⌋ + 1 : ℤ) : ℝ); push_cast; exact Int.lt_floor_add_one s
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h; exact (Finset.mem_filter.1 hi).2
  · rintro (m | i) h
    · refine le_trans ?_ (lm _ (Finset.mem_insert_self _ _))
      show (m : ℝ) ≤ ((⌊s⌋ : ℤ) : ℝ); exact_mod_cast Int.le_floor.2 h
    · exact lm _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)))
  · rintro (m | i) h
    · refine (hm _ (Finset.mem_insert_self _ _)).trans ?_
      show ((⌊s⌋ + 1 : ℤ) : ℝ) ≤ (m : ℝ); exact_mod_cast Int.floor_lt.2 h
    · exact hm _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)))
def fm (a b a' b' s : ℝ) : ℝ := a' + (s - a) / (b - a) * (b' - a')
/-- the bijection -/
def ph (t0 t1 : Fin n → ℝ) (s : ℝ) : ℝ := fm (pt t0 (br_ex t0 s).choose) (pt t0 (br_ex t0 s).choose_spec.choose) (pt t1 (br_ex t0 s).choose) (pt t1 (br_ex t0 s).choose_spec.choose) s
lemma pt_meas (a : ℤ ⊕ Fin n) : Measurable fun ts : Fin n → ℝ => pt ts a := by
  rcases a with m | i
  · exact measurable_const
  · exact measurable_pi_apply i
lemma ph_meas (t0 : Fin n → ℝ) (s : ℝ) : Measurable fun t1 => ph t0 t1 s :=
  (pt_meas _).add (measurable_const.mul ((pt_meas _).sub (pt_meas _)))
variable {t0 t1 : Fin n → ℝ} (H : SameT t0 t1)
include H
lemma st_eq {a b} (h : pt t0 a = pt t0 b) : pt t1 a = pt t1 b := le_antisymm ((H a b).1 h.le) ((H b a).1 h.ge)
lemma st_lt {a b} : pt t0 a < pt t0 b ↔ pt t1 a < pt t1 b := by rw [← not_le, ← not_le, H]
lemma ph_eq {s : ℝ} {lo hi} (h : Br (pt t0) s lo hi) : ph t0 t1 s = fm (pt t0 lo) (pt t0 hi) (pt t1 lo) (pt t1 hi) s := by
  have h' := (br_ex t0 s).choose_spec.choose_spec
  have e1 : pt t0 (br_ex t0 s).choose = pt t0 lo := le_antisymm (h.lm _ h'.l) (h'.lm _ h.l)
  have e2 : pt t0 (br_ex t0 s).choose_spec.choose = pt t0 hi := le_antisymm (h'.hm _ h.h) (h.hm _ h'.h)
  unfold ph; rw [e1, e2, st_eq H e1, st_eq H e2]
omit H in
lemma fm_br {a b a' b' s : ℝ} (h1 : a ≤ s) (h2 : s < b) (h3 : a' < b') : a' ≤ fm a b a' b' s ∧ fm a b a' b' s < b' := by
  have d : 0 < b - a := by linarith
  have q0 : 0 ≤ (s - a) / (b - a) := div_nonneg (by linarith) d.le
  have q1 : (s - a) / (b - a) < 1 := (div_lt_one d).2 (by linarith)
  unfold fm; constructor <;> nlinarith
lemma ph_br {s : ℝ} {lo hi} (h : Br (pt t0) s lo hi) : pt t1 lo ≤ ph t0 t1 s ∧ ph t0 t1 s < pt t1 hi := by
  rw [ph_eq H h]; exact fm_br h.l h.h ((st_lt H).1 (h.l.trans_lt h.h))
lemma ph_mono : StrictMono (ph t0 t1) := fun s s' hs => by
  obtain ⟨lo, hi, h⟩ := br_ex t0 s
  obtain ⟨lo', hi', h'⟩ := br_ex t0 s'
  rcases (h'.lm lo (h.l.trans hs.le)).lt_or_eq with e | e
  · have a : s < pt t0 lo' := by by_contra c; exact absurd (h.lm _ (not_lt.1 c)) (not_le.2 e)
    exact (ph_br H h).2.trans_le (((H _ _).1 (h.hm _ a)).trans (ph_br H h').1)
  · have e2 : pt t0 hi = pt t0 hi' := le_antisymm (h.hm _ (hs.trans h'.h)) (h'.hm _ (by
      by_contra c; have := h'.lm _ (not_lt.1 c); rw [← e] at this; exact absurd (h.l.trans_lt h.h) (not_lt.2 this)))
    rw [ph_eq H h, ph_eq H h', ← e, ← e2, ← st_eq H e, ← st_eq H e2]
    have d : 0 < pt t0 hi - pt t0 lo := by linarith [h.l, h.h]
    have d' : 0 < pt t1 hi - pt t1 lo := by linarith [(st_lt H).1 (h.l.trans_lt h.h)]
    unfold fm
    have : (s - pt t0 lo) / (pt t0 hi - pt t0 lo) < (s' - pt t0 lo) / (pt t0 hi - pt t0 lo) := div_lt_div_of_pos_right (by linarith) d
    nlinarith
lemma ph_pt (a) : ph t0 t1 (pt t0 a) = pt t1 a := by
  obtain ⟨lo, hi, h⟩ := br_ex t0 (pt t0 a)
  have e : pt t0 lo = pt t0 a := le_antisymm h.l (h.lm _ le_rfl)
  rw [ph_eq H h, ← st_eq H e]; unfold fm; rw [e]; simp
lemma ph_int (m : ℤ) : ph t0 t1 m = m := ph_pt H (.inl m)
lemma ph_ts (i) : ph t0 t1 (t0 i) = t1 i := ph_pt H (.inr i)
lemma ph_surj (t : ℝ) : ∃ s, ph t0 t1 s = t := by
  obtain ⟨lo, hi, h⟩ := br_ex t1 t
  have l0 := (st_lt H).2 (h.l.trans_lt h.h)
  have l1 := h.l.trans_lt h.h
  obtain ⟨b1, b2⟩ := fm_br h.l h.h l0
  set s := fm (pt t1 lo) (pt t1 hi) (pt t0 lo) (pt t0 hi) t with hs
  have b : Br (pt t0) s lo hi := ⟨b1, b2, fun a ha => (H _ _).2 (h.lm _ (by
      by_contra c; exact absurd ((H _ _).2 (h.hm _ (not_le.1 c))) (not_le.2 (ha.trans_lt b2)))), fun a ha => (H _ _).2 (h.hm _ (by
      by_contra c; exact absurd ((H _ _).2 (h.lm _ (not_lt.1 c))) (not_le.2 (b1.trans_lt ha))))⟩
  refine ⟨s, ?_⟩
  rw [ph_eq H b, hs]; unfold fm
  have d0 : pt t0 hi - pt t0 lo ≠ 0 := by linarith
  have d1 : pt t1 hi - pt t1 lo ≠ 0 := by linarith
  field_simp; ring
omit H in
lemma sameT_symm (H : SameT t0 t1) : SameT t1 t0 := fun a b => (H a b).symm
end ph

/-! ## histories -/
section hist
variable {φ : ℝ → ℝ} (hφ : StrictMono φ) (hi : ∀ m : ℤ, φ m = m)
def mpT (φ : ℝ → ℝ) (b : Timed) : Timed := ⟨φ b.t, b.us, b.pin⟩
def mpH (φ : ℝ → ℝ) (h : History) : History := ⟨h.w, h.acts.map (mpT φ)⟩
lemma run_mp (φ : ℝ → ℝ) : ∀ (l : List Timed) (w), run (l.map (mpT φ)) w = run l w
  | [], w => rfl
  | b :: l, w => by
    simp only [List.map_cons, run]
    show (runUnits b.us w).bind _ = _
    congr 1; funext w'; exact run_mp φ l w'
include hφ in
lemma wordAt_mp (h : History) (t : ℝ) : wordAt (mpH φ h).w (mpH φ h).acts (φ t) = wordAt h.w h.acts t := by
  have e : (mpH φ h).acts.filter (fun b => decide (b.t ≤ φ t)) = (h.acts.filter fun b => decide (b.t ≤ t)).map (mpT φ) := by
    show (h.acts.map (mpT φ)).filter _ = _
    rw [List.filter_map]; congr 1; refine List.filter_congr fun b _ => ?_
    simp only [Function.comp, mpT, decide_eq_decide]; exact hφ.le_iff_le
  have c : ∀ l : List Timed, chron (l.map (mpT φ)) = (chron l).map (mpT φ) := fun l => by
    unfold chron; rw [List.map_mergeSort]
    intro x _ y _; simp only [mpT, decide_eq_decide]; exact hφ.le_iff_le.symm
  unfold wordAt; rw [e, c, run_mp]; rfl
include hφ hi in
lemma fl_mp (t : ℝ) : ⌊φ t⌋ = ⌊t⌋ := Int.floor_eq_iff.2 ⟨by rw [← hi]; exact hφ.monotone (Int.floor_le t), by
  have := hφ (Int.lt_floor_add_one t); rw [show ((⌊t⌋ : ℝ) + 1) = ((⌊t⌋ + 1 : ℤ) : ℝ) by push_cast; ring, hi] at this; push_cast at this; exact this⟩
variable {d : ℕ} [NeZero d] {J : ℕ}
include hφ hi in
lemma seen_mp (X : Finset Cell) (h : History) (t : ℝ) : seen d X (mpH φ h) (φ t) = seen d X h t ∧ seenP X (mpH φ h) (φ t) = seenP X h t := by
  constructor
  · funext v; refine propext ⟨?_, ?_⟩
    · rintro ⟨b, hb, e, u, hu, hX, rfl⟩
      obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hb
      exact ⟨b, hb', hφ.injective e, u, hu, by rwa [fl_mp hφ hi] at hX, rfl⟩
    · rintro ⟨b, hb, e, u, hu, hX, rfl⟩
      exact ⟨mpT φ b, List.mem_map_of_mem hb, congrArg φ e, u, hu, by rwa [fl_mp hφ hi], rfl⟩
  · refine propext ⟨?_, ?_⟩
    · rintro ⟨b, hb, e, hp, u, hu, hX⟩
      obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hb
      exact ⟨b, hb', hφ.injective e, hp, u, hu, by rwa [fl_mp hφ hi] at hX⟩
    · rintro ⟨b, hb, e, hp, u, hu, hX⟩
      exact ⟨mpT φ b, List.mem_map_of_mem hb, congrArg φ e, hp, u, hu, by rwa [fl_mp hφ hi]⟩
include hφ hi in
lemma occ_mp (X : Finset Cell) (h : History) (t : ℝ) : (Occ X (mpH φ h) (φ t) : Ac d → Prop) = Occ X h t := by
  obtain ⟨e1, e2⟩ := seen_mp (d := d) hφ hi X h t
  have : (isEv X (mpH φ h) (φ t) : EvT d → Prop) = isEv X h t := by unfold isEv; rw [e1, e2]
  funext a; cases a <;> simp only [Occ, this, e1]
/-- the torus history with changed times -/
def trS (φ : ℝ → ℝ) (ω : Hs d) : Hs d := ⟨ω.1, fun i => φ (ω.2 i)⟩
include hφ in
lemma vl_tr (ω : Hs d) (x t) : vl (trS φ ω) x (φ t) = vl ω x t := by
  unfold vl trS; simp only [hφ.le_iff_le]
include hφ in
lemma acs_tr (ω : Hs d) (t a) : (φ t, a) ∈ acs (trS φ ω) ↔ (t, a) ∈ acs ω := by
  unfold acs trS; simp only [List.mem_ofFn, Prod.mk.injEq, hφ.injective.eq_iff]
include hφ hi in
lemma can_tr {ω : Hs d} (h : Can J ω) : Can J (trS φ ω) where
  ord i j hij := by
    have := h.ord hij
    simp only [key, Prod.Lex.toLex_lt_toLex] at this ⊢
    rcases this with a | ⟨a, b⟩
    · exact .inl (hφ a)
    · exact .inr ⟨congrArg φ a, b⟩
  tm i := by
    have a := hφ (h.tm i).1; have b := hφ (h.tm i).2
    have z := hi 0; have j := hi J
    push_cast at z j; rw [z] at a; rw [j] at b; exact ⟨a, b⟩
  gd := h.gd
  dj i j hij e := h.dj i j hij (hφ.injective e)
def tr (φ : ℝ → ℝ) (hφ : StrictMono φ) (hi : ∀ m : ℤ, φ m = m) (ω : HB d J) : HB d J := ⟨trS φ ω.1, can_tr hφ hi ω.2⟩
/-- **transport** -/
lemma shw_tr (hs : ∀ t, ∃ s, φ s = t) {X : Finset Cell} {h : History} {ω : HB d J} (H : Shw X h ω) : Shw X (mpH φ h) (tr φ hφ hi ω) := by
  intro z hz t ht
  obtain ⟨s, rfl⟩ := hs t
  have hs' : s ∈ cellTime z.2 := by
    have f : ⌊φ s⌋ = z.2 := Int.floor_eq_iff.2 ⟨ht.1, ht.2⟩
    rw [fl_mp hφ hi] at f; have := Int.floor_eq_iff.1 f; exact ⟨this.1, this.2⟩
  obtain ⟨h1, h2⟩ := H z hz s hs'
  refine ⟨by rw [wordAt_mp hφ, ← h1]; exact vl_tr hφ _ _ _, fun a ha => ?_⟩
  rw [occ_mp hφ hi, ← h2 a ha]; exact acs_tr hφ _ _ _
include hφ hi in
lemma pin_mp (X : Finset Cell) (h : History) : pinIn X (mpH φ h) ↔ pinIn X h := by
  have k : ∀ (t : ℝ) (m : ℤ), φ t ∈ cellTime m ↔ t ∈ cellTime m := fun t m => by
    have := fl_mp hφ hi t
    rw [show (φ t ∈ cellTime m) ↔ ⌊φ t⌋ = m from Int.floor_eq_iff.symm, show (t ∈ cellTime m) ↔ ⌊t⌋ = m from Int.floor_eq_iff.symm, this]
  constructor
  · rintro ⟨a, ha, hp, u, hu, z, hz, e, c⟩
    obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
    exact ⟨a, ha', hp, u, hu, z, hz, e, (k _ _).1 c⟩
  · rintro ⟨a, ha, hp, u, hu, z, hz, e, c⟩
    exact ⟨mpT φ a, List.mem_map_of_mem ha, hp, u, hu, z, hz, e, (k _ _).2 c⟩
end hist
/-! ## two torus histories that show the same agree -/
section agr
variable {d J : ℕ} [NeZero d] [NeZero J]
lemma tj_inj {a b : ℤ} (h : PA.tj J  a = PA.tj J b) (a0 : 0 ≤ a) (a1 : a < J) (b0 : 0 ≤ b) (b1 : b < J) : a = b := by
  have := congrArg Fin.val h
  simp only [PA.tj] at this
  rw [Int.emod_eq_of_lt a0 a1, Int.emod_eq_of_lt b0 b1] at this; omega
lemma tj_succ (m : ℤ) : PA.tj J  (((PA.tj J  (m - 1)) : ℕ) + 1) = PA.tj J m := by
  apply Fin.ext
  have p := NeZero.pos J
  have := Int.emod_nonneg (m - 1) (b := J) (by omega)
  simp only [PA.tj]; rw [Int.toNat_of_nonneg this]; congr 1
  rw [Int.emod_add_emod]; congr 1; ring
lemma hul_cell {Y : Finset (RC d J)} {x : Pl d} {t : ℝ} (h : cellR (x, t) ∈ Y) : (x, PA.tj J ⌊t⌋) ∈ hul (d := d) (J := J) Y := by
  classical
  unfold hul; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
  unfold cellR at h; dsimp only at h
  split_ifs at h
  · refine .inr ⟨2, .inr ⟨_, ?_, h⟩⟩
    unfold nxt; rw [if_neg (by decide), if_neg (by decide)]
    exact Prod.ext rfl (tj_succ _)
  · exact .inl h
lemma shw_agr {Z : Finset Cell} (hZ : ∀ z ∈ Z, 0 ≤ z.2 ∧ z.2 < J) {h : History} {ω ω' : HB d J} (H : Shw Z h ω) (H' : Shw Z h ω') {Y : Finset (RC d J)}
    (hY : hul (d := d) (J := J) Y = Z.image fun z => (tp d z.1, PA.tj J z.2)) : agB Y ω ω' := by
  have key : ∀ (x : Pl d) (t : ℝ), 0 ≤ t → t < J → cellR (x, t) ∈ Y → vl ω.1 x t = vl ω'.1 x t ∧ ∀ a : Ac d, (∃ u ∈ uo a, u.1 = x) → ((t, a) ∈ acs ω.1 ↔ (t, a) ∈ acs ω'.1) := fun x t t0 t1 hc => by
    have := hul_cell hc
    rw [hY] at this
    obtain ⟨z, hz, e⟩ := Finset.mem_image.1 this
    have e1 : tp d z.1 = x := congrArg Prod.fst e
    have f1 : ⌊t⌋ < (J:ℤ) := Int.floor_lt.2 (by exact_mod_cast t1)
    have e2 : z.2 = ⌊t⌋ := tj_inj (congrArg Prod.snd e) (hZ z hz).1 (hZ z hz).2 (Int.floor_nonneg.2 t0) f1
    have ht : t ∈ cellTime z.2 := by rw [e2]; exact ⟨Int.floor_le t, Int.lt_floor_add_one t⟩
    subst e1
    obtain ⟨a1, a2⟩ := H z hz t ht
    obtain ⟨b1, b2⟩ := H' z hz t ht
    exact ⟨a1.trans b1.symm, fun a ha => (a2 a ha).trans (b2 a ha).symm⟩
  refine ⟨fun x t t0 t1 hc => key x t t0.le t1 hc, fun x hc => ?_⟩
  have J0 : (0:ℝ) < J := by exact_mod_cast NeZero.pos J
  have v0 : ∀ ω : HB d J, vl ω.1 x 0 = ω.1.1.2.1 x := fun ω => by
    unfold vl; dsimp only; rw [dif_neg]
    rintro ⟨i, hi⟩
    exact absurd (Finset.mem_filter.1 hi).2.1 (not_le.2 (ω.2.tm i).1)
  rw [← v0 ω, ← v0 ω']; exact (key x 0 le_rfl J0 hc).1
end agr
end FH.SY
#print axioms FH.SY.shw_tr
#print axioms FH.SY.shw_agr
#print axioms FH.SY.ph_surj
