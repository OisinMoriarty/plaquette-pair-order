/-
FH.R4_Refl5: **`even` proved**: the periodic kernel of Part G is even in every component of the tilt (`Zper_refl`), for every potential with `PotOkM` (field `refl`, periods). So `EvenP` (R3 assumption `even`) is a theorem
(`evenP`). No axioms, no `sorry`.
-/
import FH.R4_Refl4
import FH.R3_Out
open MeasureTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.R4
open FH FHG FH.R3
variable {d J n : ℕ}
theorem red_iff {x y : Site} : redT d x = redT d y ↔ (d:ℤ) ∣ y.1 - x.1 ∧ (d:ℤ) ∣ y.2 - x.2 := by
  unfold redT; rw [Prod.ext_iff]
  exact and_congr ⟨Int.ModEq.dvd, fun h => Int.modEq_of_dvd h⟩ ⟨Int.ModEq.dvd, fun h => Int.modEq_of_dvd h⟩
theorem red_red (x : Site) : redT d (redT d x) = redT d x := by simp [redT]
theorem red_rf (ax : Bool) {x y : Site} : redT d (reflSite ax x) = redT d (reflSite ax y) ↔ redT d x = redT d y := by
  have k : ∀ a b : ℤ, (d:ℤ) ∣ -a + b ↔ (d:ℤ) ∣ a - b := fun a b => by rw [show -a + b = -(a - b) by ring, dvd_neg]
  rw [red_iff, red_iff]; cases ax <;> simp only [reflSite] <;> simp [k]
theorem red_nbr {x y : Site} (h : redT d x = redT d y) (b : Bool) : redT d (nbr x b) = redT d (nbr y b) := by
  rw [red_iff] at h ⊢; cases b <;> simpa [nbr] using h
theorem rf_rf (ax : Bool) (x : Site) : reflSite ax (reflSite ax x) = x := by cases ax <;> simp [reflSite]
theorem nbr_rf (ax : Bool) (x : Site) : nbr (reflSite ax (nbr x ax)) ax = reflSite ax x := by cases ax <;> simp [reflSite, nbr]
theorem nbr_rf' {ax b : Bool} (h : b ≠ ax) (x : Site) : nbr (reflSite ax x) b = reflSite ax (nbr x b) := by cases ax <;> cases b <;> simp [reflSite, nbr] at h ⊢
theorem mem_bx (x : Site) : x ∈ (tbox d 1).sites ↔ (0 ≤ x.1 ∧ x.1 < d) ∧ (0 ≤ x.2 ∧ x.2 < d) := by simp [tbox, Box.sites]
theorem red_bx (hd : 0 < d) (x : Site) : redT d x ∈ (tbox d 1).sites := by
  have : (0:ℤ) < d := by exact_mod_cast hd
  rw [mem_bx]; exact ⟨⟨Int.emod_nonneg _ this.ne', Int.emod_lt_of_pos _ this⟩, Int.emod_nonneg _ this.ne', Int.emod_lt_of_pos _ this⟩
theorem bx_red {x : Site} (h : x ∈ (tbox d 1).sites) : redT d x = x := by
  rw [mem_bx] at h; exact Prod.ext (Int.emod_eq_of_lt h.1.1 h.1.2) (Int.emod_eq_of_lt h.2.1 h.2.2)
/-- the reflected site, in the box -/
def rs (d : ℕ) (ax : Bool) (x : Site) : Site := redT d (reflSite ax x)
theorem rs_bx (hd : 0 < d) (ax : Bool) (x : Site) : rs d ax x ∈ (tbox d 1).sites := red_bx hd _
theorem red_rs (ax : Bool) (x : Site) : redT d (rs d ax x) = rs d ax x := red_red _
theorem rs_red (ax : Bool) {x y : Site} (h : redT d x = redT d y) : rs d ax x = rs d ax y := (red_rf ax).2 h
theorem rs_rs (ax : Bool) (x : Site) : rs d ax (rs d ax x) = redT d x := by
  have : rs d ax (rs d ax x) = rs d ax (reflSite ax x) := rs_red ax (red_red _)
  rw [this]; unfold rs; rw [rf_rf]
/-- **reflection of an event** -/
def fe (d : ℕ) (ax : Bool) : FreeEvent → FreeEvent
  | .move x h a b a' b' => if x ∈ (tbox d 1).sites then (if h = ax then .move (rs d ax (nbr x h)) h b a b' a' else .move (rs d ax x) h a b a' b') else .move x h a b a' b'
  | .pin x a a' => if x ∈ (tbox d 1).sites then .pin (rs d ax x) a a' else .pin x a a'
theorem om (a b a' b') : ordMove b a b' a' = ordMove a b a' b' := by cases a <;> cases b <;> cases a' <;> cases b' <;> rfl
theorem fe_ok (hd : 0 < d) (ax : Bool) {f : FreeEvent} (h : okT d f) : okT d (fe d ax f) := by
  cases f with
  | move x h' a b a' b' =>
    obtain ⟨h1, h2⟩ := h
    unfold fe; dsimp only; rw [if_pos h1]
    split_ifs
    · exact ⟨red_bx hd _, by rw [om]; exact h2⟩
    · exact ⟨red_bx hd _, h2⟩
  | pin x a a' => obtain ⟨h1, h2⟩ := h; unfold fe; dsimp only; rw [if_pos h1]; exact ⟨red_bx hd _, h2⟩
theorem fe_fe (hd : 0 < d) (ax : Bool) (f : FreeEvent) : fe d ax (fe d ax f) = f := by
  cases f with
  | move x h' a b a' b' =>
    by_cases h1 : x ∈ (tbox d 1).sites
    · by_cases h2 : h' = ax
      · subst h2
        have e : fe d h' (.move x h' a b a' b') = .move (rs d h' (nbr x h')) h' b a b' a' := by simp [fe, h1]
        have e2 : ∀ y, y ∈ (tbox d 1).sites → fe d h' (.move y h' b a b' a') = .move (rs d h' (nbr y h')) h' a b a' b' := fun y hy => by simp [fe, hy]
        rw [e, e2 _ (rs_bx hd _ _)]
        congr 1
        have : redT d (nbr (rs d h' (nbr x h')) h') = redT d (reflSite h' x) := by
          rw [← nbr_rf h' x]; exact red_nbr (red_red _) h'
        rw [rs_red h' this]; unfold rs; rw [rf_rf, bx_red h1]
      · have e : ∀ y, y ∈ (tbox d 1).sites → fe d ax (.move y h' a b a' b') = .move (rs d ax y) h' a b a' b' := fun y hy => by simp [fe, hy, h2]
        rw [e x h1, e _ (rs_bx hd _ _), rs_rs, bx_red h1]
    · have e : fe d ax (.move x h' a b a' b') = .move x h' a b a' b' := by simp [fe, h1]
      rw [e, e]
  | pin x a a' =>
    by_cases h1 : x ∈ (tbox d 1).sites
    · have e : ∀ y, y ∈ (tbox d 1).sites → fe d ax (.pin y a a') = .pin (rs d ax y) a a' := fun y hy => by simp [fe, hy]
      rw [e x h1, e _ (rs_bx hd _ _), rs_rs, bx_red h1]
    · have e : fe d ax (.pin x a a') = .pin x a a' := by simp [fe, h1]
      rw [e, e]
theorem fe_okiff (hd : 0 < d) (ax : Bool) (f : FreeEvent) : okT d (fe d ax f) ↔ okT d f := ⟨fun h => by rw [← fe_fe hd ax f]; exact fe_ok hd ax h, fe_ok hd ax⟩
theorem fe_has (ax : Bool) {f : FreeEvent} (h : okT d f) (x : Site) (a a' : Letter) : Has d (fe d ax f) (reflSite ax x) a a' ↔ Has d f x a a' := by
  have k : ∀ {y z : Site}, redT d z = redT d (reflSite ax y) → (redT d z = redT d (reflSite ax x) ↔ redT d y = redT d x) := fun h => by rw [h]; exact red_rf ax
  cases f with
  | move y h' b c b' c' =>
    unfold fe Has; dsimp only; rw [if_pos h.1]
    split_ifs with e
    · subst e
      have k1 := k (y := nbr y h') (z := rs d h' (nbr y h')) (red_red _)
      have k2 := k (y := y) (z := nbr (rs d h' (nbr y h')) h') (by rw [← nbr_rf h' y]; exact red_nbr (red_red _) h')
      simp only [FreeEvent.units, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, k1, k2]
      exact or_comm
    · have k1 := k (y := y) (z := rs d ax y) (red_red _)
      have k2 := k (y := nbr y h') (z := nbr (rs d ax y) h') (by rw [← nbr_rf' e y]; exact red_nbr (red_red _) h')
      simp only [FreeEvent.units, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, k1, k2]
  | pin y b b' =>
    unfold fe Has; dsimp only; rw [if_pos h.1]
    simp only [FreeEvent.units, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, k (y := y) (z := rs d ax y) (red_red _)]
theorem fe_pin (ax : Bool) (f : FreeEvent) : (fe d ax f).isPin = f.isPin := by cases f <;> unfold fe <;> dsimp only <;> split_ifs <;> rfl
theorem fe_amp (ax : Bool) (P : Params) (g : ℝ) (f : FreeEvent) : amplitude P g (fe d ax f) = amplitude P g f := by cases f <;> unfold fe <;> dsimp only <;> split_ifs <;> rfl
def dsp (hor : Bool) : FreeEvent → ℝ
  | .move _ h a _ a' _ => if h = hor then ((a.n - a'.n : ℤ) : ℝ) else 0
  | .pin .. => 0
theorem dsp_mv (hor : Bool) (x h a b a' b') : dsp hor (.move x h a b a' b') = if h = hor then ((a.n - a'.n : ℤ) : ℝ) else 0 := rfl
theorem fe_dsp (ax hor : Bool) {f : FreeEvent} (h : okT d f) : dsp hor (fe d ax f) = if hor = ax then -dsp hor f else dsp hor f := by
  cases f with
  | move y h' b c b' c' =>
    have hn : ((c.n - c'.n : ℤ) : ℝ) = -((b.n - b'.n : ℤ) : ℝ) := by
      have := h.2; norm_cast
      revert this; cases b <;> cases c <;> cases b' <;> cases c' <;> decide
    unfold fe; dsimp only; rw [if_pos h.1]
    by_cases e : h' = ax
    · rw [if_pos e]; subst e; rw [dsp_mv, dsp_mv]
      by_cases e2 : h' = hor
      · subst e2; simp only [if_true]; exact hn
      · rw [if_neg e2, if_neg (Ne.symm e2), if_neg e2]
    · rw [if_neg e, dsp_mv, dsp_mv]
      by_cases e2 : h' = hor
      · subst e2; rw [if_neg e]
      · rw [if_neg e2]; split_ifs <;> simp
  | pin y b b' => unfold fe; dsimp only; rw [if_pos h.1]; unfold dsp; split_ifs <;> simp
theorem chron_bT {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} (hm : StrictMono ts) : chron (bT d ts ev) = bT d ts ev :=
  List.mergeSort_of_sorted (List.pairwise_ofFn.2 fun i j h => by simpa using (hm h).le)
theorem acts_bT (w : Word) {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} (hm : StrictMono ts) : (FH.P.TH d J w ts ev).acts = bT d ts ev := by
  have : (FH.P.TH d J w ts ev).nodes = [] := rfl
  unfold THist.acts; rw [this, List.nil_append]; exact chron_bT hm
theorem TV_off {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {x : Site} (h : redT d x ≠ x) : TV (bT d ts ev) x = [] := List.eq_nil_iff_forall_not_mem.2 fun q hq => by
  obtain ⟨a, ha, u, hu, hx, -⟩ := mem_TV.1 hq
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 hu
  exact h (by rw [← hx]; exact red_red _)
theorem run_bT {w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} (hd : 0 < d) : (∃ v, run (bT d ts ev) w = some v ∧ ∀ x ∈ (tbox d 1).sites, v x = w x) ↔ ∀ x, chain (TV (bT d ts ev) x) (w x) = some (w x) := by
  constructor
  · rintro ⟨v, h, h'⟩ x
    by_cases hx : redT d x = x
    · rw [(run_iff _ _ _).1 h x, h' x (by rw [← hx]; exact red_bx hd x)]
    · rw [TV_off hx]; rfl
  · intro h; exact ⟨w, (run_iff _ _ _).2 h, fun _ _ => rfl⟩
/-- the units at the image of a site -/
theorem TV_rs (hd : 2 ≤ d) (ax : Bool) {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} (hm : StrictMono ts) (ho : ∀ i, okT d (ev i)) (x : Site) :
    TV (bT d ts fun i => fe d ax (ev i)) (rs d ax x) = TV (bT d ts ev) (redT d x) := by
  refine (srt_bT hd hm _).eq (srt_bT hd hm _) fun q => ?_
  unfold rs; rw [mem_TVb, mem_TVb]
  exact exists_congr fun i => by rw [fe_has ax (ho i), fe_pin]
theorem dt_rs (hd : 2 ≤ d) (ax : Bool) {w w' : Word} (hw : ∀ x, w' x = w (reflSite ax x)) {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} (D : Dt d J w ts ev) : Dt d J w' ts fun i => fe d ax (ev i) := by
  have per : ∀ x, w' (redT d x) = w' x := fun x => by rw [hw, hw, ← D.per, (red_rf ax).2 (red_red x), D.per]
  refine ⟨D.mono, D.rng, fun i => fe_ok (by omega) ax (D.ok i), per, fun x => ?_⟩
  by_cases hx : redT d x = x
  · have e : rs d ax (reflSite ax x) = x := by unfold rs; rw [rf_rf, hx]
    have := TV_rs hd ax D.mono D.ok (reflSite ax x)
    rw [e] at this
    rw [this, hw, ← D.per]; exact D.run _
  · rw [TV_off hx]; rfl
theorem word_rs (hd : 2 ≤ d) (ax : Bool) {w w' : Word} (hw : ∀ x, w' x = w (reflSite ax x)) {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} (D : Dt d J w ts ev) (t : ℝ) (x : Site) :
    wordAt w' (bT d ts fun i => fe d ax (ev i)) t (rs d ax x) = wordAt w (bT d ts ev) t (redT d x) := by
  have o : ∀ (ev : Fin n → FreeEvent) x, One (bT d ts ev) x := fun ev x a ha => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha; exact unit_one hd _ _ (fun u v h => h) x
  have s : ∀ (ev : Fin n → FreeEvent) x, Dst (bT d ts ev) x := fun ev x => List.pairwise_ofFn.2 fun i j h _ _ => (D.mono h).ne
  have D' := dt_rs hd ax hw D
  have a := wordAt_site (o _) (s _) (fun x => by rw [chron_bT D.mono]; exact ⟨_, D'.run x⟩) t (rs d ax x)
  have b := wordAt_site (o _) (s _) (fun x => by rw [chron_bT D.mono]; exact ⟨_, D.run x⟩) t (redT d x)
  rw [chron_bT D.mono] at a b
  rw [TV_rs hd ax D.mono D.ok] at a
  have : w' (rs d ax x) = w (redT d x) := by unfold rs; rw [D'.per, hw, rf_rf, D.per]
  rw [this] at a
  exact Option.some.inj (a.trans b.symm)
theorem occ_rs (hd : 2 ≤ d) (ax : Bool) {w w' : Word} (hw : ∀ x, w' x = w (reflSite ax x)) {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} (D : Dt d J w ts ev) :
    (FH.P.TH d J w' ts fun i => fe d ax (ev i)).occ = (FH.P.TH d J w ts ev).occ := by
  unfold THist.occ; rw [acts_bT _ D.mono, acts_bT _ D.mono]
  congr 1; funext t; congr 1
  show ∑ x ∈ (tbox d 1).sites, _ = ∑ x ∈ (tbox d 1).sites, _
  refine Finset.sum_nbij' (rs d ax) (rs d ax) (fun x _ => red_bx (by omega) _) (fun x _ => red_bx (by omega) _) (fun x h => by rw [rs_rs, bx_red h]) (fun x h => by rw [rs_rs, bx_red h]) fun x h => ?_
  have := word_rs hd ax hw D t (rs d ax x)
  rw [rs_rs, bx_red h, red_rs] at this
  exact congrArg _ this
def rz (ax : Bool) (z : Fin 3 → ℝ) : Fin 3 → ℝ := ![if ax then -z 0 else z 0, if ax then z 1 else -z 1, z 2]
section
variable {ε₀ : ℝ} {Φ : MPot} (hΦ : FHG.PotOkM ε₀ Φ)
include hΦ
/-- **the weight of the reflected history** -/
theorem weight_rs (hd : 2 ≤ d) (he : Even d) (ax : Bool) (P : Params) (g : ℝ) (z : Fin 3 → ℝ) {w w' : Word} (hw : ∀ x, w' x = w (reflSite ax x)) (hp : ∀ x, w (redT d x) = w x) {ts : Fin n → ℝ} (hts : ts ∈ simplex (tbox d J) n)
    (ev : Fin n → FreeEvent) (hJ : 0 < J) : weightT P g (Fld.of (rz ax z)) Φ (FH.P.TH d J w' ts fun i => fe d ax (ev i)) = weightT P g (Fld.of z) Φ (FH.P.TH d J w ts ev) := by
  have hm : StrictMono ts := hts.1
  have hr : ∀ i, 0 < ts i ∧ ts i < J := fun i => by have := hts.2 i; simpa [tbox, Box.t1, hJ] using this
  have hp' : ∀ x, w' (redT d x) = w' x := fun x => by rw [hw, hw, ← hp, (red_rf ax).2 (red_red x), hp]
  have d0 : 0 < d := by omega
  have C : ∀ (w : Word) (ev : Fin n → FreeEvent), (∀ x, w (redT d x) = w x) → (((∀ i, okT d (ev i)) ∧ ∃ v, run (FH.P.TH d J w ts ev).acts w = some v ∧ ∀ x ∈ (tbox d 1).sites, v x = w x) ↔ Dt d J w ts ev) := fun w ev hp => by
    rw [acts_bT _ hm, run_bT d0]
    exact ⟨fun h => ⟨hm, hr, h.1, hp, h.2⟩, fun h => ⟨h.ok, h.run⟩⟩
  by_cases D : Dt d J w ts ev
  · have D' := dt_rs hd ax hw D
    have R : Rl d (rf ax) w ev w' fun i => fe d ax (ev i) := ⟨fun x => by rw [hw]; exact congrArg w (rf_rf ax x), fun i x a a' => fe_has ax (D.ok i) x a a', fun i => fe_pin ax _⟩
    have hP := PhiT_refl hΦ hd ax he D D' R
    have hO := occ_rs hd ax hw D
    have sk : ∀ (z : Fin 3 → ℝ) (fl : FreeList), skewF (Fld.of z) fl = 1 := fun z fl => by unfold skewF Fld.of; simp
    refine (if_pos ((C _ _ hp').2 D')).trans (Eq.trans ?_ (if_pos ((C _ _ hp).2 D)).symm)
    rw [sk, sk]
    congr 2
    rw [hO]
    have b1 : ∀ (w : Word) (ev : Fin n → FreeEvent), (FH.P.TH d J w ts ev).base = b0 ts ev := fun _ _ => rfl
    have m1 : ∀ (w : Word) (ev : Fin n → FreeEvent), (FH.P.TH d J w ts ev).G.marks = [] := fun _ _ => rfl
    have cu : ∀ (ev : Fin n → FreeEvent) (o : ℝ), current P (tbox d J) ev o = ![∑ i, dsp true (ev i), ∑ i, dsp false (ev i), o - P.ν * (tbox d J).vol] := fun ev o => by
      unfold current; congr 1
    congr 1
    · exact Finset.prod_congr rfl fun i _ => fe_amp ax P g _
    · congr 2
      · congr 1
        show ∑ i, (Fld.of (rz ax z)).vec i * current P (tbox d J) (fun i => fe d ax (ev i)) _ i = ∑ i, (Fld.of z).vec i * current P (tbox d J) ev _ i
        rw [cu, cu]
        have s1 : ∀ hor, ∑ i, dsp hor (fe d ax (ev i)) = if hor = ax then -∑ i, dsp hor (ev i) else ∑ i, dsp hor (ev i) := fun hor => by
          rw [Finset.sum_congr rfl fun i _ => fe_dsp ax hor (D.ok i)]; split_ifs <;> simp
        rw [s1, s1]
        simp only [Fin.sum_univ_three, Fld.vec, Fld.of, rz]
        cases ax <;> simp
  · have D' : ¬ Dt d J w' ts fun i => fe d ax (ev i) := fun h => D (by
      have := dt_rs hd ax (w := w') (w' := w) (fun x => by rw [hw, rf_rf]) h
      simpa only [fe_fe d0] using this)
    exact (if_neg fun h => D' ((C _ _ hp').1 h)).trans (if_neg fun h => D ((C _ _ hp).1 h)).symm
/-! ## The periodic words -/
omit hΦ in
theorem perW_refl (hd : 0 < d) (ax : Bool) : ∃ σ : (Fin d × Fin d) ≃ (Fin d × Fin d), ∀ w : Fin d × Fin d → Letter, (∀ x, perW (w ∘ σ) x = perW w (reflSite ax x)) ∧ ∀ x, perW w (redT d x) = perW w x := by
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  let cl : Site → Fin d × Fin d := fun x => (⟨(x.1 % d).toNat, by have := Int.emod_nonneg x.1 hd'.ne'; have := Int.emod_lt_of_pos x.1 hd'; omega⟩, ⟨(x.2 % d).toNat, by have := Int.emod_nonneg x.2 hd'.ne'; have := Int.emod_lt_of_pos x.2 hd'; omega⟩)
  let inn : Fin d × Fin d → Site := fun p => ((p.1 : ℤ), (p.2 : ℤ))
  have pe : ∀ w : Fin d × Fin d → Letter, ∀ x, perW w x = w (cl x) := fun w x => by unfold perW; rw [dif_pos hd]
  have c1 : ∀ {x y : Site}, redT d x = redT d y → cl x = cl y := fun h => by
    have h1 : _ % _ = _ % _ := congrArg Prod.fst h; have h2 : _ % _ = _ % _ := congrArg Prod.snd h
    exact Prod.ext (Fin.ext (by show Int.toNat _ = Int.toNat _; rw [h1])) (Fin.ext (by show Int.toNat _ = Int.toNat _; rw [h2]))
  have c2 : ∀ p, cl (inn p) = p := fun p => Prod.ext (Fin.ext (by show Int.toNat ((p.1 : ℤ) % d) = _; rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast p.1.2)]; simp)) (Fin.ext (by show Int.toNat ((p.2 : ℤ) % d) = _; rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast p.2.2)]; simp))
  have c3 : ∀ x, redT d (inn (cl x)) = redT d x := fun x => by
    have k : ∀ a : ℤ, ((a % d).toNat : ℤ) = a % d := fun a => Int.toNat_of_nonneg (Int.emod_nonneg _ hd'.ne')
    refine Prod.ext ?_ ?_
    · show ((x.1 % d).toNat : ℤ) % d = x.1 % d; rw [k, Int.emod_emod]
    · show ((x.2 % d).toNat : ℤ) % d = x.2 % d; rw [k, Int.emod_emod]
  let s : Fin d × Fin d → Fin d × Fin d := fun p => cl (reflSite ax (inn p))
  have c4 : ∀ x, s (cl x) = cl (reflSite ax x) := fun x => c1 ((red_rf ax).2 (c3 x))
  have c5 : ∀ p, s (s p) = p := fun p => by show s (cl _) = p; rw [c4, rf_rf, c2]
  exact ⟨⟨s, s, c5, c5⟩, fun w => ⟨fun x => by rw [pe, pe]; exact congrArg w (c4 x), fun x => by rw [pe, pe, c1 (red_red x)]⟩⟩
/-- **the periodic kernel is even in each component of the tilt** -/
theorem Zper_refl (hd : 2 ≤ d) (he : Even d) (hJ : 0 < J) (ax : Bool) (P : Params) (g : ℝ) (z : Fin 3 → ℝ) : FHG.Zper P g (Fld.of (rz ax z)) Φ d J = FHG.Zper P g (Fld.of z) Φ d J := by
  obtain ⟨σ, hσ⟩ := perW_refl (d := d) (by omega) ax
  have e0 : ∀ b, edgeXT FHG.Graph.empty b = 0 := fun b => Finset.sum_eq_zero fun e _ => Fin.elim0 e
  let fE : FreeEvent ≃ FreeEvent := ⟨fe d ax, fe d ax, fe_fe (by omega) ax, fe_fe (by omega) ax⟩
  unfold FHG.Zper FHG.ZT; rw [e0, e0]
  refine congrArg (HMul.hMul _) ?_
  rw [← (Equiv.arrowCongr σ.symm (Equiv.refl Letter)).sum_comp]
  refine Finset.sum_congr rfl fun w _ => tsum_congr fun n => ?_
  rw [← (Equiv.piCongrRight fun _ : Fin n => fE).tsum_eq]
  refine tsum_congr fun ev => setLIntegral_congr_fun (FH.DR.simplex_meas _ _) fun ts hts => ?_
  simp only [mul_one]
  have : (Equiv.arrowCongr σ.symm (Equiv.refl Letter)) w = w ∘ σ := by funext p; simp [Equiv.arrowCongr]
  rw [this]
  exact weight_rs hΦ hd he ax P g z (hσ w).1 (hσ w).2 hts ev hJ
end
/-- **the R3 assumption `even` is a theorem**, for every model -/
theorem evenP [FHGR.U.Item3] (rk : FHG.RankRule) (M : FHG.Model) : FHGR.U.R3.EvenP rk M := by
  intro F hF hτ
  refine ⟨⟨1, fun _ _ _ _ => 1, 1, one_pos⟩, fun q hq s₀ CK μ m d J hC hd hH hΦ z => ?_⟩
  obtain ⟨he, -, hJ, -⟩ := hH.1
  have h := fun ax z => Zper_refl hΦ.toPotOkM (by omega) he (by omega : 0 < J) ax (prm M F q μ m) 0 z
  have e : (![-z 0, -z 1, z 2] : Fin 3 → ℝ) = rz true (rz false z) := by funext i; fin_cases i <;> simp [rz]
  unfold Pp Zp; rw [e, h, h]
#print axioms Zper_refl
#print axioms evenP
end FH.R4
