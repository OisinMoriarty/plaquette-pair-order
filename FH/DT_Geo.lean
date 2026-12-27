/-
FH.DT_Geo: the cut box of Lemma D.11 at an arbitrary placement: sites and moves of the torus in the coordinates of the box (`lf`, `lfE`), the moves that cross a spatial face (`Crs`), the recorded cut events (`mkE`), and
the list of actions of the box history with the two half-actions of every cut event at chosen times (`bxl`): it is a list `Bx` of FH.DT_Site. No axioms, no `sorry`.
-/
import FH.DT_Site
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu
def lf (m : ℕ) (p x : Site) : Site := (liftZ m p.1 x.1, liftZ m p.2 x.2)
def bxS (m : ℕ) (p : Site) : Finset Site := Finset.Ico p.1 (p.1 + m) ×ˢ Finset.Ico p.2 (p.2 + m)
section sites
variable {m : ℕ} (hm : 0 < m) {p : Site}
theorem cut_sites (hm : 0 < m) (y : Site × ℝ) : (cutBox m hm y).sites = bxS m y.1 := rfl
theorem mem_bxS {x : Site} : x ∈ bxS m p ↔ (p.1 ≤ x.1 ∧ x.1 < p.1 + m) ∧ p.2 ≤ x.2 ∧ x.2 < p.2 + m := by simp [bxS]
include hm
theorem lfZ (o x : ℤ) : o ≤ liftZ m o x ∧ liftZ m o x < o + m ∧ liftZ m o x % m = x % m := by
  have h1 := Int.emod_nonneg (x - o) (b := m) (by omega); have h2 := Int.emod_lt_of_pos (x - o) (b := m) (by omega)
  unfold liftZ
  exact ⟨by omega, by omega, by rw [Int.add_emod_emod]; congr 1; ring⟩
theorem uniqZ {o x y : ℤ} (h1 : o ≤ x ∧ x < o + m) (h2 : o ≤ y ∧ y < o + m) (h : x % m = y % m) : x = y := by
  obtain ⟨c, hc⟩ : (m : ℤ) ∣ y - x := Int.ModEq.dvd h
  have m0 : (0 : ℤ) < m := by omega
  have : c = 0 := by
    have a : -1 < c := by by_contra h'; nlinarith
    have b : c < 1 := by by_contra h'; nlinarith
    omega
  subst this; omega
theorem lf_mem (x : Site) : lf m p x ∈ bxS m p := by
  have a := lfZ hm p.1 x.1; have b := lfZ hm p.2 x.2
  exact mem_bxS.2 ⟨⟨a.1, a.2.1⟩, b.1, b.2.1⟩
theorem red_lf (x : Site) : FHG.redT m (lf m p x) = FHG.redT m x := Prod.ext (lfZ hm _ _).2.2 (lfZ hm _ _).2.2
theorem bx_uniq {x y : Site} (hx : x ∈ bxS m p) (hy : y ∈ bxS m p) (h : FHG.redT m x = FHG.redT m y) : x = y := by
  have a := mem_bxS.1 hx; have b := mem_bxS.1 hy
  exact Prod.ext (uniqZ hm a.1 b.1 (congrArg Prod.fst h)) (uniqZ hm a.2 b.2 (congrArg Prod.snd h))
theorem lf_eq {x z : Site} (hx : x ∈ bxS m p) : lf m p z = x ↔ FHG.redT m z = FHG.redT m x :=
  ⟨fun h => by rw [← h, red_lf hm], fun h => bx_uniq hm (lf_mem hm z) hx (by rw [red_lf hm, h])⟩
theorem red_nb {x y : Site} (h : FHG.redT m x = FHG.redT m y) (b : Bool) : FHG.redT m (nbr x b) = FHG.redT m (nbr y b) := FH.R4.red_nbr h b
theorem nb_lf {x : Site} {b : Bool} (h : nbr (lf m p x) b ∈ bxS m p) : lf m p (nbr x b) = nbr (lf m p x) b := (lf_eq hm h).2 (red_nb hm (red_lf hm x).symm b)
theorem lf_ne (h2 : 2 ≤ m) (x : Site) (b : Bool) : lf m p x ≠ lf m p (nbr x b) := fun h => by
  have := congrArg (FHG.redT m) h; rw [red_lf hm, red_lf hm] at this; exact nbr_red h2 x b this
end sites
/-- a move of the torus in the coordinates of the box -/
def lfE (m : ℕ) (p : Site) : FreeEvent → FreeEvent
  | .move x h a b a' b' => .move (lf m p x) h a b a' b'
  | .pin x a a' => .pin (lf m p x) a a'
/-- the move crosses a spatial face of the cut box -/
def Crs (m : ℕ) (p : Site) : FreeEvent → Prop
  | .move x h _ _ _ _ => lf m p (nbr x h) ≠ nbr (lf m p x) h
  | .pin .. => False
theorem crs_iff {m : ℕ} {y : Site × ℝ} {t : ℝ} {e : FreeEvent} : cutActs m y (t, e) ≠ [] ↔ Crs m y.1 e := by
  cases e with
  | pin => simp [cutActs, Crs]
  | move x h a b a' b' =>
    unfold cutActs Crs lf; dsimp only
    split_ifs with h1 h2 <;> simp [h1]
/-- ordinary moves of the torus -/
def Mv (m : ℕ) (e : FreeEvent) : Prop := ∃ x h a b a' b', e = .move x h a b a' b' ∧ x ∈ (FHG.tbox m 1).sites ∧ ordMove a b a' b' = true
theorem Mv.okT {m : ℕ} {e : FreeEvent} (h : Mv m e) : FHG.okT m e := by obtain ⟨x, h, a, b, a', b', rfl, h1, h2⟩ := h; exact ⟨h1, h2⟩
theorem Mv.pin {m : ℕ} {e : FreeEvent} (h : Mv m e) : e.isPin = false := by obtain ⟨x, h, a, b, a', b', rfl, -⟩ := h; rfl
theorem lfE_units {m : ℕ} (hm : 0 < m) {p : Site} {e : FreeEvent} (h : Mv m e) (hc : ¬ Crs m p e) : (lfE m p e).units = e.units.map fun u => ⟨lf m p u.x, u.a, u.a'⟩ := by
  obtain ⟨x, h, a, b, a', b', rfl, h1, h2⟩ := h
  unfold Crs at hc; simp only [ne_eq, not_not] at hc
  simp only [lfE, FreeEvent.units, List.map_cons, List.map_nil, hc]
theorem lfE_ok {m : ℕ} (hm : 0 < m) {p : Site} {e : FreeEvent} (h : Mv m e) (hc : ¬ Crs m p e) : (lfE m p e).ok (bxS m p) := by
  obtain ⟨x, h, a, b, a', b', rfl, h1, h2⟩ := h
  unfold Crs at hc; simp only [ne_eq, not_not] at hc
  exact ⟨lf_mem hm x, by rw [← hc]; exact lf_mem hm _, h2⟩
/-- the cut event with the dyadic interval of length `2^{-κ}` that contains its time -/
def mkE (m : ℕ) (y : Site × ℝ) (s : ℝ) (κ : ℕ) (e : FreeEvent) : CutEv :=
  let lo := y.2 + (⌊(rr m y.2 s - y.2) * 2 ^ κ⌋ : ℤ) * ((2 : ℝ) ^ κ)⁻¹
  match e with
  | .move x h a b a' b' => ⟨h, lf m y.1 x, lf m y.1 (nbr x h), a, a', b, b', lo, ((2 : ℝ) ^ κ)⁻¹⟩
  | .pin x a a' => ⟨true, x, x, a, a', a, a', lo, ((2 : ℝ) ^ κ)⁻¹⟩
theorem mkE_len {m y s κ e} : (mkE m y s κ e).len = ((2 : ℝ) ^ κ)⁻¹ := by cases e <;> rfl
theorem mkE_lo {m y s κ e} : (mkE m y s κ e).lo = y.2 + (⌊(rr m y.2 s - y.2) * 2 ^ κ⌋ : ℤ) * ((2 : ℝ) ^ κ)⁻¹ := by cases e <;> rfl
theorem mkE_mem {m y s κ e} : (mkE m y s κ e).lo ≤ rr m y.2 s ∧ rr m y.2 s < (mkE m y s κ e).lo + (mkE m y s κ e).len := by
  rw [mkE_len, mkE_lo]
  have p : (0 : ℝ) < 2 ^ κ := by positivity
  have a := Int.floor_le ((rr m y.2 s - y.2) * 2 ^ κ); have b := Int.lt_floor_add_one ((rr m y.2 s - y.2) * 2 ^ κ)
  rw [← div_le_iff₀ p, div_eq_mul_inv] at a; rw [← lt_div_iff₀ p, div_eq_mul_inv, add_mul, one_mul] at b
  constructor <;> linarith
/-- the record made of the cut events `(s, e1)` -/
def mkR (m : ℕ) (y : Site × ℝ) (wr : Word) {k : ℕ} (s : Fin k → ℝ) (e1 : Fin k → FreeEvent) (κ : Fin k → ℕ) : CellRec := ⟨y, wr, k, fun i => mkE m y (s i) (κ i) (e1 i)⟩
/-- internal moves in the coordinates of the box -/
def lfY (m : ℕ) (y : Site × ℝ) (z : Ev) : Ev := (rr m y.2 z.1, lfE m y.1 z.2)
theorem mid_abs {e : CutEv} {s t : ℝ} (h : 0 < e.len) (h1 : e.lo ≤ s ∧ s < e.lo + e.len) (h2 : t ∈ e.mid) : |t - s| ≤ e.len := by
  unfold CutEv.mid at h2; rw [Set.mem_Icc] at h2; rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
section list
variable {m n k l : ℕ} (hm : 2 ≤ m) {y : Site × ℝ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {s : Fin k → ℝ} {e1 : Fin k → FreeEvent} {t : Fin l → ℝ} {e2 : Fin l → FreeEvent}
open Classical in
/-- the times of the two halves and of the internal events -/
def psi (m : ℕ) (y : Site × ℝ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (s : Fin k → ℝ) (e1 : Fin k → FreeEvent) (α β : Fin k → ℝ) (i : Fin n) (x : Site) : ℝ :=
  if h : ∃ j, s j = ts i then (if (mkE m y 0 0 (e1 h.choose)).xhi = x then α h.choose else β h.choose) else rr m y.2 (ts i)
/-- hypotheses on one history: `(s,e1)` are the cut events, `(t,e2)` the internal ones; the chosen times are within `ω j` of the original ones, and every other event is farther than `100 ω j` -/
structure Cfg (m : ℕ) (y : Site × ℝ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (s : Fin k → ℝ) (e1 : Fin k → FreeEvent) (t : Fin l → ℝ) (e2 : Fin l → FreeEvent) (α β ω : Fin k → ℝ) : Prop where
  y0 : 0 ≤ y.2
  y1 : y.2 < m
  mono : StrictMono ts
  rng : ∀ i, 0 < ts i ∧ ts i < m
  ne : ∀ i, ts i ≠ y.2
  mv : ∀ i, Mv m (ev i)
  sm : StrictMono s
  tm : StrictMono t
  perm : (lst s e1 ++ lst t e2).Perm (lst ts ev)
  c1 : ∀ j, Crs m y.1 (e1 j)
  c2 : ∀ j, ¬ Crs m y.1 (e2 j)
  ω0 : ∀ j, 0 ≤ ω j
  ha : ∀ j, |α j - rr m y.2 (s j)| ≤ ω j
  hb : ∀ j, |β j - rr m y.2 (s j)| ≤ ω j
  sep : ∀ j i, ts i ≠ s j → 100 * ω j ≤ |rr m y.2 (ts i) - rr m y.2 (s j)|
variable {α β ω : Fin k → ℝ} (C : Cfg m y ts ev s e1 t e2 α β ω)
include C
theorem Cfg.rr_inj {i j : Fin n} (h : rr m y.2 (ts i) = rr m y.2 (ts j)) : i = j := by
  have a := C.rng i; have b := C.rng j; have c := C.ne i; have d := C.ne j
  apply C.mono.injective
  unfold rr at h; split_ifs at h with h1 h2 h2
  · exact h
  · have := lt_of_le_of_ne (not_lt.1 h2) d; linarith
  · have := lt_of_le_of_ne (not_lt.1 h1) c; linarith
  · linarith
theorem Cfg.sx (j : Fin k) : ∃ i, ts i = s j ∧ ev i = e1 j := by
  have : (s j, e1 j) ∈ lst ts ev := C.perm.mem_iff.1 (List.mem_append_left _ ((List.mem_ofFn' _ _).2 ⟨j, rfl⟩))
  obtain ⟨i, h⟩ := (List.mem_ofFn' _ _).1 this; exact ⟨i, congrArg Prod.fst h, congrArg Prod.snd h⟩
theorem Cfg.tx (j : Fin l) : ∃ i, ts i = t j ∧ ev i = e2 j := by
  have : (t j, e2 j) ∈ lst ts ev := C.perm.mem_iff.1 (List.mem_append_right _ ((List.mem_ofFn' _ _).2 ⟨j, rfl⟩))
  obtain ⟨i, h⟩ := (List.mem_ofFn' _ _).1 this; exact ⟨i, congrArg Prod.fst h, congrArg Prod.snd h⟩
theorem Cfg.cases (i : Fin n) : (∃ j, s j = ts i ∧ e1 j = ev i) ∨ ∃ j, t j = ts i ∧ e2 j = ev i := by
  have : (ts i, ev i) ∈ lst s e1 ++ lst t e2 := C.perm.mem_iff.2 ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩)
  rcases List.mem_append.1 this with h | h
  · obtain ⟨j, h⟩ := (List.mem_ofFn' _ _).1 h; exact Or.inl ⟨j, congrArg Prod.fst h, congrArg Prod.snd h⟩
  · obtain ⟨j, h⟩ := (List.mem_ofFn' _ _).1 h; exact Or.inr ⟨j, congrArg Prod.fst h, congrArg Prod.snd h⟩
theorem Cfg.st (j : Fin k) (j' : Fin l) : s j ≠ t j' := fun h => by
  obtain ⟨i, h1, h2⟩ := C.sx j; obtain ⟨i', h3, h4⟩ := C.tx j'
  have : i = i' := C.mono.injective (by rw [h1, h3, h])
  subst this; exact C.c2 j' (by rw [← h4, h2]; exact C.c1 j)
theorem Cfg.psi_s {i : Fin n} {j : Fin k} (h : s j = ts i) (x : Site) : psi m y ts ev s e1 α β i x = if (mkE m y 0 0 (e1 j)).xhi = x then α j else β j := by
  classical
  have h' : ∃ j, s j = ts i := ⟨j, h⟩
  unfold psi; rw [dif_pos h']
  have : h'.choose = j := C.sm.injective (h'.choose_spec.trans h.symm)
  rw [this]
theorem Cfg.psi_t {i : Fin n} {j : Fin l} (h : t j = ts i) (x : Site) : psi m y ts ev s e1 α β i x = rr m y.2 (ts i) := by
  classical
  unfold psi; rw [dif_neg]; rintro ⟨j', h'⟩; exact C.st j' j (h'.trans h.symm)
/-- displacement of one event -/
theorem Cfg.psi_abs (i : Fin n) (x : Site) : psi m y ts ev s e1 α β i x = rr m y.2 (ts i) ∨ ∃ j, s j = ts i ∧ |psi m y ts ev s e1 α β i x - rr m y.2 (ts i)| ≤ ω j := by
  rcases C.cases i with ⟨j, h, -⟩ | ⟨j, h, -⟩
  · refine Or.inr ⟨j, h, ?_⟩
    rw [C.psi_s h, ← h]; split_ifs
    · exact C.ha j
    · exact C.hb j
  · exact Or.inl (C.psi_t h x)
theorem Cfg.psi_near {i i' : Fin n} (hi : i ≠ i') (x : Site) : 100 * |psi m y ts ev s e1 α β i x - rr m y.2 (ts i)| ≤ |rr m y.2 (ts i') - rr m y.2 (ts i)| := by
  rcases C.psi_abs i x with h | ⟨j, h, h'⟩
  · rw [h, sub_self, abs_zero, mul_zero]; exact abs_nonneg _
  · have := C.sep j i' (by rw [h]; exact fun h => hi (C.mono.injective h.symm)); rw [h] at this; linarith
/-- new gaps are at least `0.98` times the old ones -/
theorem Cfg.gap98 {i i' : Fin n} (h : rr m y.2 (ts i) < rr m y.2 (ts i')) (x x' : Site) : 49 / 50 * (rr m y.2 (ts i') - rr m y.2 (ts i)) ≤ psi m y ts ev s e1 α β i' x' - psi m y ts ev s e1 α β i x := by
  have hi : i ≠ i' := fun h' => by subst h'; exact lt_irrefl _ h
  have a := C.psi_near hi x; have b := C.psi_near hi.symm x'
  have e : |rr m y.2 (ts i') - rr m y.2 (ts i)| = rr m y.2 (ts i') - rr m y.2 (ts i) := abs_of_pos (by linarith)
  rw [e] at a; rw [abs_sub_comm (rr m y.2 (ts i)), e] at b
  have a' := (abs_le.1 (le_refl |psi m y ts ev s e1 α β i x - rr m y.2 (ts i)|)).2
  have b' := (abs_le.1 (le_refl |psi m y ts ev s e1 α β i' x' - rr m y.2 (ts i')|)).1
  linarith
theorem Cfg.ord (i i' : Fin n) (x x' : Site) (h : rr m y.2 (ts i) < rr m y.2 (ts i')) : psi m y ts ev s e1 α β i x < psi m y ts ev s e1 α β i' x' := by
  have := C.gap98 h x x'; nlinarith
theorem Cfg.psi_ne {i i' : Fin n} (h : i ≠ i') (x x' : Site) : psi m y ts ev s e1 α β i x ≠ psi m y ts ev s e1 α β i' x' := by
  rcases lt_trichotomy (rr m y.2 (ts i)) (rr m y.2 (ts i')) with h1 | h1 | h1
  · exact (C.ord _ _ _ _ h1).ne
  · exact absurd (C.rr_inj h1) h
  · exact (C.ord _ _ _ _ h1).ne'
theorem Cfg.k1 (j : Fin k) : ∃ x h a b a' b', e1 j = .move x h a b a' b' ∧ x ∈ (FHG.tbox m 1).sites ∧ ordMove a b a' b' = true ∧ lf m y.1 (nbr x h) ≠ nbr (lf m y.1 x) h := by
  obtain ⟨i, -, h⟩ := C.sx j
  obtain ⟨x, o, a, b, a', b', h1, h2, h3⟩ := C.mv i
  have c := C.c1 j
  rw [← h, h1] at c ⊢
  exact ⟨x, o, a, b, a', b', rfl, h2, h3, c⟩
include hm in
theorem Cfg.hl (j : Fin k) : (mkE m y 0 0 (e1 j)).xhi ≠ (mkE m y 0 0 (e1 j)).xlo := by
  obtain ⟨x, h, a, b, a', b', e, -⟩ := C.k1 j; rw [e]; exact lf_ne (by omega) hm x h
/-- the list of actions of the box -/
def bxl (m : ℕ) (y : Site × ℝ) (wr : Word) (s : Fin k → ℝ) (e1 : Fin k → FreeEvent) (κ : Fin k → ℕ) (α β : Fin k → ℝ) (ℓ : List Ev) : List Timed := ((mkR m y wr s e1 κ).data α β).timed ++ ℓ.map tmE
omit C in
theorem mkE_sites {s κ e} : (mkE m y s κ e).xhi = (mkE m y 0 0 e).xhi ∧ (mkE m y s κ e).xlo = (mkE m y 0 0 e).xlo ∧ (mkE m y s κ e).a = (mkE m y 0 0 e).a ∧ (mkE m y s κ e).a' = (mkE m y 0 0 e).a' ∧
    (mkE m y s κ e).b = (mkE m y 0 0 e).b ∧ (mkE m y s κ e).b' = (mkE m y 0 0 e).b' ∧ (mkE m y s κ e).hor = (mkE m y 0 0 e).hor := by cases e <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
def tHi (m : ℕ) (y : Site × ℝ) (e1 : Fin k → FreeEvent) (α : Fin k → ℝ) (j : Fin k) : Timed := ⟨α j, [⟨(mkE m y 0 0 (e1 j)).xhi, (mkE m y 0 0 (e1 j)).a, (mkE m y 0 0 (e1 j)).a'⟩], false⟩
def tLo (m : ℕ) (y : Site × ℝ) (e1 : Fin k → FreeEvent) (β : Fin k → ℝ) (j : Fin k) : Timed := ⟨β j, [⟨(mkE m y 0 0 (e1 j)).xlo, (mkE m y 0 0 (e1 j)).b, (mkE m y 0 0 (e1 j)).b'⟩], false⟩
omit C in
theorem bxl_eq (wr : Word) (κ : Fin k → ℕ) (ℓ : List Ev) : bxl m y wr s e1 κ α β ℓ = (List.ofFn (tHi m y e1 α) ++ List.ofFn (tLo m y e1 β)) ++ ℓ.map tmE := by
  unfold bxl Record.timed CellRec.data mkR
  dsimp only
  rw [List.map_append, List.map_ofFn, List.map_ofFn]
  congr 3
  · funext j; obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mkE_sites (m := m) (y := y) (s := s j) (κ := κ j) (e := e1 j)
    simp only [Function.comp, CutEv.actHi, tHi, h1, h3, h4]
  · funext j; obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := mkE_sites (m := m) (y := y) (s := s j) (κ := κ j) (e := e1 j)
    simp only [Function.comp, CutEv.actLo, tLo, h2, h5, h6]
include hm in
theorem Cfg.bx {ℓ : List Ev} (hℓ : ℓ.Perm ((lst t e2).map (lfY m y))) (wr : Word) (κ : Fin k → ℕ) : Bx m ev (bxS m y.1) (bxl m y wr s e1 κ α β ℓ) (psi m y ts ev s e1 α β) := by
  have m0 : 0 < m := by omega
  rw [bxl_eq]
  have int : ∀ a ∈ ℓ.map tmE, ∃ (j : Fin l) (i : Fin n), t j = ts i ∧ e2 j = ev i ∧ a = ⟨rr m y.2 (ts i), (ev i).units.map fun u => ⟨lf m y.1 u.x, u.a, u.a'⟩, (ev i).isPin⟩ := fun a ha => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
    obtain ⟨z', hz', rfl⟩ := List.mem_map.1 (hℓ.mem_iff.1 hz)
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hz'
    obtain ⟨i, h1, h2⟩ := C.tx j
    refine ⟨j, i, h1.symm, h2.symm, ?_⟩
    have c := C.c2 j
    unfold tmE lfY; dsimp only
    rw [h1, h2, lfE_units m0 (by rw [← h2]; exact C.mv i) c]
    congr 1
    cases e2 j <;> rfl
  have hiP : ∀ j, ∃ i, s j = ts i ∧ e1 j = ev i ∧ α j = psi m y ts ev s e1 α β i (mkE m y 0 0 (e1 j)).xhi ∧ β j = psi m y ts ev s e1 α β i (mkE m y 0 0 (e1 j)).xlo := fun j => by
    obtain ⟨i, h1, h2⟩ := C.sx j
    exact ⟨i, h1.symm, h2.symm, by rw [C.psi_s h1.symm, if_pos rfl], by rw [C.psi_s h1.symm, if_neg (C.hl hm j)]⟩
  refine ⟨fun x a ha => ?_, fun x => ?_, fun x q => ?_⟩
  · rcases List.mem_append.1 ha with h | h
    · rcases List.mem_append.1 h with h | h <;> obtain ⟨j, rfl⟩ := List.mem_ofFn.1 h <;> exact (List.length_filter_le _ _).trans (by simp [tHi, tLo])
    · obtain ⟨j, i, -, -, rfl⟩ := int a h
      exact unit_one hm (ev i) _ (fun u v h => by have := congrArg (FHG.redT m) h; dsimp only at this; rwa [red_lf m0, red_lf m0] at this) x
  · unfold Dst
    rw [List.pairwise_append, List.pairwise_append, List.pairwise_ofFn, List.pairwise_ofFn]
    refine ⟨⟨fun j j' hj _ _ => ?_, fun j j' hj _ _ => ?_, fun a ha b hb u v => ?_⟩, ?_, fun a ha b hb _ _ => ?_⟩
    · obtain ⟨i, h1, -, h3, -⟩ := hiP j; obtain ⟨i', h1', -, h3', -⟩ := hiP j'
      show α j ≠ α j'
      rw [h3, h3']; exact C.psi_ne (fun h => hj.ne (C.sm.injective (by rw [h1, h1', h]))) _ _
    · obtain ⟨i, h1, -, -, h3⟩ := hiP j; obtain ⟨i', h1', -, -, h3'⟩ := hiP j'
      show β j ≠ β j'
      rw [h3, h3']; exact C.psi_ne (fun h => hj.ne (C.sm.injective (by rw [h1, h1', h]))) _ _
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha; obtain ⟨j', rfl⟩ := List.mem_ofFn.1 hb
      by_cases hj : j = j'
      · subst hj
        obtain ⟨u, hu, hu'⟩ := u; obtain ⟨v, hv, hv'⟩ := v
        simp only [tHi, tLo, List.mem_singleton] at hu hv
        subst hu hv; exact absurd (hu'.trans hv'.symm) (C.hl hm j)
      · obtain ⟨i, h1, -, h3, -⟩ := hiP j; obtain ⟨i', h1', -, -, h3'⟩ := hiP j'
        show α j ≠ β j'
        rw [h3, h3']; exact C.psi_ne (fun h => hj (C.sm.injective (by rw [h1, h1', h]))) _ _
    · refine List.Pairwise.imp (R := fun a b : Timed => a.t ≠ b.t) (fun h _ _ => h) ?_
      have p2 := hℓ.map tmE
      refine p2.symm.pairwise ?_ fun h => h.symm
      rw [List.map_map, List.map_ofFn, List.pairwise_ofFn]
      intro j j' hj h
      obtain ⟨i, h1, -⟩ := C.tx j; obtain ⟨i', h1', -⟩ := C.tx j'
      have h : rr m y.2 (t j) = rr m y.2 (t j') := h
      rw [← h1, ← h1'] at h
      have := C.rr_inj h; subst this
      exact hj.ne (C.tm.injective (h1.symm.trans h1'))
    · obtain ⟨j', i', h1', h2', rfl⟩ := int b hb
      show a.t ≠ rr m y.2 (ts i')
      rw [← C.psi_t h1' x]
      rcases List.mem_append.1 ha with h | h <;> obtain ⟨j, rfl⟩ := List.mem_ofFn.1 h <;> obtain ⟨i, h1, h2, h3, h4⟩ := hiP j
      · show α j ≠ _; rw [h3]; exact C.psi_ne (fun h => C.st j j' (by rw [h1, h1', h])) _ _
      · show β j ≠ _; rw [h4]; exact C.psi_ne (fun h => C.st j j' (by rw [h1, h1', h])) _ _
  · rw [mem_TV]
    constructor
    · rintro ⟨a, ha, u, hu, hx, rfl⟩
      rcases List.mem_append.1 ha with h | h
      · rcases List.mem_append.1 h with h | h <;> obtain ⟨j, rfl⟩ := List.mem_ofFn.1 h <;> obtain ⟨i, h1, h2, h3, h4⟩ := hiP j <;> obtain ⟨x0, o, c, d, c', d', e, -⟩ := C.k1 j
        · simp only [tHi, List.mem_singleton] at hu; subst hu
          dsimp only at hx ⊢
          refine ⟨by rw [← hx, e]; exact lf_mem m0 _, i, ?_, by rw [← hx, ← h3]; rfl, (C.mv i).pin.symm⟩
          rw [← h2, e, ← hx, e]
          exact ⟨⟨x0, c, c'⟩, by simp [FreeEvent.units], (red_lf m0 x0).symm, rfl, rfl⟩
        · simp only [tLo, List.mem_singleton] at hu; subst hu
          dsimp only at hx ⊢
          refine ⟨by rw [← hx, e]; exact lf_mem m0 _, i, ?_, by rw [← hx, ← h4]; rfl, (C.mv i).pin.symm⟩
          rw [← h2, e, ← hx, e]
          exact ⟨⟨nbr x0 o, d, d'⟩, by simp [FreeEvent.units], (red_lf m0 (nbr x0 o)).symm, rfl, rfl⟩
      · obtain ⟨j, i, h1, h2, rfl⟩ := int a h
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
        dsimp only at hx ⊢
        exact ⟨by rw [← hx]; exact lf_mem m0 _, i, ⟨v, hv, by rw [← hx, red_lf m0], rfl, rfl⟩, (C.psi_t h1 x).symm, rfl⟩
    · rintro ⟨hx, i, ⟨u, hu, hr, ha, ha'⟩, h1, h2⟩
      have hr' := (lf_eq m0 hx).2 hr
      rcases C.cases i with ⟨j, h3, h4⟩ | ⟨j, h3, h4⟩
      · obtain ⟨x0, o, c, d, c', d', e, -⟩ := C.k1 j
        have hne := C.hl hm j
        rw [← h4, e] at hu
        simp only [FreeEvent.units, List.mem_cons, List.not_mem_nil, or_false] at hu
        have ps := C.psi_s h3 x
        rw [(C.mv i).pin] at h2
        rcases hu with rfl | rfl
        · refine ⟨tHi m y e1 α j, List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨j, rfl⟩)), ⟨(mkE m y 0 0 (e1 j)).xhi, (mkE m y 0 0 (e1 j)).a, (mkE m y 0 0 (e1 j)).a'⟩, by simp [tHi], by rw [e]; exact hr', ?_⟩
          rw [if_pos (by rw [e]; exact hr')] at ps
          refine Prod.ext (h1.trans ps) (Prod.ext ?_ (Prod.ext ?_ h2)) <;> dsimp only at ha ha' ⊢ <;> rw [e] <;> [exact ha.symm; exact ha'.symm]
        · refine ⟨tLo m y e1 β j, List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩)), ⟨(mkE m y 0 0 (e1 j)).xlo, (mkE m y 0 0 (e1 j)).b, (mkE m y 0 0 (e1 j)).b'⟩, by simp [tLo], by rw [e]; exact hr', ?_⟩
          rw [if_neg (fun h => hne (h.trans (by rw [e]; exact hr'.symm)))] at ps
          refine Prod.ext (h1.trans ps) (Prod.ext ?_ (Prod.ext ?_ h2)) <;> dsimp only at ha ha' ⊢ <;> rw [e] <;> [exact ha.symm; exact ha'.symm]
      · have c := C.c2 j
        refine ⟨tmE (lfY m y (t j, e2 j)), List.mem_append_right _ (List.mem_map_of_mem (hℓ.mem_iff.2 (List.mem_map_of_mem ((List.mem_ofFn' _ _).2 ⟨j, rfl⟩)))), ⟨lf m y.1 u.x, u.a, u.a'⟩, ?_, hr', ?_⟩
        · unfold tmE lfY; dsimp only
          rw [lfE_units m0 (by rw [h4]; exact C.mv i) c, h4]; exact List.mem_map_of_mem hu
        · rw [C.psi_t h3 x] at h1
          refine Prod.ext (h1.trans (by unfold tmE lfY; dsimp only; rw [h3])) (Prod.ext ha.symm (Prod.ext ha'.symm (h2.trans ?_)))
          unfold tmE lfY; dsimp only; rw [← h4]; cases e2 j <;> rfl
end list
end FH.DT
#print axioms FH.DT.Cfg.bx
#print axioms FH.DT.Cfg.ord
