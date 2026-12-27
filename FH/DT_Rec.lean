/-
FH.DT_Rec: the record of Lemma D.11 made of one good history (l. 3295-3299, Lemma B.15): for every cut event the largest dyadic interval of length at most `β_j = q' e^{-G_j} / (200 m⁶)`, `G_j` the event's term of the cyclic gap sum.
`dy_choice`: all other events are farther than 100 intervals away, the intervals are disjoint, their cost is at most `k (c₀' m^{4σ} + 6 log m + 7) + Σ G_j`. No axioms, no `sorry`.
-/
import FH.DT_One
import FH.DT_FB
import FH.DT_Flux
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.KQ
theorem dy_ex {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) : ∃ κ : ℕ, ((2 : ℝ) ^ κ)⁻¹ ≤ β ∧ κ * Real.log 2 ≤ -Real.log β + 1 := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l3 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have lb : Real.log β ≤ 0 := Real.log_nonpos h0.le h1
  refine ⟨⌈-Real.log β / Real.log 2⌉₊, ?_, ?_⟩
  · have := Nat.le_ceil (-Real.log β / Real.log 2)
    rw [div_le_iff₀ l2] at this
    rw [← Real.log_le_log_iff (by positivity) h0, Real.log_inv, Real.log_pow]; linarith
  · have := (Nat.ceil_lt_add_one (show 0 ≤ -Real.log β / Real.log 2 by apply div_nonneg <;> linarith)).le
    calc _ ≤ (-Real.log β / Real.log 2 + 1) * Real.log 2 := mul_le_mul_of_nonneg_right this l2.le
      _ = -Real.log β + Real.log 2 := by field_simp
      _ ≤ _ := by linarith
/-- cyclic distance -/
theorem cyc_le {m : ℕ} (hm : 0 < m) {t0 t t' : ℝ} : |liftR m (t - m / 2) t' - t| ≤ |rr m t0 t' - rr m t0 t| := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨h1, h2⟩ := liftR_mem hm (t - m / 2) t'
  obtain ⟨z, hz⟩ : ∃ z : ℤ, rr m t0 t' - rr m t0 t = liftR m (t - m / 2) t' - t + m * z := by
    unfold liftR rr
    split_ifs
    · exact ⟨⌊(t' - (t - m / 2)) / m⌋, by ring⟩
    · exact ⟨⌊(t' - (t - m / 2)) / m⌋ - 1, by push_cast; ring⟩
    · exact ⟨⌊(t' - (t - m / 2)) / m⌋ + 1, by push_cast; ring⟩
    · exact ⟨⌊(t' - (t - m / 2)) / m⌋, by ring⟩
  rw [hz]
  set d := liftR m (t - m / 2) t' - t
  have d1 : |d| ≤ m / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  rcases eq_or_ne z 0 with rfl | h
  · simp
  · have : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs h
    have a : (m : ℝ) ≤ |(m : ℝ) * z| := by rw [abs_mul, abs_of_pos m0]; nlinarith
    have b := abs_sub_abs_le_abs_sub ((m : ℝ) * z) (-d)
    rw [abs_neg, sub_neg_eq_add, add_comm] at b; linarith
theorem foldr_ge {β : Type} (f : β → ℝ) : ∀ (l : List β) (b : β), b ∈ l → f b ≤ (l.map f).foldr max 0
  | a :: l, b, h => by
    rw [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (foldr_ge f l b h).trans (le_max_right _ _)
theorem foldr_nn {β : Type} (f : β → ℝ) (l : List β) : 0 ≤ (l.map f).foldr max 0 := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact ih.trans (le_max_right _ _)
/-- term of one event in the cyclic gap sum -/
def Gj (P : Params) (m : ℕ) (h : THist) (t : ℝ) : ℝ := ((h.2.filter fun e' => decide (e'.1 ≠ t)).map fun e' => logp (qpr P m / |liftR m (t - m / 2) e'.1 - t|)).foldr max 0
section
variable {m n k l : ℕ} {y : Site × ℝ} {w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {s : Fin k → ℝ} {e1 : Fin k → FreeEvent} {t : Fin l → ℝ} {e2 : Fin l → FreeEvent}
/-- configuration with unmoved times -/
abbrev Cfg0 (m : ℕ) (y : Site × ℝ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (s : Fin k → ℝ) (e1 : Fin k → FreeEvent) (t : Fin l → ℝ) (e2 : Fin l → FreeEvent) : Prop :=
  Cfg m y ts ev s e1 t e2 (fun j => rr m y.2 (s j)) (fun j => rr m y.2 (s j)) fun _ => 0
theorem Cfg.move {α β ω α' β' ω' : Fin k → ℝ} (C : Cfg m y ts ev s e1 t e2 α β ω) (h0 : ∀ j, 0 ≤ ω' j) (h1 : ∀ j, |α' j - rr m y.2 (s j)| ≤ ω' j) (h2 : ∀ j, |β' j - rr m y.2 (s j)| ≤ ω' j)
    (h3 : ∀ j i, ts i ≠ s j → 100 * ω' j ≤ |rr m y.2 (ts i) - rr m y.2 (s j)|) : Cfg m y ts ev s e1 t e2 α' β' ω' :=
  ⟨C.y0, C.y1, C.mono, C.rng, C.ne, C.mv, C.sm, C.tm, C.perm, C.c1, C.c2, h0, h1, h2, h3⟩
variable (hm : 0 < m) (C : Cfg0 m y ts ev s e1 t e2) (P : Params)
include hm C
theorem Gj_sep (j : Fin k) (i : Fin n) (h : ts i ≠ s j) : qpr P m * Real.exp (-Gj P m (tH w ts ev) (s j)) ≤ |rr m y.2 (ts i) - rr m y.2 (s j)| := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have q0 : 0 < qpr P m := Real.exp_pos _
  refine le_trans ?_ (cyc_le hm)
  have mem : (ts i, ev i) ∈ (tH w ts ev).2.filter fun e' => decide (e'.1 ≠ s j) := List.mem_filter.2 ⟨(List.mem_ofFn' _ _).2 ⟨i, rfl⟩, by simpa using h⟩
  have g := foldr_ge (fun e' : ℝ × FreeEvent => logp (qpr P m / |liftR m (s j - m / 2) e'.1 - s j|)) _ _ mem
  dsimp only at g
  set d := |liftR m (s j - m / 2) (ts i) - s j| with hd
  have d0 : 0 < d := by
    rw [hd, abs_pos]
    intro h0
    obtain ⟨i', h1, -⟩ := C.sx j
    have r1 := C.rng i; have r2 := C.rng i'
    rw [h1] at r2
    unfold liftR at h0
    set z := ⌊(ts i - (s j - m / 2)) / m⌋
    have : ts i - s j = m * z := by linarith
    have z0 : z = 0 := by
      have a : (-1 : ℝ) < z := by by_contra h; nlinarith
      have b : (z : ℝ) < 1 := by by_contra h; nlinarith
      have a : -1 < z := by exact_mod_cast a
      have b : z < 1 := by exact_mod_cast b
      omega
    rw [z0] at this; apply h; simp at this; linarith
  have g : Real.log (qpr P m / d) ≤ Gj P m (tH w ts ev) (s j) := (le_max_right _ _).trans g
  rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ d0] at g
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
/-- **choice of the dyadic intervals** -/
theorem dy_choice (hσ : 0 ≤ (2 * (P.K : ℝ) ^ 2) ^ (-(4 * P.σ)) * (m : ℝ) ^ (4 * P.σ)) : ∃ κ : Fin k → ℕ, (∀ j, ((2 : ℝ) ^ κ j)⁻¹ ≤ qpr P m / 200) ∧ (∀ j, ((2 : ℝ) ^ κ j)⁻¹ ≤ ((m : ℝ) ^ 6)⁻¹) ∧
    (∀ j i, ts i ≠ s j → 100 * ((2 : ℝ) ^ κ j)⁻¹ ≤ |rr m y.2 (ts i) - rr m y.2 (s j)|) ∧
    ∑ j, κ j * Real.log 2 ≤ k * ((2 * (P.K : ℝ) ^ 2) ^ (-(4 * P.σ)) * (m : ℝ) ^ (4 * P.σ) + 6 * Real.log m + 7) + ∑ j, Gj P m (tH w ts ev) (s j) := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have q0 : 0 < qpr P m := Real.exp_pos _
  have q1 : qpr P m ≤ 1 := by unfold qpr; exact Real.exp_le_one_iff.2 (by linarith)
  have G0 : ∀ j, 0 ≤ Gj P m (tH w ts ev) (s j) := fun j => foldr_nn _ _
  have E1 : ∀ j, Real.exp (-Gj P m (tH w ts ev) (s j)) ≤ 1 := fun j => Real.exp_le_one_iff.2 (by linarith [G0 j])
  have m6 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ m1
  have b0 : ∀ j, 0 < qpr P m * Real.exp (-Gj P m (tH w ts ev) (s j)) / (200 * (m : ℝ) ^ 6) := fun j => by positivity
  have bq : ∀ j, qpr P m * Real.exp (-Gj P m (tH w ts ev) (s j)) ≤ qpr P m := fun j => mul_le_of_le_one_right q0.le (E1 j)
  have b1 : ∀ j, qpr P m * Real.exp (-Gj P m (tH w ts ev) (s j)) / (200 * (m : ℝ) ^ 6) ≤ qpr P m * Real.exp (-Gj P m (tH w ts ev) (s j)) / 200 := fun j =>
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have b2 : ∀ j, qpr P m * Real.exp (-Gj P m (tH w ts ev) (s j)) / (200 * (m : ℝ) ^ 6) ≤ ((m : ℝ) ^ 6)⁻¹ := fun j => by
    rw [div_le_iff₀ (by positivity), show ((m : ℝ) ^ 6)⁻¹ * (200 * (m : ℝ) ^ 6) = 200 by field_simp]; linarith [bq j]
  choose κ h1 h2 using fun j => dy_ex (b0 j) ((b2 j).trans (inv_le_one_of_one_le₀ m6))
  refine ⟨κ, fun j => (h1 j).trans ((b1 j).trans (div_le_div_of_nonneg_right (bq j) (by norm_num))), fun j => (h1 j).trans (b2 j), fun j i h => ?_, ?_⟩
  · have a := Gj_sep (w := w) hm C P j i h
    have b := (h1 j).trans (b1 j)
    have : 0 < qpr P m * Real.exp (-Gj P m (tH w ts ev) (s j)) := by positivity
    linarith
  · have l200 : Real.log 200 ≤ 6 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
      calc (200 : ℝ) ≤ 2.5 ^ 6 := by norm_num
        _ ≤ Real.exp 1 ^ 6 := by gcongr; linarith
        _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
    have e : ∀ j, κ j * Real.log 2 ≤ ((2 * (P.K : ℝ) ^ 2) ^ (-(4 * P.σ)) * (m : ℝ) ^ (4 * P.σ) + 6 * Real.log m + 7) + Gj P m (tH w ts ev) (s j) := fun j => by
      refine (h2 j).trans ?_
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul q0.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      unfold qpr; rw [Real.log_exp]; push_cast; linarith
    refine (Finset.sum_le_sum fun j _ => e j).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
end
/-! ## the record -/
section
variable {m n k l : ℕ} {y : Site × ℝ} {w wr : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {s : Fin k → ℝ} {e1 : Fin k → FreeEvent} {t : Fin l → ℝ} {e2 : Fin l → FreeEvent} (hm : 0 < m) (C : Cfg0 m y ts ev s e1 t e2)
include hm C
theorem Cfg.pos1 (j : Fin k) : y.2 < rr m y.2 (s j) ∧ rr m y.2 (s j) < y.2 + m := by
  obtain ⟨i, h, -⟩ := C.sx j
  have r := C.rng i; have a := C.ne i; have y0 := C.y0; have y1 := C.y1
  rw [h] at r a
  unfold rr; split_ifs with h'
  · exact ⟨h', by linarith [r.2]⟩
  · have := lt_of_le_of_ne (not_lt.1 h') a; constructor <;> linarith [r.1]
/-- where the two halves act -/
theorem Cfg.faces (j : Fin k) {s' : ℝ} {κ : ℕ} : let e := mkE m y s' κ (e1 j); let Q := cutBox m hm y
    e.xhi ∈ Q.sites ∧ e.xlo ∈ Q.sites ∧ faceDepth Q e.fhi e.xhi 0 = 0 ∧ faceDepth Q e.flo e.xlo 0 = 0 ∧
    (if e.hor then e.xhi.2 = e.xlo.2 else e.xhi.1 = e.xlo.1) ∧ ordMove e.a e.b e.a' e.b' = true := by
  obtain ⟨x, o, a, b, a', b', e, hx, hv, hn⟩ := C.k1 j
  rw [e]
  have h1 := mem_bxS.1 (lf_mem (p := y.1) hm x); have h2 := mem_bxS.1 (lf_mem (p := y.1) hm (nbr x o))
  have g : nbr (lf m y.1 x) o ∉ bxS m y.1 := fun h => hn (nb_lf hm h)
  have r : FHG.redT m (nbr x o) = FHG.redT m (nbr (lf m y.1 x) o) := red_nb hm (red_lf hm x).symm o
  rw [mem_bxS] at g
  refine ⟨lf_mem hm x, lf_mem hm _, ?_⟩
  cases o
  · have e2 : (lf m y.1 x).2 = y.1.2 + m - 1 := by simp only [nbr, Bool.false_eq_true, if_false] at g; omega
    have e3 : (lf m y.1 (nbr x false)).2 = y.1.2 := by
      refine uniqZ hm h2.2 ⟨le_rfl, by omega⟩ ?_
      have q := congrArg Prod.snd ((red_lf (p := y.1) hm (nbr x false)).trans r)
      refine q.trans ?_
      show (nbr (lf m y.1 x) false).2 % (m : ℤ) = _
      simp only [nbr, Bool.false_eq_true, if_false]; rw [e2, show y.1.2 + (m : ℤ) - 1 + 1 = y.1.2 + m by ring, Int.add_emod_right]
    refine ⟨?_, ?_, ?_, hv⟩
    · show (y.1.2 : ℝ) + (m : ℕ) - 1 - ((lf m y.1 x).2 : ℝ) = 0; rw [e2]; push_cast; ring
    · show ((lf m y.1 (nbr x false)).2 : ℝ) - y.1.2 = 0; rw [e3]; ring
    · rfl
  · have e2 : (lf m y.1 x).1 = y.1.1 + m - 1 := by simp only [nbr, if_true] at g; omega
    have e3 : (lf m y.1 (nbr x true)).1 = y.1.1 := by
      refine uniqZ hm h2.1 ⟨le_rfl, by omega⟩ ?_
      have q := congrArg Prod.fst ((red_lf (p := y.1) hm (nbr x true)).trans r)
      refine q.trans ?_
      show (nbr (lf m y.1 x) true).1 % (m : ℤ) = _
      simp only [nbr, if_true]; rw [e2, show y.1.1 + (m : ℤ) - 1 + 1 = y.1.1 + m by ring, Int.add_emod_right]
    refine ⟨?_, ?_, ?_, hv⟩
    · show (y.1.1 : ℝ) + (m : ℕ) - 1 - ((lf m y.1 x).1 : ℝ) = 0; rw [e2]; push_cast; ring
    · show ((lf m y.1 (nbr x true)).1 : ℝ) - y.1.1 = 0; rw [e3]; ring
    · rfl
variable {κ : Fin k → ℕ} (sep : ∀ j i, ts i ≠ s j → 100 * ((2 : ℝ) ^ κ j)⁻¹ ≤ |rr m y.2 (ts i) - rr m y.2 (s j)|)
include sep
/-- half times in the middle halves of the intervals -/
theorem Cfg.ofmid {α β : Fin k → ℝ} (ha : α ∈ (mkR m y wr s e1 κ).times) (hb : β ∈ (mkR m y wr s e1 κ).times) : Cfg m y ts ev s e1 t e2 α β fun j => ((2 : ℝ) ^ κ j)⁻¹ := by
  have p : ∀ j, 0 < ((2 : ℝ) ^ κ j)⁻¹ := fun j => by positivity
  have L : ∀ j, (mkE m y (s j) (κ j) (e1 j)).len = ((2 : ℝ) ^ κ j)⁻¹ := fun j => mkE_len
  exact C.move (fun j => (p j).le) (fun j => (mid_abs (by rw [L]; exact p j) mkE_mem (ha j)).trans (L j).le) (fun j => (mid_abs (by rw [L]; exact p j) mkE_mem (hb j)).trans (L j).le) sep
theorem Cfg.disj (i j : Fin k) (h : i ≠ j) : let r := mkR m y wr s e1 κ
    (r.ev i).lo + (r.ev i).len ≤ (r.ev j).lo ∨ (r.ev j).lo + (r.ev j).len ≤ (r.ev i).lo := by
  intro r
  have p : ∀ j, 0 < ((2 : ℝ) ^ κ j)⁻¹ := fun j => by positivity
  have mi := mkE_mem (m := m) (y := y) (s := s i) (κ := κ i) (e := e1 i); have mj := mkE_mem (m := m) (y := y) (s := s j) (κ := κ j) (e := e1 j)
  have li := mkE_len (m := m) (y := y) (s := s i) (κ := κ i) (e := e1 i); have lj := mkE_len (m := m) (y := y) (s := s j) (κ := κ j) (e := e1 j)
  obtain ⟨i0, h1, -⟩ := C.sx i; obtain ⟨j0, h2, -⟩ := C.sx j
  have ne : s i ≠ s j := fun e => h (C.sm.injective e)
  have a := sep j i0 (by rw [h1]; exact ne); have b := sep i j0 (by rw [h2]; exact ne.symm)
  rw [h1] at a; rw [h2] at b
  have pi := p i; have pj := p j
  show (mkE m y (s i) (κ i) (e1 i)).lo + (mkE m y (s i) (κ i) (e1 i)).len ≤ (mkE m y (s j) (κ j) (e1 j)).lo ∨ (mkE m y (s j) (κ j) (e1 j)).lo + (mkE m y (s j) (κ j) (e1 j)).len ≤ (mkE m y (s i) (κ i) (e1 i)).lo
  rw [li] at mi ⊢; rw [lj] at mj ⊢
  rcases le_total (rr m y.2 (s i)) (rr m y.2 (s j)) with c | c
  · left; rw [abs_of_nonneg (by linarith)] at b; rw [abs_of_nonpos (by linarith)] at a; linarith [mi.1, mj.2]
  · right; rw [abs_of_nonneg (by linarith)] at a; rw [abs_of_nonpos (by linarith)] at b; linarith [mi.2, mj.1]
/-- no internal event in the intervals -/
theorem Cfg.forb (i : Fin l) : rr m y.2 (t i) ∉ (mkR m y wr s e1 κ).forbidden := by
  rintro ⟨j, h1, h2⟩
  have mj := mkE_mem (m := m) (y := y) (s := s j) (κ := κ j) (e := e1 j)
  have lj := mkE_len (m := m) (y := y) (s := s j) (κ := κ j) (e := e1 j)
  have h1 : (mkE m y (s j) (κ j) (e1 j)).lo ≤ rr m y.2 (t i) := h1
  have h2 : rr m y.2 (t i) < (mkE m y (s j) (κ j) (e1 j)).lo + (mkE m y (s j) (κ j) (e1 j)).len := h2
  obtain ⟨i0, h3, -⟩ := C.tx i
  have a := sep j i0 (by rw [h3]; exact (C.st j i).symm)
  rw [h3] at a; rw [lj] at mj h2
  have p : 0 < ((2 : ℝ) ^ κ j)⁻¹ := by positivity
  have : |rr m y.2 (t i) - rr m y.2 (s j)| ≤ ((2 : ℝ) ^ κ j)⁻¹ := abs_le.2 ⟨by linarith, by linarith⟩
  linarith
/-- inside the box and dyadic -/
theorem Cfg.dyad (j : Fin k) : let e := mkE m y (s j) (κ j) (e1 j); let Q := cutBox m hm y
    0 < e.len ∧ Q.t0 ≤ e.lo ∧ e.lo + e.len ≤ Q.t1 ∧ ∃ k i : ℤ, e.len = (2 : ℝ) ^ k ∧ e.lo = y.2 + i * (2 : ℝ) ^ k := by
  have p : (0 : ℝ) < 2 ^ κ j := by positivity
  obtain ⟨r1, r2⟩ := C.pos1 hm j
  dsimp only
  rw [mkE_len, mkE_lo]
  set z := ⌊(rr m y.2 (s j) - y.2) * 2 ^ κ j⌋ with hz
  have z0 : 0 ≤ z := Int.floor_nonneg.2 (mul_nonneg (by linarith) p.le)
  have z1 : z + 1 ≤ m * 2 ^ κ j := by
    have : z < (m * 2 ^ κ j : ℤ) := Int.floor_lt.2 (by push_cast; exact mul_lt_mul_of_pos_right (by linarith) p)
    omega
  have z1' : (z : ℝ) + 1 ≤ m * 2 ^ κ j := by exact_mod_cast z1
  have z0' : (0 : ℝ) ≤ z := by exact_mod_cast z0
  refine ⟨by positivity, ?_, ?_, -(κ j : ℤ), z, by rw [zpow_neg, zpow_natCast], by rw [zpow_neg, zpow_natCast]⟩
  · show y.2 ≤ _; have : 0 ≤ (z : ℝ) * (2 ^ κ j)⁻¹ := by positivity
    linarith
  · show _ ≤ y.2 + (m : ℝ)
    have : ((z : ℝ) + 1) * (2 ^ κ j)⁻¹ ≤ m := by rw [← div_eq_mul_inv, div_le_iff₀ p]; exact z1'
    linarith
end
end FH.DT
#print axioms FH.DT.dy_choice
#print axioms FH.DT.Cfg.dyad
