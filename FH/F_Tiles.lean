/-
FH.F_Tiles: finite geometry used to discharge hypotheses in F_Cite. All proved.
Dyadic planes stay ordered under rounding; tile fluxes are additive under subdivision; (B11): the top-level fluxes of a
record without added actions add up to the net count; monotonicity of the tests in the tolerances.
-/
import FH.F_Stmt2
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH

theorem roundTo_between (o lo hi : ℤ) (up : Bool) (h1 : (b₀ : ℤ) ∣ lo - o) (h2 : (b₀ : ℤ) ∣ hi - o) (h : lo ≤ hi) :
    lo ≤ roundTo o up ((lo + hi : ℤ) / 2) ∧ roundTo o up ((lo + hi : ℤ) / 2) ≤ hi ∧
      (b₀ : ℤ) ∣ roundTo o up ((lo + hi : ℤ) / 2) - o := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have hb0 : (0 : ℤ) < b₀ := by norm_num [b₀]
  have hq : (0 : ℚ) < (b₀ : ℚ) := by norm_num [b₀]
  have hab : a ≤ b := by
    have : (b₀ : ℤ) * a ≤ b₀ * b := by linarith
    exact le_of_mul_le_mul_left this hb0
  have hv : ((((lo + hi : ℤ) : ℚ) / 2 - o) / b₀) = ((a : ℚ) + b) / 2 := by
    have e1 : (lo : ℚ) = o + b₀ * a := by exact_mod_cast (by linarith : lo = o + b₀ * a)
    have e2 : (hi : ℚ) = o + b₀ * b := by exact_mod_cast (by linarith : hi = o + b₀ * b)
    push_cast
    rw [e1, e2]; field_simp; ring
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  unfold roundTo
  cases up
  · simp only [Bool.false_eq_true, if_false]
    rw [hv]
    have f1 : a ≤ ⌊((a : ℚ) + b) / 2⌋ := Int.le_floor.2 (by linarith)
    have f2 : ⌊((a : ℚ) + b) / 2⌋ ≤ b := by
      have := Int.floor_le (((a : ℚ) + b) / 2)
      exact_mod_cast (this.trans (by linarith) : ((⌊((a : ℚ) + b) / 2⌋ : ℤ) : ℚ) ≤ b)
    refine ⟨by nlinarith, by nlinarith, by rw [add_sub_cancel_left]; exact dvd_mul_right _ _⟩
  · simp only [if_true]
    rw [hv]
    have f1 : ⌈((a : ℚ) + b) / 2⌉ ≤ b := Int.ceil_le.2 (by linarith)
    have f2 : a ≤ ⌈((a : ℚ) + b) / 2⌉ := by
      have := Int.le_ceil (((a : ℚ) + b) / 2)
      exact_mod_cast ((by linarith : (a : ℚ) ≤ _).trans this)
    refine ⟨by nlinarith, by nlinarith, by rw [add_sub_cancel_left]; exact dvd_mul_right _ _⟩

theorem xplane_even (o : ℤ) (up : Bool) (lo hi : ℤ) (j k : ℕ) :
    xplane o up lo hi (j + 1) (2 * k) = xplane o up lo hi j k := by simp [xplane]
theorem xplane_odd (o : ℤ) (up : Bool) (lo hi : ℤ) (j k : ℕ) :
    xplane o up lo hi (j + 1) (2 * k + 1) =
      roundTo o up ((xplane o up lo hi j k + xplane o up lo hi j (k + 1) : ℤ) / 2) := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [xplane, h1, h2]

/-- planes lie on the rounding lattice and are ordered -/
theorem xplane_mono (o : ℤ) (up : Bool) (lo hi : ℤ) (h1 : (b₀ : ℤ) ∣ lo - o) (h2 : (b₀ : ℤ) ∣ hi - o) (h : lo ≤ hi) :
    ∀ j k, k < 2 ^ j → xplane o up lo hi j k ≤ xplane o up lo hi j (k + 1) ∧
      (b₀ : ℤ) ∣ xplane o up lo hi j k - o ∧ (b₀ : ℤ) ∣ xplane o up lo hi j (k + 1) - o := by
  intro j
  induction j with
  | zero => intro k hk; obtain rfl : k = 0 := by simpa using hk
            exact ⟨by simpa [xplane] using h, by simpa [xplane] using h1, by simpa [xplane] using h2⟩
  | succ j ih =>
    intro k hk
    rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    · obtain ⟨a, b, c⟩ := ih i (by rw [pow_succ] at hk; omega)
      obtain ⟨u, v, w⟩ := roundTo_between o _ _ up b c a
      rw [xplane_even, xplane_odd]; exact ⟨u, b, w⟩
    · obtain ⟨a, b, c⟩ := ih i (by rw [pow_succ] at hk; omega)
      obtain ⟨u, v, w⟩ := roundTo_between o _ _ up b c a
      rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, xplane_even, xplane_odd]; exact ⟨v, w, c⟩

theorem Ico_split {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) (x : ℝ) :
    (x ∈ Set.Ico a c ↔ x ∈ Set.Ico a b ∨ x ∈ Set.Ico b c) ∧ ¬ (x ∈ Set.Ico a b ∧ x ∈ Set.Ico b c) := by
  simp only [Set.mem_Ico]
  refine ⟨⟨fun ⟨u, v⟩ => (lt_or_ge x b).imp (fun w => ⟨u, w⟩) fun w => ⟨w, v⟩, ?_⟩, fun ⟨⟨_, u⟩, v, _⟩ => absurd u (not_lt.2 v)⟩
  rintro (⟨u, v⟩ | ⟨u, v⟩)
  · exact ⟨u, v.trans_le h2⟩
  · exact ⟨h1.trans u, v⟩

/-- a set of reals is the disjoint union of its two halves -/
def Halves (A B C : Set ℝ) : Prop := ∀ x, (x ∈ A ↔ x ∈ B ∨ x ∈ C) ∧ ¬ (x ∈ B ∧ x ∈ C)

theorem ivl1_halves {Q : Box} (h : Q.OnLattice) {j k : ℕ} (hk : k < 2 ^ j) :
    Halves (ivl1 Q j k) (ivl1 Q (j + 1) (2 * k)) (ivl1 Q (j + 1) (2 * k + 1)) := by
  obtain ⟨a, _, c, _⟩ := h
  have c' : (b₀ : ℤ) ∣ Q.x1 + Q.L1 - Q.ph.o.1 := by
    have := dvd_add a (Int.natCast_dvd_natCast.2 c); convert this using 1; ring
  obtain ⟨u, v, w⟩ := xplane_mono Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) a c' (by linarith [Int.natCast_nonneg Q.L1]) j k hk
  obtain ⟨p, q, _⟩ := roundTo_between _ _ _ Q.ph.up1 v w u
  intro x
  unfold ivl1
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, xplane_even, xplane_even, xplane_odd]
  exact Ico_split (by exact_mod_cast p) (by exact_mod_cast q) x
theorem ivl2_halves {Q : Box} (h : Q.OnLattice) {j k : ℕ} (hk : k < 2 ^ j) :
    Halves (ivl2 Q j k) (ivl2 Q (j + 1) (2 * k)) (ivl2 Q (j + 1) (2 * k + 1)) := by
  obtain ⟨_, a, _, c⟩ := h
  have c' : (b₀ : ℤ) ∣ Q.x2 + Q.L2 - Q.ph.o.2 := by
    have := dvd_add a (Int.natCast_dvd_natCast.2 c); convert this using 1; ring
  obtain ⟨u, v, w⟩ := xplane_mono Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) a c' (by linarith [Int.natCast_nonneg Q.L2]) j k hk
  obtain ⟨p, q, _⟩ := roundTo_between _ _ _ Q.ph.up2 v w u
  intro x
  unfold ivl2
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, xplane_even, xplane_even, xplane_odd]
  exact Ico_split (by exact_mod_cast p) (by exact_mod_cast q) x
theorem ivlt_halves (Q : Box) (j k : ℕ) :
    Halves (ivlt Q j k) (ivlt Q (j + 1) (2 * k)) (ivlt Q (j + 1) (2 * k + 1)) := by
  intro x
  have hl := Q.hlen
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  have e1 : tplane Q (j + 1) (2 * k) = tplane Q j k := by
    unfold tplane; push_cast; rw [pow_succ]; field_simp
  have e2 : tplane Q (j + 1) (2 * k + 1 + 1) = tplane Q j (k + 1) := by
    unfold tplane; push_cast; rw [pow_succ]; field_simp; ring
  have m : ∀ (i a b : ℕ), a ≤ b → tplane Q i a ≤ tplane Q i b := by
    intro i a b hab; unfold tplane
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    have h3 : (0 : ℝ) < 2 ^ i := by positivity
    gcongr
  unfold ivlt
  have m1 := m (j + 1) (2 * k) (2 * k + 1) (by omega)
  have m2 := m (j + 1) (2 * k + 1) (2 * k + 1 + 1) (by omega)
  rw [e1] at m1; rw [e2] at m2
  rw [e1, e2]
  exact Ico_split m1 m2 x

theorem quadP {a b c d e f : Prop} (h : a ↔ b ∨ c) (h' : ¬ (b ∧ c)) (k : d ↔ e ∨ f) (k' : ¬ (e ∧ f)) (M : Type) [AddCommMonoid M] (y : M) :
    (@ite M (a ∧ d) (Classical.propDecidable _) y 0) =
      (@ite M (b ∧ e) (Classical.propDecidable _) y 0) + (@ite M (c ∧ e) (Classical.propDecidable _) y 0) +
      (@ite M (b ∧ f) (Classical.propDecidable _) y 0) + (@ite M (c ∧ f) (Classical.propDecidable _) y 0) := by
  obtain rfl := propext h
  obtain rfl := propext k
  by_cases h1 : b <;> by_cases h2 : c <;> by_cases h3 : e <;> by_cases h4 : f <;> simp_all

/-- Splitting a product into four: indicator form. -/
theorem quad {A B C D E F : Set ℝ} (h : Halves A B C) (h' : Halves D E F) (p : ℝ × ℝ) (M : Type) [AddCommMonoid M] (y : M) :
    (@ite M (p ∈ A ×ˢ D) (Classical.propDecidable _) y 0) =
      (@ite M (p ∈ B ×ˢ E) (Classical.propDecidable _) y 0) + (@ite M (p ∈ C ×ˢ E) (Classical.propDecidable _) y 0) +
      (@ite M (p ∈ B ×ˢ F) (Classical.propDecidable _) y 0) + (@ite M (p ∈ C ×ˢ F) (Classical.propDecidable _) y 0) := by
  exact quadP (h p.1).1 (h p.1).2 (h' p.2).1 (h' p.2).2 M y

def kids (T : Tile) : List Tile := [⟨T.f, T.j + 1, 2 * T.k1, 2 * T.k2⟩, ⟨T.f, T.j + 1, 2 * T.k1 + 1, 2 * T.k2⟩,
  ⟨T.f, T.j + 1, 2 * T.k1, 2 * T.k2 + 1⟩, ⟨T.f, T.j + 1, 2 * T.k1 + 1, 2 * T.k2 + 1⟩]

theorem region_split {Q : Box} (h : Q.OnLattice) (T : Tile) (h1 : T.k1 < 2 ^ T.j) (h2 : T.k2 < 2 ^ T.j) (p : ℝ × ℝ)
    (M : Type) [AddCommMonoid M] (y : M) : (@ite M (p ∈ T.region Q) (Classical.propDecidable _) y 0) =
      ((kids T).map fun T' => @ite M (p ∈ T'.region Q) (Classical.propDecidable _) y 0).sum := by
  obtain ⟨f, j, k1, k2⟩ := T
  cases f <;> simp only [kids, Tile.region, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← add_assoc]
  · exact quad (ivl2_halves h h1) (ivlt_halves Q j k2) p M y
  · exact quad (ivl2_halves h h1) (ivlt_halves Q j k2) p M y
  · exact quad (ivl1_halves h h1) (ivlt_halves Q j k2) p M y
  · exact quad (ivl1_halves h h1) (ivlt_halves Q j k2) p M y
  · exact quad (ivl1_halves h h1) (ivl2_halves h h2) p M y
  · exact quad (ivl1_halves h h1) (ivl2_halves h h2) p M y

open Classical in
theorem sumDn_onTile (Q : Box) (lam : Record) (T : Tile) :
    sumDn (onTile Q lam T) = (lam.acts.map fun a => if a.f = T.f then (if a.foot ∈ T.region Q then a.u.dn else 0) else 0).sum := by
  unfold sumDn onTile
  induction lam.acts with
  | nil => rfl
  | cons a l ih =>
    by_cases h1 : a.f = T.f <;> by_cases h2 : a.foot ∈ T.region Q <;> simp_all

theorem list_sum_map_add4 {α : Type} (l : List α) (f a b c d : α → ℤ) (h : ∀ x, f x = a x + (b x + (c x + d x))) :
    (l.map f).sum = (l.map a).sum + ((l.map b).sum + ((l.map c).sum + (l.map d).sum)) := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, h x]; ring

theorem sumDn_split {Q : Box} (h : Q.OnLattice) (lam : Record) (T : Tile) (h1 : T.k1 < 2 ^ T.j) (h2 : T.k2 < 2 ^ T.j) :
    sumDn (onTile Q lam T) = ((kids T).map fun T' => sumDn (onTile Q lam T')).sum := by
  classical
  simp only [kids, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sumDn_onTile]
  apply list_sum_map_add4
  intro a
  by_cases hf : a.f = T.f
  · have := region_split h T h1 h2 a.foot ℤ a.u.dn
    simp only [kids, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
    simp only [hf, if_true]; convert this
  · simp [hf]

theorem sites_sum_split {Q : Box} (h : Q.OnLattice) (T : Tile) (h1 : T.k1 < 2 ^ T.j) (h2 : T.k2 < 2 ^ T.j) (y : Site → ℝ) :
    ∑ x ∈ T.sites Q, y x = ((kids T).map fun T' => ∑ x ∈ T'.sites Q, y x).sum := by
  classical
  have := fun x : Site => region_split h T h1 h2 ((x.1 : ℝ), (x.2 : ℝ)) ℝ (y x)
  simp only [kids, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Tile.sites, Finset.sum_filter] at this ⊢
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  convert this x

theorem NP_centred (P : Params) (Q : Box) (w : Word) (T : Tile) :
    (NP Q w T : ℝ) - P.ν * (T.sites Q).card = ∑ x ∈ T.sites Q, (((w x).n : ℝ) - P.ν) := by
  simp [NP, count, Finset.sum_sub_distrib, mul_comm]

/-- Tile fluxes are additive under subdivision, for every record and every box on the rounding lattice. -/
theorem flux_add (P : Params) {Q : Box} (h : Q.OnLattice) (lam : Record) (T : Tile) (h1 : T.k1 < 2 ^ T.j) (h2 : T.k2 < 2 ^ T.j) :
    flux P Q lam T = ((kids T).map fun T' => flux P Q lam T').sum := by
  have a := congrArg (Int.cast : ℤ → ℝ) (sumDn_split h lam T h1 h2)
  have b := fun w : Word => sites_sum_split h T h1 h2 fun x => ((w x).n : ℝ) - P.ν
  obtain ⟨f, j, k1, k2⟩ := T
  simp only [kids, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add] at a b
  cases f <;> simp only [kids, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, flux, NP_centred, a, b] <;> ring

/-! ### (B11) -/

theorem onTile_top {Q : Box} {lam : Record} (hw : WellFormed Q lam) (ha : lam.added = []) (f : Face) :
    onTile Q lam ⟨f, 0, 0, 0⟩ = lam.acts.filter fun a => a.f = f := by
  classical
  unfold onTile
  apply List.filter_congr
  intro a hmem
  have hk : a.kind ≠ .added := by
    intro hk
    have : a ∈ lam.added := by simp [Record.added, hmem, hk]
    rw [ha] at this; simp at this
  obtain ⟨hx, t0, t1, _, hf⟩ := hw a hmem
  have hf := hf hk
  simp only [Box.sites, Finset.mem_product, Finset.mem_Ico] at hx
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hx
  have a1' : (Q.x1 : ℝ) ≤ a.u.x.1 := by exact_mod_cast a1
  have a2' : (a.u.x.1 : ℝ) < (Q.x1 : ℝ) + Q.L1 := by exact_mod_cast a2
  have a3' : (Q.x2 : ℝ) ≤ a.u.x.2 := by exact_mod_cast a3
  have a4' : (a.u.x.2 : ℝ) < (Q.x2 : ℝ) + Q.L2 := by exact_mod_cast a4
  have t1' : a.t < Q.t0 + Q.len := t1
  by_cases h : a.f = f
  · subst h
    simp only [decide_true, true_and, decide_eq_true_eq]
    cases hh : a.f <;> rw [hh] at hf <;> simp only [Tile.region] <;> (first | rw [hf.1] | rw [hf]) <;>
      simp [ivl1, ivl2, ivlt, xplane, tplane, a1', a2', a3', a4', t0.le, t1']
  · simp [h]

theorem sum_faces (l : List Action) : (∑ f : Face, sumDn (l.filter fun a => a.f = f)) = sumDn l := by
  induction l with
  | nil => simp [sumDn]
  | cons a l ih =>
    have : ∀ f : Face, sumDn ((a :: l).filter fun a => a.f = f) = (if a.f = f then a.u.dn else 0) + sumDn (l.filter fun a => a.f = f) := by
      intro f; by_cases h : a.f = f <;> simp [h, sumDn]
    simp only [this, Finset.sum_add_distrib, ih]
    simp [sumDn]

theorem sites_top (Q : Box) (f : Face) (h : f.temporal = true) : Tile.sites Q ⟨f, 0, 0, 0⟩ = Q.sites := by
  classical
  unfold Tile.sites
  apply Finset.filter_true_of_mem
  intro x hx
  simp only [Box.sites, Finset.mem_product, Finset.mem_Ico] at hx
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hx
  have a1' : (Q.x1 : ℝ) ≤ x.1 := by exact_mod_cast a1
  have a2' : (x.1 : ℝ) < (Q.x1 : ℝ) + Q.L1 := by exact_mod_cast a2
  have a3' : (Q.x2 : ℝ) ≤ x.2 := by exact_mod_cast a3
  have a4' : (x.2 : ℝ) < (Q.x2 : ℝ) + Q.L2 := by exact_mod_cast a4
  cases f <;> simp_all [Face.temporal, Tile.region, ivl1, ivl2, xplane]

theorem tilesAt_zero (y : Tile → ℝ) : ∑ T ∈ tilesAt 0, y T = ∑ f : Face, y ⟨f, 0, 0, 0⟩ := by
  unfold tilesAt
  rw [Finset.sum_image]
  · simp
  · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h; simpa using h

/-- (B11), second equality, at the top level. -/
theorem netCount_eq_flux (P : Params) {Q : Box} {lam : Record} (hw : WellFormed Q lam) (ha : lam.added = []) :
    (netCount Q lam : ℝ) = ∑ T ∈ tilesAt 0, flux P Q lam T := by
  rw [tilesAt_zero]
  have hs := congrArg (Int.cast : ℤ → ℝ) (sum_faces lam.acts)
  have u : (Finset.univ : Finset Face) = {.x1lo, .x1hi, .x2lo, .x2hi, .tlo, .thi} := by decide
  rw [u] at hs ⊢
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, not_false_iff, or_self,
    Finset.sum_singleton, flux, onTile_top hw ha, NP, sites_top Q .tlo rfl, sites_top Q .thi rfl, Int.cast_add] at hs ⊢
  unfold netCount
  push_cast
  linarith

/-! ### monotonicity of the tests -/

theorem tests_mono (P : Params) (H : ℝ≥0∞) {Q : Box} {lam : Record} (hs : 0 < Q.s) (hh : 0 ≤ P.h₀) (hC : 0 ≤ P.C₀)
    (h : Passes P (tol₀ P) H Q lam) : Passes P (tolD17 P 1) H Q lam := by
  classical
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hT : 0 ≤ TT P H Q.s := by unfold TT; positivity
  have dbl : ∀ {x y : ℝ}, 0 ≤ y → x ≤ 1 * y → x ≤ 2 * y := fun h0 h => by linarith
  have dblT : ∀ (x e : ℝ), x ≤ 1 * Q.s ^ e * TT P H Q.s → x ≤ 2 * Q.s ^ e * TT P H Q.s := fun x e h0 => by
    have : 0 ≤ Q.s ^ e * TT P H Q.s := by positivity
    nlinarith
  have bad : ∀ T, Bad P (2 * P.h₀) Q lam T → Bad P P.h₀ Q lam T := by
    intro T hb
    have hw : P.h₀ * T.width Q ^ 2 ≤ 2 * P.h₀ * T.width Q ^ 2 := by nlinarith [mul_nonneg hh (sq_nonneg (T.width Q))]
    unfold Bad at hb ⊢
    split at hb
    · rename_i ht; rw [if_pos ht]
      exact hb.imp (fun h => hw.trans_lt h) (Or.imp_left fun h => hw.trans_lt h)
    · rename_i ht; rw [if_neg ht]
      obtain ⟨θ, hθ⟩ := hb
      exact ⟨θ, hθ.imp (fun h => hw.trans_lt h) fun h => hw.trans_lt h⟩
  refine ⟨h1, ?_, h3, ?_, fun hr => ⟨?_, ⟨?_, ?_⟩, ?_⟩⟩
  · exact dbl (by positivity) h2
  · refine dbl ?_ h4
    split
    · positivity
    · positivity
  · exact (h5 hr).1
  · exact fun T hT hb => (h5 hr).2.1.1 T hT (bad T hb)
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (dblT _ _ (h5 hr).2.1.2)
    · intro T hT; rw [Finset.mem_filter] at hT ⊢; exact ⟨hT.1, bad T hT.2⟩
    · intro T _ _; have : 0 ≤ T.width Q := by unfold Tile.width; positivity
      positivity
  · refine le_trans (Finset.sum_le_sum fun T _ => ?_) (dblT _ _ (h5 hr).2.2)
    have hw : 0 ≤ T.width Q := by unfold Tile.width; positivity
    refine mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) hw
    have : 0 ≤ P.C₀ * Q.s ^ (2 * P.σ) * T.width Q ^ 2 := by positivity
    simp only [tol₀, tolD17]; nlinarith

/-- An admitted record at `H = ∞` is in the class `𝒜(1)` of Theorem D.17, for every separation exponent. -/
theorem classA_of_admitted (P : Params) {Q : Box} {lam : Record} (Csep : ℝ) (hs : 0 < Q.s) (hh : 0 ≤ P.h₀) (hC : 0 ≤ P.C₀)
    (h : Admitted P ⊤ Q lam) : ClassA P 1 Csep Q lam := by
  obtain ⟨hw, ha, hp⟩ := h
  refine ⟨hw, tests_mono P ⊤ hs hh hC hp, ?_⟩
  have e : ∀ a, a ∉ lam.added := by rw [ha]; simp
  refine ⟨fun a h => absurd h (e a), fun a h => absurd h (e a), fun a h => absurd h (e a), by rw [ha]; exact List.Pairwise.nil,
    fun a h => absurd h (e a), fun a h => absurd h (e a), fun T _ => ?_⟩
  have : nAdded Q lam T = 0 := by
    unfold nAdded
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro a hm hk
    have hm' : a ∈ lam.acts := by unfold onTile at hm; exact List.mem_of_mem_filter hm
    exact e a (by simp [Record.added, hm']; simpa using hk)
  rw [this]; unfold κad; push_cast; positivity

#print axioms flux_add
#print axioms netCount_eq_flux
#print axioms classA_of_admitted
end FH
