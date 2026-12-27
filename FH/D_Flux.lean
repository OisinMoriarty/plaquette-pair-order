/-
FH.D_Flux: the fluxes of a wall record are additive under dyadic subdivision, and the six root fluxes add up to the net
count ((B11), last equality). Proved. Used to discharge the hypotheses of Theorem E.15(7) in the proof of Theorem D.19.
-/
import FH.D_Pins
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH

/-! ## Planes -/
section planes
variable {o lo hi : ℤ} {up : Bool}

theorem roundTo_between_D {m : ℚ} (h1 : (b₀ : ℤ) ∣ lo - o) (h2 : (b₀ : ℤ) ∣ hi - o) (h3 : (lo : ℚ) ≤ m)
    (h4 : m ≤ hi) : lo ≤ roundTo o up m ∧ roundTo o up m ≤ hi ∧ (b₀ : ℤ) ∣ roundTo o up m - o := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  have hb : (0 : ℚ) < (b₀ : ℚ) := by norm_num [b₀]
  have hbz : (0 : ℤ) ≤ (b₀ : ℤ) := by positivity
  have e1 : (lo : ℚ) = o + b₀ * p := by
    have : lo = o + b₀ * p := by linarith
    rw [this]; push_cast; ring
  have e2 : (hi : ℚ) = o + b₀ * q := by
    have : hi = o + b₀ * q := by linarith
    rw [this]; push_cast; ring
  have g1 : (p : ℚ) ≤ (m - o) / b₀ := by rw [le_div_iff₀ hb]; linarith
  have g2 : (m - o) / b₀ ≤ (q : ℚ) := by rw [div_le_iff₀ hb]; linarith
  unfold roundTo
  cases up
  · have a1 : p ≤ ⌊(m - o) / (b₀ : ℚ)⌋ := Int.le_floor.2 g1
    have a2 : ⌊(m - o) / (b₀ : ℚ)⌋ ≤ q := by exact_mod_cast (Int.floor_le _).trans g2
    have := mul_le_mul_of_nonneg_left a1 hbz
    have := mul_le_mul_of_nonneg_left a2 hbz
    refine ⟨by simp only [Bool.false_eq_true, if_false]; linarith, by simp only [Bool.false_eq_true, if_false]; linarith, ?_⟩
    exact ⟨⌊(m - o) / (b₀ : ℚ)⌋, by simp only [Bool.false_eq_true, if_false]; ring⟩
  · have a1 : p ≤ ⌈(m - o) / (b₀ : ℚ)⌉ := by exact_mod_cast g1.trans (Int.le_ceil _)
    have a2 : ⌈(m - o) / (b₀ : ℚ)⌉ ≤ q := Int.ceil_le.2 g2
    have := mul_le_mul_of_nonneg_left a1 hbz
    have := mul_le_mul_of_nonneg_left a2 hbz
    refine ⟨by simp only [if_true]; linarith, by simp only [if_true]; linarith, ?_⟩
    exact ⟨⌈(m - o) / (b₀ : ℚ)⌉, by simp only [if_true]; ring⟩

theorem xplane_even_D (j k : ℕ) : xplane o up lo hi (j + 1) (2 * k) = xplane o up lo hi j k := by
  show (if 2 * k % 2 = 0 then _ else _) = _
  rw [if_pos (by omega), Nat.mul_div_cancel_left _ (by norm_num)]
theorem xplane_odd_D (j k : ℕ) : xplane o up lo hi (j + 1) (2 * k + 1) =
    roundTo o up ((xplane o up lo hi j k + xplane o up lo hi j (k + 1) : ℤ) / 2) := by
  show (if (2 * k + 1) % 2 = 0 then _ else _) = _
  rw [if_neg (by omega), show (2 * k + 1) / 2 = k by omega]

/-- planes lie on the rounding lattice and are ordered -/
theorem xplane_mono_D (h1 : (b₀ : ℤ) ∣ lo - o) (h2 : (b₀ : ℤ) ∣ hi - o) (h : lo ≤ hi) (j : ℕ) :
    ∀ k, k < 2 ^ j → (b₀ : ℤ) ∣ xplane o up lo hi j k - o ∧ (b₀ : ℤ) ∣ xplane o up lo hi j (k + 1) - o ∧
      xplane o up lo hi j k ≤ xplane o up lo hi j (k + 1) := by
  induction j with
  | zero =>
    intro k hk
    have : k = 0 := by simpa using hk
    subst this
    exact ⟨h1, h2, h⟩
  | succ j ih =>
    intro k hk
    have hk' : k / 2 < 2 ^ j := by rw [pow_succ] at hk; omega
    obtain ⟨a1, a2, a3⟩ := ih (k / 2) hk'
    have a3' : (xplane o up lo hi j (k / 2) : ℚ) ≤ xplane o up lo hi j (k / 2 + 1) := by exact_mod_cast a3
    obtain ⟨r1, r2, r3⟩ := roundTo_between_D (up := up)
      (m := ((xplane o up lo hi j (k / 2) + xplane o up lo hi j (k / 2 + 1) : ℤ) : ℚ) / 2) a1 a2
      (by push_cast; linarith) (by push_cast; linarith)
    rcases Nat.even_or_odd' k with ⟨i, hi | hi⟩
    · have hd : k / 2 = i := by omega
      rw [hd] at a1 a2 a3 r1 r2 r3
      rw [hi, xplane_even_D, xplane_odd_D]; exact ⟨a1, r3, r1⟩
    · have hd : k / 2 = i := by omega
      rw [hd] at a1 a2 a3 r1 r2 r3
      rw [hi, xplane_odd_D, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, xplane_even_D]; exact ⟨r3, a2, r2⟩
end planes

open Classical in
def chi {α : Type*} (S : Set α) (x : α) : ℤ := if x ∈ S then 1 else 0

theorem chi_Ico {a b c x : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) :
    chi (Set.Ico a c) x = chi (Set.Ico a b) x + chi (Set.Ico b c) x := by
  unfold chi
  simp only [Set.mem_Ico]
  by_cases p : a ≤ x <;> by_cases q : x < b <;> by_cases r : x < c <;>
    simp only [p, q, r, and_true, and_false, if_true, if_false] <;>
    first
    | (have hq := not_lt.1 q; simp [hq]; done)
    | (have hq := not_le.2 q; simp [hq]; done)
    | (exfalso; linarith [not_lt.1 r])
    | (exfalso; linarith [not_le.1 p, not_lt.1 q])
theorem chi_prod {A B : Set ℝ} (p : ℝ × ℝ) : chi (A ×ˢ B) p = chi A p.1 * chi B p.2 := by
  unfold chi; by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ B <;> simp [Set.mem_prod, h1, h2]

section box
variable {Q : Box} (hQ : Q.OnLattice)
include hQ
theorem ivl1_split {j k : ℕ} (hk : k < 2 ^ j) (x : ℝ) :
    chi (ivl1 Q j k) x = chi (ivl1 Q (j + 1) (2 * k)) x + chi (ivl1 Q (j + 1) (2 * k + 1)) x := by
  obtain ⟨h1, -, h3, -⟩ := hQ
  have h3' : (b₀ : ℤ) ∣ Q.L1 := by exact_mod_cast h3
  have m := xplane_mono_D (up := Q.ph.up1) (hi := Q.x1 + Q.L1) h1
    (by rw [show Q.x1 + (Q.L1 : ℤ) - Q.ph.o.1 = (Q.x1 - Q.ph.o.1) + Q.L1 by ring]; exact dvd_add h1 h3') (by omega) (j + 1)
  have m1 := (m (2 * k) (by rw [pow_succ]; omega)).2.2
  have m2 := (m (2 * k + 1) (by rw [pow_succ]; omega)).2.2
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring] at m2
  unfold ivl1
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
  rw [xplane_even_D] at m1 m2 ⊢
  rw [xplane_even_D]
  exact chi_Ico (by exact_mod_cast m1) (by exact_mod_cast m2)
theorem ivl2_split {j k : ℕ} (hk : k < 2 ^ j) (x : ℝ) :
    chi (ivl2 Q j k) x = chi (ivl2 Q (j + 1) (2 * k)) x + chi (ivl2 Q (j + 1) (2 * k + 1)) x := by
  obtain ⟨-, h1, -, h3⟩ := hQ
  have h3' : (b₀ : ℤ) ∣ Q.L2 := by exact_mod_cast h3
  have m := xplane_mono_D (up := Q.ph.up2) (hi := Q.x2 + Q.L2) h1
    (by rw [show Q.x2 + (Q.L2 : ℤ) - Q.ph.o.2 = (Q.x2 - Q.ph.o.2) + Q.L2 by ring]; exact dvd_add h1 h3') (by omega) (j + 1)
  have m1 := (m (2 * k) (by rw [pow_succ]; omega)).2.2
  have m2 := (m (2 * k + 1) (by rw [pow_succ]; omega)).2.2
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring] at m2
  unfold ivl2
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
  rw [xplane_even_D] at m1 m2 ⊢
  rw [xplane_even_D]
  exact chi_Ico (by exact_mod_cast m1) (by exact_mod_cast m2)
omit hQ in
theorem ivlt_split {j k : ℕ} (x : ℝ) :
    chi (ivlt Q j k) x = chi (ivlt Q (j + 1) (2 * k)) x + chi (ivlt Q (j + 1) (2 * k + 1)) x := by
  have hl := Q.hlen
  have p : (0 : ℝ) < 2 ^ j := by positivity
  have e0 : tplane Q (j + 1) (2 * k) = tplane Q j k := by
    unfold tplane; rw [pow_succ]; push_cast; field_simp
  have e2 : tplane Q (j + 1) (2 * k + 1 + 1) = tplane Q j (k + 1) := by
    unfold tplane; rw [pow_succ]; push_cast; field_simp; ring
  have m1 : tplane Q (j + 1) (2 * k) ≤ tplane Q (j + 1) (2 * k + 1) := by unfold tplane; gcongr; omega
  have m2 : tplane Q (j + 1) (2 * k + 1) ≤ tplane Q (j + 1) (2 * k + 1 + 1) := by unfold tplane; gcongr; omega
  unfold ivlt
  rw [e0] at m1 ⊢; rw [e2] at m2 ⊢
  exact chi_Ico m1 m2

/-- the four children partition a tile -/
theorem region_split_D {T : Tile} (hT : TileIdx T) (p : ℝ × ℝ) : chi (T.region Q) p =
    ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2,
      chi (Tile.region Q ⟨T.f, T.j + 1, 2 * T.k1 + a, 2 * T.k2 + b⟩) p := by
  obtain ⟨f, j, k1, k2⟩ := T
  obtain ⟨h1, h2⟩ := hT
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
  cases f <;> simp only [Tile.region, chi_prod]
  · rw [ivl2_split hQ h1, ivlt_split (k := k2)]; ring
  · rw [ivl2_split hQ h1, ivlt_split (k := k2)]; ring
  · rw [ivl1_split hQ h1, ivlt_split (k := k2)]; ring
  · rw [ivl1_split hQ h1, ivlt_split (k := k2)]; ring
  · rw [ivl1_split hQ h1, ivl2_split hQ h2]; ring
  · rw [ivl1_split hQ h1, ivl2_split hQ h2]; ring
end box

/-! ## Fluxes as sums against the indicator of the tile -/
theorem sumDn_onTile_D (Q : Box) (lam : Record) (T : Tile) : sumDn (onTile Q lam T) =
    (lam.acts.map fun a => (if a.f = T.f then a.u.dn else 0) * chi (T.region Q) a.foot).sum := by
  unfold onTile
  induction lam.acts with
  | nil => simp [sumDn]
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ← ih, List.filter_cons]
    unfold chi
    by_cases h1 : a.f = T.f <;> by_cases h2 : a.foot ∈ T.region Q <;> simp [h1, h2, sumDn]

theorem NP_chi (Q : Box) (w : Word) (T : Tile) :
    NP Q w T = ∑ x ∈ Q.sites, (w x).n * chi (T.region Q) ((x.1 : ℝ), (x.2 : ℝ)) := by
  unfold NP count Tile.sites chi
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
theorem card_chi (Q : Box) (T : Tile) :
    ((T.sites Q).card : ℤ) = ∑ x ∈ Q.sites, chi (T.region Q) ((x.1 : ℝ), (x.2 : ℝ)) := by
  unfold Tile.sites chi
  rw [Finset.card_filter]; push_cast; rfl

theorem list_sum_add {α : Type*} (l : List α) (f g : α → ℤ) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- **Fluxes are additive under subdivision.** -/
theorem flux_additive {P : Params} {Q : Box} (hQ : Q.OnLattice) (lam : Record) : Additive (flux P Q lam) := by
  intro T hT
  have hs := region_split_D hQ hT
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero] at hs ⊢
  have e1 : sumDn (onTile Q lam T) =
      sumDn (onTile Q lam ⟨T.f, T.j + 1, 2 * T.k1, 2 * T.k2⟩) + sumDn (onTile Q lam ⟨T.f, T.j + 1, 2 * T.k1, 2 * T.k2 + 1⟩) +
      (sumDn (onTile Q lam ⟨T.f, T.j + 1, 2 * T.k1 + 1, 2 * T.k2⟩) +
        sumDn (onTile Q lam ⟨T.f, T.j + 1, 2 * T.k1 + 1, 2 * T.k2 + 1⟩)) := by
    simp only [sumDn_onTile_D, ← list_sum_add]
    refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
    rw [hs]; ring
  have e2 : ∀ w, NP Q w T =
      NP Q w ⟨T.f, T.j + 1, 2 * T.k1, 2 * T.k2⟩ + NP Q w ⟨T.f, T.j + 1, 2 * T.k1, 2 * T.k2 + 1⟩ +
      (NP Q w ⟨T.f, T.j + 1, 2 * T.k1 + 1, 2 * T.k2⟩ + NP Q w ⟨T.f, T.j + 1, 2 * T.k1 + 1, 2 * T.k2 + 1⟩) := by
    intro w
    simp only [NP_chi, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [hs]; ring
  have e3 : ((T.sites Q).card : ℤ) =
      (Tile.sites Q ⟨T.f, T.j + 1, 2 * T.k1, 2 * T.k2⟩).card + (Tile.sites Q ⟨T.f, T.j + 1, 2 * T.k1, 2 * T.k2 + 1⟩).card +
      ((Tile.sites Q ⟨T.f, T.j + 1, 2 * T.k1 + 1, 2 * T.k2⟩).card +
        (Tile.sites Q ⟨T.f, T.j + 1, 2 * T.k1 + 1, 2 * T.k2 + 1⟩).card) := by
    simp only [card_chi, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [hs]
  have e3' := congrArg (Int.cast : ℤ → ℝ) e3
  push_cast at e3'
  unfold flux
  cases hf : T.f <;> simp only [hf] at e1 e2 e3' ⊢ <;> rw [e1] <;> try rw [e2, e3']
  all_goals push_cast; ring

/-! ## The root fluxes -/
theorem sum_tilesAt_zero (g : Tile → ℝ) : ∑ T ∈ tilesAt 0, g T = ∑ f : Face, g ⟨f, 0, 0, 0⟩ := by
  have : tilesAt 0 = Finset.univ.image fun f : Face => (⟨f, 0, 0, 0⟩ : Tile) := by decide
  rw [this, Finset.sum_image]
  intro a _ b _ h; exact (Tile.mk.injEq .. ▸ h).1

theorem univ_face (g : Face → ℝ) : ∑ f : Face, g f = g .x1lo + g .x1hi + g .x2lo + g .x2hi + g .tlo + g .thi := by
  have : (Finset.univ : Finset Face) = {.x1lo, .x1hi, .x2lo, .x2hi, .tlo, .thi} := by decide
  rw [this]; simp; ring

/-- (B11): the net count is the sum of the six root fluxes, for a well formed record without added actions. -/
theorem net_eq_sum_flux {P : Params} {Q : Box} {lam : Record} (hwf : WellFormed Q lam) (hadd : lam.added = []) :
    ∑ T ∈ tilesAt 0, flux P Q lam T = netCount Q lam := by
  have hx : ∀ x ∈ Q.sites, (x.1 : ℝ) ∈ ivl1 Q 0 0 ∧ (x.2 : ℝ) ∈ ivl2 Q 0 0 := by
    intro x hx
    simp only [Box.sites, Finset.mem_product, Finset.mem_Ico] at hx
    simp only [ivl1, ivl2, xplane, Set.mem_Ico]
    exact ⟨⟨by simpa using (by exact_mod_cast hx.1.1 : (Q.x1 : ℝ) ≤ x.1), by simpa using (by exact_mod_cast hx.1.2 : (x.1 : ℝ) < ((Q.x1 + Q.L1 : ℤ) : ℝ))⟩,
      ⟨by simpa using (by exact_mod_cast hx.2.1 : (Q.x2 : ℝ) ≤ x.2), by simpa using (by exact_mod_cast hx.2.2 : (x.2 : ℝ) < ((Q.x2 + Q.L2 : ℤ) : ℝ))⟩⟩
  have ht : ∀ t, Q.t0 < t → t < Q.t1 → t ∈ ivlt Q 0 0 := by
    intro t h1 h2
    simp only [ivlt, tplane, Set.mem_Ico, Box.t1] at h2 ⊢
    constructor
    · simpa using h1.le
    · simpa using h2
  have hact : ∀ f : Face, sumDn (onTile Q lam ⟨f, 0, 0, 0⟩) = (lam.acts.map fun a => if a.f = f then a.u.dn else 0).sum := by
    intro f
    rw [sumDn_onTile_D]
    refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
    by_cases hf : a.f = f
    · obtain ⟨h1, h2, h3, -, h5⟩ := hwf a ha
      have hk : a.kind ≠ .added := by
        intro hk
        have : a ∈ lam.added := List.mem_filter.2 ⟨ha, by simpa using hk⟩
        rw [hadd] at this; simp at this
      have h6 := h5 hk
      have hmem : a.foot ∈ Tile.region Q ⟨f, 0, 0, 0⟩ := by
        subst hf
        cases hff : a.f <;> rw [hff] at h6 <;> simp only [Tile.region] <;>
          first
          | (rw [h6.1]; first
              | exact ⟨(hx _ h1).2, ht _ h2 h3⟩
              | exact ⟨(hx _ h1).1, ht _ h2 h3⟩)
          | (rw [h6]; exact hx _ h1)
      simp [chi, hmem]
    · simp [hf]
  have hsum : ∀ l : List Action, (l.map fun a => a.u.dn).sum =
      (l.map fun a => if a.f = .x1lo then a.u.dn else 0).sum + (l.map fun a => if a.f = .x1hi then a.u.dn else 0).sum +
      (l.map fun a => if a.f = .x2lo then a.u.dn else 0).sum + (l.map fun a => if a.f = .x2hi then a.u.dn else 0).sum +
      (l.map fun a => if a.f = .tlo then a.u.dn else 0).sum + (l.map fun a => if a.f = .thi then a.u.dn else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; cases a.f <;> simp <;> ring
  have hs : ∀ f : Face, f.temporal = true → Tile.sites Q ⟨f, 0, 0, 0⟩ = Q.sites := by
    intro f hf
    classical
    unfold Tile.sites
    refine Finset.filter_true_of_mem ?_
    intro x h
    cases f <;> simp only [Face.temporal, Bool.false_eq_true] at hf <;> exact hx x h
  rw [sum_tilesAt_zero, univ_face]
  simp only [flux, hact, NP, hs .tlo rfl, hs .thi rfl]
  unfold netCount sumDn
  rw [hsum lam.acts]
  push_cast; ring
#print axioms flux_additive
#print axioms net_eq_sum_flux
end FH
