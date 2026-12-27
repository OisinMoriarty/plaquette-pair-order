/-
FH.D_Pins: the record with added pins satisfies the hypotheses of Theorem D.17 (the "Adjusted record" paragraph of the
proof of Theorem D.19, line 3492). All proved, for one record; no limits. Used in FH.D_Cite.
-/
import FH.D_Stmt1
import FH.Sanity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH

section widths
variable {B : ℕ} {Q : Box}

theorem two_pow_lastLevel_le (hB : 0 < B) (hs : (B : ℝ) ≤ Q.s) : (2 : ℝ) ^ lastLevel B Q.s ≤ Q.s / B := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h1 : (1 : ℝ) ≤ Q.s / B := by rw [le_div_iff₀ hB']; linarith
  have h2 : ⌊Q.s / B⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊Q.s / B⌋₊ := Nat.le_floor (by simpa using h1)
    omega
  have h3 : 2 ^ lastLevel B Q.s ≤ ⌊Q.s / B⌋₊ := Nat.pow_log_le_self 2 h2
  calc (2 : ℝ) ^ lastLevel B Q.s ≤ (⌊Q.s / B⌋₊ : ℝ) := by exact_mod_cast h3
    _ ≤ Q.s / B := Nat.floor_le (by linarith)

theorem lt_two_pow_lastLevel : Q.s / B < 2 * (2 : ℝ) ^ lastLevel B Q.s := by
  have h3 : ⌊Q.s / B⌋₊ < 2 ^ (lastLevel B Q.s).succ := Nat.lt_pow_succ_log_self (by norm_num) _
  have h4 : ⌊Q.s / B⌋₊ + 1 ≤ 2 ^ (lastLevel B Q.s + 1) := h3
  calc Q.s / B < ⌊Q.s / B⌋₊ + 1 := Nat.lt_floor_add_one _
    _ ≤ (2 : ℝ) ^ (lastLevel B Q.s + 1) := by exact_mod_cast h4
    _ = _ := by ring

theorem mem_allTiles {T : Tile} (h : T ∈ allTiles B Q) : T.j ≤ lastLevel B Q.s ∧ T ∈ tilesAt T.j := by
  simp only [allTiles, Finset.mem_biUnion, Finset.mem_range] at h
  obtain ⟨j, hj, hT⟩ := h
  have : T.j = j := by
    simp only [tilesAt, Finset.mem_image] at hT
    obtain ⟨q, _, rfl⟩ := hT; rfl
  subst this
  exact ⟨by omega, hT⟩

theorem mem_tilesAt_D {T : Tile} {j : ℕ} : T ∈ tilesAt j ↔ T.j = j ∧ T.k1 < 2 ^ j ∧ T.k2 < 2 ^ j := by
  constructor
  · intro h
    simp only [tilesAt, Finset.mem_image, Finset.mem_product, Finset.mem_range] at h
    obtain ⟨q, h, rfl⟩ := h
    exact ⟨rfl, h.2.1, h.2.2⟩
  · rintro ⟨rfl, h1, h2⟩
    simp only [tilesAt, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    exact ⟨(T.f, T.k1, T.k2), ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩

theorem card_tilesAt (j : ℕ) : ((tilesAt j).card : ℝ) ≤ 6 * 4 ^ j := by
  have h : (tilesAt j).card ≤ 6 * (2 ^ j * 2 ^ j) := by
    refine Finset.card_image_le.trans ?_
    simp only [Finset.card_product, Finset.card_range]
    have : (Finset.univ : Finset Face).card = 6 := by decide
    rw [this]
  calc ((tilesAt j).card : ℝ) ≤ ((6 * (2 ^ j * 2 ^ j) : ℕ) : ℝ) := by exact_mod_cast h
    _ = 6 * 4 ^ j := by push_cast; rw [← mul_pow]; norm_num

theorem width_ge (hB : 0 < B) (hs : (B : ℝ) ≤ Q.s) {T : Tile} (h : T ∈ allTiles B Q) : (B : ℝ) ≤ T.width Q := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h1 := two_pow_lastLevel_le hB hs
  have h2 : (2 : ℝ) ^ T.j ≤ 2 ^ lastLevel B Q.s := pow_le_pow_right₀ (by norm_num) (mem_allTiles h).1
  unfold Tile.width
  rw [le_div_iff₀ (by positivity)]
  have h3 := h2.trans h1
  rw [le_div_iff₀ hB'] at h3
  linarith

theorem sum_allTiles_le (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) :
    ∑ T ∈ allTiles B Q, g T.j ≤ ∑ j ∈ Finset.range (lastLevel B Q.s + 1), 6 * 4 ^ j * g j := by
  unfold allTiles
  rw [Finset.sum_biUnion]
  · refine Finset.sum_le_sum fun j _ => ?_
    have : ∑ T ∈ tilesAt j, g T.j = ∑ T ∈ tilesAt j, g j :=
      Finset.sum_congr rfl fun T hT => by rw [(mem_tilesAt_D.1 hT).1]
    rw [this, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_tilesAt j) (hg j)
  · intro i _ j _ hij
    refine Finset.disjoint_left.2 fun T h1 h2 => hij ?_
    rw [← (mem_tilesAt_D.1 h1).1, ← (mem_tilesAt_D.1 h2).1]
end widths

theorem hfun_nonneg (u : ℝ) : 0 ≤ hfun u := le_min (sq_nonneg _) (abs_nonneg _)
theorem hfun_le_sq (u : ℝ) : hfun u ≤ u ^ 2 := min_le_left _ _
theorem hfun_small {x : ℝ} (h : |x| ≤ 1) : hfun x = x ^ 2 := by
  refine min_eq_left ?_
  rw [← sq_abs]; nlinarith [abs_nonneg x]
theorem hfun_big {x : ℝ} (h : 1 ≤ |x|) : hfun x = |x| := by
  refine min_eq_right ?_
  rw [← sq_abs]; nlinarith [abs_nonneg x]
theorem hfun_add (x y : ℝ) : hfun (x + y) ≤ 2 * hfun x + 2 * hfun y := by
  have h0 := abs_add_le x y
  have h1 : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have hx := hfun_nonneg x
  have hy := hfun_nonneg y
  have m1 : hfun (x + y) ≤ |x + y| := min_le_right _ _
  have m2 : hfun (x + y) ≤ (x + y) ^ 2 := min_le_left _ _
  rcases le_total |x| 1 with h | h <;> rcases le_total |y| 1 with h' | h'
  · rw [hfun_small h, hfun_small h']; linarith
  · rw [hfun_big h'] at hy ⊢; linarith
  · rw [hfun_big h] at hx ⊢; linarith
  · rw [hfun_big h, hfun_big h']; linarith

/-! ## The list of pins and the tiles -/

section pins
variable {P : Params} {Q : Box} {lam : Record} {N : ℕ} (u : Fin N → Unit1) (f : Fin N → Face) (t : Fin N → ℝ)

def pinList : List Action := List.ofFn fun i => ⟨t i, u i, f i, faceFoot (f i) (u i).x (t i), .added⟩

open Classical in
/-- pins assigned to a tile -/
def pinsOn (Q : Box) (T : Tile) : List Action :=
  (pinList u f t).filter fun a => a.f = T.f ∧ a.foot ∈ T.region Q

theorem addPins_acts : (addPins lam u f t).acts = lam.acts ++ pinList u f t := rfl
theorem onTile_addPins (T : Tile) : onTile Q (addPins lam u f t) T = onTile Q lam T ++ pinsOn u f t Q T := by
  simp only [onTile, pinsOn, addPins_acts, List.filter_append]
theorem sumDn_append (a b : List Action) : sumDn (a ++ b) = sumDn a + sumDn b := by simp [sumDn]

theorem mem_pinList {a : Action} (h : a ∈ pinList u f t) :
    ∃ i, a = ⟨t i, u i, f i, faceFoot (f i) (u i).x (t i), .added⟩ := by
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 h
  exact ⟨i, rfl⟩
theorem pinList_added {a : Action} (h : a ∈ pinList u f t) : a.kind = .added := by
  obtain ⟨i, rfl⟩ := mem_pinList u f t h; rfl

theorem pin_dn {u : Unit1} (h : pinMove u.a u.a' = true) : (u.dn = 1 ∨ u.dn = -1) ∧ u.dpar = 0 := by
  have h1 := pinMove_spec _ _ h
  exact ⟨h1.1, by unfold Unit1.dpar; rw [h1.2, sub_self]⟩

theorem abs_sumDn_le_D {l : List Action} (h : ∀ a ∈ l, a.u.dn = 1 ∨ a.u.dn = -1) : |(sumDn l : ℝ)| ≤ l.length := by
  induction l with
  | nil => simp [sumDn]
  | cons a l ih =>
    have h1 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h2 : |(a.u.dn : ℝ)| = 1 := by rcases h a List.mem_cons_self with h | h <;> simp [h]
    have : (sumDn (a :: l) : ℝ) = a.u.dn + sumDn l := by simp [sumDn]
    rw [this, List.length_cons]; push_cast
    linarith [abs_add_le (a.u.dn : ℝ) (sumDn l)]

variable (hpin : ∀ i, pinMove (u i).a (u i).a' = true)
include hpin

theorem pinList_dn {a : Action} (h : a ∈ pinList u f t) : a.u.dn = 1 ∨ a.u.dn = -1 := by
  obtain ⟨i, rfl⟩ := mem_pinList u f t h; exact (pin_dn (hpin i)).1

theorem filter_dn (p : Action → Bool) (T : Tile) :
    |(sumDn ((pinsOn u f t Q T).filter p) : ℝ)| ≤ (pinsOn u f t Q T).length := by
  refine (abs_sumDn_le_D fun a ha => pinList_dn u f t hpin
    (List.mem_of_mem_filter (List.mem_of_mem_filter ha))).trans ?_
  exact_mod_cast List.length_filter_le _ _
theorem pinsOn_dn (T : Tile) : |(sumDn (pinsOn u f t Q T) : ℝ)| ≤ (pinsOn u f t Q T).length :=
  abs_sumDn_le_D fun _ ha => pinList_dn u f t hpin (List.mem_of_mem_filter ha)
omit hpin

theorem flux_addPins (T : Tile) :
    flux P Q (addPins lam u f t) T = flux P Q lam T - sumDn (pinsOn u f t Q T) := by
  unfold flux
  rw [onTile_addPins, sumDn_append]
  cases T.f <;> simp only [addPins] <;> push_cast <;> ring

theorem KP_addPins (T : Tile) : KP Q (addPins lam u f t) T = KP Q lam T + (pinsOn u f t Q T).length := by
  simp [KP, onTile_addPins]

theorem clock_addPins : (addPins lam u f t).clock = lam.clock := by
  have : (pinList u f t).filter (fun a => a.kind ≠ .added) = [] := by
    rw [List.filter_eq_nil_iff]; intro a ha; simp [pinList_added u f t ha]
  unfold Record.clock
  rw [addPins_acts, List.filter_append, this, List.append_nil]
theorem caps_addPins : (addPins lam u f t).caps = lam.caps := by
  have : (pinList u f t).filter (fun a => a.kind = .cap) = [] := by
    rw [List.filter_eq_nil_iff]; intro a ha; simp [pinList_added u f t ha]
  unfold Record.caps
  rw [addPins_acts, List.filter_append, this, List.append_nil]
theorem added_addPins (h : lam.added = []) : (addPins lam u f t).added = pinList u f t := by
  have : (pinList u f t).filter (fun a => a.kind = .added) = pinList u f t := by
    rw [List.filter_eq_self]; intro a ha; simp [pinList_added u f t ha]
  unfold Record.added at h ⊢
  rw [addPins_acts, List.filter_append, this, h, List.nil_append]

theorem nAdded_addPins (h : lam.added = []) (T : Tile) :
    nAdded Q (addPins lam u f t) T = (pinsOn u f t Q T).length := by
  unfold nAdded
  rw [onTile_addPins, List.filter_append]
  have h1 : (onTile Q lam T).filter (fun a => a.kind = .added) = [] := by
    rw [List.filter_eq_nil_iff]; intro a ha hk
    have : a ∈ lam.added := List.mem_filter.2 ⟨List.mem_of_mem_filter ha, hk⟩
    rw [h] at this; simp at this
  have h2 : (pinsOn u f t Q T).filter (fun a => a.kind = .added) = pinsOn u f t Q T := by
    rw [List.filter_eq_self]; intro a ha; simp [pinList_added u f t (List.mem_of_mem_filter ha)]
  rw [h1, h2, List.nil_append]

theorem netCount_addPins : netCount Q (addPins lam u f t) = netCount Q lam - ∑ i, (u i).dn := by
  have h : sumDn (pinList u f t) = ∑ i, (u i).dn := by
    simp [sumDn, pinList, List.map_ofFn, Function.comp_def, List.sum_ofFn]
  unfold netCount
  rw [addPins_acts, sumDn_append, h]; simp only [addPins]; ring

theorem netParity_addPins (hpin : ∀ i, pinMove (u i).a (u i).a' = true) :
    netParity Q (addPins lam u f t) = netParity Q lam := by
  have h : ((pinList u f t).map fun a => a.u.dpar).sum = 0 := by
    simp [pinList, List.map_ofFn, Function.comp_def, List.sum_ofFn, fun i => (pin_dn (hpin i)).2]
  unfold netParity
  rw [addPins_acts, List.map_append, List.sum_append, h]; simp [addPins]

/-- bad for the doubled tolerance after adding pins ⟹ bad before -/
theorem bad_addPins (hpin : ∀ i, pinMove (u i).a (u i).a' = true) {h : ℝ} (hh : 0 ≤ h) (T : Tile)
    (hn : ((pinsOn u f t Q T).length : ℝ) ≤ h * T.width Q ^ 2) :
    Bad P (2 * h) Q (addPins lam u f t) T → Bad P h Q lam T := by
  have hw : 0 ≤ h * T.width Q ^ 2 := by positivity
  have e : 2 * h * T.width Q ^ 2 = h * T.width Q ^ 2 + h * T.width Q ^ 2 := by ring
  unfold Bad
  by_cases hf : T.f.temporal = true
  · rw [if_pos hf, if_pos hf]
    simp only [e, flux_addPins]
    have hd := pinsOn_dn (Q := Q) u f t hpin T
    rintro (h1 | h1 | h1)
    · left; simp only [addPins] at h1; linarith
    · right; left
      have := abs_sub (flux P Q lam T) (sumDn (pinsOn u f t Q T) : ℝ)
      linarith
    · right; right; simpa only [addPins] using h1
  · rw [if_neg hf, if_neg hf]
    rintro ⟨θ, h1⟩
    refine ⟨θ, ?_⟩
    rw [onTile_addPins, List.filter_append, List.filter_append, sumDn_append, sumDn_append, e] at h1
    push_cast at h1
    rcases h1 with h1 | h1
    · left
      have a1 := filter_dn (Q := Q) u f t hpin (fun a => decide (a.t < θ)) T
      have a2 := abs_add_le (sumDn ((onTile Q lam T).filter fun a => decide (a.t < θ)) : ℝ)
        (sumDn ((pinsOn u f t Q T).filter fun a => decide (a.t < θ)) : ℝ)
      linarith
    · right
      have a1 := filter_dn (Q := Q) u f t hpin (fun a => decide (θ ≤ a.t)) T
      have a2 := abs_add_le (sumDn ((onTile Q lam T).filter fun a => decide (θ ≤ a.t)) : ℝ)
        (sumDn ((pinsOn u f t Q T).filter fun a => decide (θ ≤ a.t)) : ℝ)
      linarith
end pins
end FH
