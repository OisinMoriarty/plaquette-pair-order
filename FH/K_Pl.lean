/-
FH.K_Pl: **the statement `Core_placement` (l. 3490) is proved as encoded**: so the field `place` of `Asm19` can go. `D₀` depends on `j₀` and on the grain only. No axioms, no `sorry`.
-/
import FH.K_PlA
import FH.DX_All
open Filter Topology
noncomputable section
namespace FH.K
open FH

/-! ## Regions of the tiles of one box -/
/-- first and second coordinate planes of a tile of face `f` -/
def pl1 (Q : Box) (f : Face) (j k : ℕ) : ℝ := match f with
  | .x1lo | .x1hi => xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) j k
  | _ => xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) j k
def pl2 (Q : Box) (f : Face) (j k : ℕ) : ℝ := match f with
  | .tlo | .thi => xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) j k
  | _ => tplane Q j k
theorem region_eq (Q : Box) (T : Tile) : T.region Q = Set.Ico (pl1 Q T.f T.j T.k1) (pl1 Q T.f T.j (T.k1 + 1)) ×ˢ Set.Ico (pl2 Q T.f T.j T.k2) (pl2 Q T.f T.j (T.k2 + 1)) := by
  unfold Tile.region pl1 pl2; cases T.f <;> rfl
theorem tp_lvl (Q : Box) (j e k : ℕ) : tplane Q (j + e) (k * 2 ^ e) = tplane Q j k := by
  unfold tplane; push_cast; rw [pow_add]; field_simp
theorem pl1_lvl (Q : Box) (f : Face) (j e k : ℕ) : pl1 Q f (j + e) (k * 2 ^ e) = pl1 Q f j k := by unfold pl1; cases f <;> simp only [xp_lvl]
theorem pl2_lvl (Q : Box) (f : Face) (j e k : ℕ) : pl2 Q f (j + e) (k * 2 ^ e) = pl2 Q f j k := by unfold pl2; cases f <;> simp only [xp_lvl, tp_lvl]
theorem mono_of_step {p : ℕ → ℝ} {n : ℕ} (h : ∀ k < n, p k ≤ p (k + 1)) : ∀ i j, i ≤ j → j ≤ n → p i ≤ p j := fun i j hij => by
  induction j, hij using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ j hj ih => exact fun hn => (ih (by omega)).trans (h j (by omega))
/-- what is used of the box: spatial planes of the last level are integers with gaps `≥ 8`, the time step is `≥ 8` -/
structure Geo (Q : Box) (J : ℕ) : Prop where
  g1 : ∀ k < 2 ^ J, xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) J k + 8 ≤ xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) J (k + 1)
  g2 : ∀ k < 2 ^ J, xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) J k + 8 ≤ xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) J (k + 1)
  gt : (8 : ℝ) ≤ Q.len / 2 ^ J
variable {Q : Box} {J : ℕ}
theorem tp_step (J k : ℕ) : tplane Q J (k + 1) = tplane Q J k + Q.len / 2 ^ J := by unfold tplane; push_cast; ring
theorem Geo.s1 (G : Geo Q J) (f : Face) : ∀ k < 2 ^ J, pl1 Q f J k + 8 ≤ pl1 Q f J (k + 1) := fun k hk => by
  unfold pl1; cases f <;> simp only
  exacts [by exact_mod_cast G.g2 k hk, by exact_mod_cast G.g2 k hk, by exact_mod_cast G.g1 k hk, by exact_mod_cast G.g1 k hk, by exact_mod_cast G.g1 k hk, by exact_mod_cast G.g1 k hk]
theorem Geo.s2 (G : Geo Q J) (f : Face) : ∀ k < 2 ^ J, pl2 Q f J k + 8 ≤ pl2 Q f J (k + 1) := fun k hk => by
  have t : tplane Q J k + 8 ≤ tplane Q J (k + 1) := by rw [tp_step]; linarith [G.gt]
  unfold pl2; cases f <;> simp only
  exacts [t, t, t, t, by exact_mod_cast G.g2 k hk, by exact_mod_cast G.g2 k hk]
/-- a point of a tile of the last level is in the tile `T` iff `T` is its ancestor -/
theorem Geo.anc (G : Geo Q J) {f : Face} {k1 k2 : ℕ} (h1 : k1 < 2 ^ J) (h2 : k2 < 2 ^ J) {p : ℝ × ℝ} (hp : p ∈ (⟨f, J, k1, k2⟩ : Tile).region Q) {T : Tile} (hf : T.f = f) (hj : T.j ≤ J) (hT : TileIdx T) :
    p ∈ T.region Q ↔ k1 / 2 ^ (J - T.j) = T.k1 ∧ k2 / 2 ^ (J - T.j) = T.k2 := by
  obtain ⟨tf, j, a, b⟩ := T
  simp only at hf hj; subst hf
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [region_eq] at hp ⊢
  simp only [Nat.add_sub_cancel_left]
  obtain ⟨ha, hb⟩ := hT; simp only at ha hb
  have m0 : 0 < 2 ^ e := by positivity
  have m1 := mono_of_step (n := 2 ^ (j + e)) (p := pl1 Q tf (j + e)) fun k hk => by linarith [G.s1 tf k hk]
  have m2 := mono_of_step (n := 2 ^ (j + e)) (p := pl2 Q tf (j + e)) fun k hk => by linarith [G.s2 tf k hk]
  rw [Set.mem_prod, ← pl1_lvl Q tf j e a, ← pl1_lvl Q tf j e (a + 1), ← pl2_lvl Q tf j e b, ← pl2_lvl Q tf j e (b + 1)]
  exact and_congr (node m1 m0 h1 (by rw [pow_add]; exact Nat.mul_le_mul_right _ ha) hp.1) (node m2 m0 h2 (by rw [pow_add]; exact Nat.mul_le_mul_right _ hb) hp.2)
theorem pl_ends (Q : Box) (f : Face) (J : ℕ) : (pl1 Q f J 0 = match f with | .x1lo | .x1hi => (Q.x2 : ℝ) | _ => (Q.x1 : ℝ)) ∧ (pl1 Q f J (2 ^ J) = match f with | .x1lo | .x1hi => (Q.x2 + Q.L2 : ℝ) | _ => (Q.x1 + Q.L1 : ℝ)) ∧
    (pl2 Q f J 0 = match f with | .tlo | .thi => (Q.x2 : ℝ) | _ => Q.t0) ∧ (pl2 Q f J (2 ^ J) = match f with | .tlo | .thi => (Q.x2 + Q.L2 : ℝ) | _ => Q.t1) := by
  have t0 : tplane Q J 0 = Q.t0 := by unfold tplane; simp
  have t1 : tplane Q J (2 ^ J) = Q.t1 := by unfold tplane Box.t1; push_cast; field_simp
  unfold pl1 pl2; cases f <;> simp only [(xp_ends J).1, (xp_ends J).2, t0, t1] <;> push_cast <;> (refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | rfl)

/-! ## The clock list is counted by test 2 -/
theorem clock_le {lam : Record} (wf : WellFormed Q lam) : lam.clock.length ≤ ∑ T ∈ tilesAt J, KP Q lam T := by
  classical
  unfold Record.clock KP onTile
  rw [List.length_map]
  have key : ∀ a ∈ lam.acts, a.kind ≠ .added → ∃ T ∈ tilesAt J, a.f = T.f ∧ a.foot ∈ T.region Q := fun a ha hk => by
    obtain ⟨hs, h1, h2, -, h4⟩ := wf a ha
    have h4 := h4 hk
    unfold Box.sites at hs
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hs
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hs
    have a1' : (Q.x1 : ℝ) ≤ a.u.x.1 := by exact_mod_cast a1
    have a2' : (a.u.x.1 : ℝ) < Q.x1 + Q.L1 := by exact_mod_cast a2
    have a3' : (Q.x2 : ℝ) ≤ a.u.x.2 := by exact_mod_cast a3
    have a4' : (a.u.x.2 : ℝ) < Q.x2 + Q.L2 := by exact_mod_cast a4
    obtain ⟨e1, e2, e3, e4⟩ := pl_ends Q a.f J
    have r : (pl1 Q a.f J 0 ≤ a.foot.1 ∧ a.foot.1 < pl1 Q a.f J (2 ^ J)) ∧ pl2 Q a.f J 0 ≤ a.foot.2 ∧ a.foot.2 < pl2 Q a.f J (2 ^ J) := by
      rw [e1, e2, e3, e4]
      revert h4
      cases a.f <;> simp only <;> intro h4
      · rw [h4.1]; exact ⟨⟨a3', a4'⟩, h1.le, h2⟩
      · rw [h4.1]; exact ⟨⟨a3', a4'⟩, h1.le, h2⟩
      · rw [h4.1]; exact ⟨⟨a1', a2'⟩, h1.le, h2⟩
      · rw [h4.1]; exact ⟨⟨a1', a2'⟩, h1.le, h2⟩
      · rw [h4]; exact ⟨⟨a1', a2'⟩, a3', a4'⟩
      · rw [h4]; exact ⟨⟨a1', a2'⟩, a3', a4'⟩
    obtain ⟨k1, l1, c1⟩ := cover _ r.1.1 r.1.2
    obtain ⟨k2, l2, c2⟩ := cover _ r.2.1 r.2.2
    exact ⟨⟨a.f, J, k1, k2⟩, mem_tilesAt_D.2 ⟨rfl, l1, l2⟩, rfl, by rw [region_eq]; exact ⟨c1, c2⟩⟩
  revert key
  generalize lam.acts = L
  induction L with
  | nil => intro _; simp
  | cons a L ih =>
    intro key
    have IH := ih fun b hb => key b (List.mem_cons_of_mem _ hb)
    by_cases hk : a.kind ≠ .added
    · obtain ⟨T, hT, h⟩ := key a List.mem_cons_self hk
      rw [List.filter_cons_of_pos (by simpa using hk), List.length_cons]
      have le : ∀ T' ∈ tilesAt J, (List.filter (fun a => decide (a.f = T'.f ∧ a.foot ∈ T'.region Q)) L).length + (if T' = T then 1 else 0) ≤ (List.filter (fun a => decide (a.f = T'.f ∧ a.foot ∈ T'.region Q)) (a :: L)).length := fun T' _ => by
        by_cases e : T' = T
        · subst e; rw [List.filter_cons_of_pos (by simpa using h)]; simp
        · rw [if_neg e, add_zero, List.filter_cons]; split_ifs <;> simp
      refine le_trans ?_ (Finset.sum_le_sum le)
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (tilesAt J) T, if_pos hT]; omega
    · rw [List.filter_cons_of_neg (by simpa using hk)]
      refine IH.trans (Finset.sum_le_sum fun T' _ => ?_)
      rw [List.filter_cons]; split_ifs <;> simp

/-! ## Site and time window over a tile of the last level -/
def st (Q : Box) (J : ℕ) (f : Face) (k1 k2 : ℕ) : Site := match f with
  | .x1lo => (Q.x1, xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) J k1) | .x1hi => (Q.x1 + Q.L1 - 1, xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) J k1)
  | .x2lo => (xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) J k1, Q.x2) | .x2hi => (xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) J k1, Q.x2 + Q.L2 - 1)
  | _ => (xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) J k1, xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) J k2)
def win (Q : Box) (J : ℕ) (f : Face) (k2 : ℕ) : ℝ := match f with | .tlo => Q.t0 | .thi => Q.t1 - 4 | _ => tplane Q J k2
theorem imono {p : ℕ → ℤ} {n : ℕ} (h : ∀ k < n, p k + 8 ≤ p (k + 1)) : ∀ i j, i ≤ j → j ≤ n → p i ≤ p j := fun i j hij => by
  induction j, hij using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ j hj ih => exact fun hn => (ih (by omega)).trans (by have := h j (by omega); omega)
theorem st_ok (G : Geo Q J) (f : Face) {k1 k2 : ℕ} (h1 : k1 < 2 ^ J) (h2 : k2 < 2 ^ J) : st Q J f k1 k2 ∈ Q.sites ∧ ∀ t, win Q J f k2 < t → t < win Q J f k2 + 4 →
    faceFoot f (st Q J f k1 k2) t ∈ (⟨f, J, k1, k2⟩ : Tile).region Q ∧ (0 ≤ faceDepth Q f (st Q J f k1 k2) t ∧ faceDepth Q f (st Q J f k1 k2) t ≤ 4) ∧ Q.t0 < t ∧ t < Q.t1 := by
  have a : ∀ k < 2 ^ J, Q.x1 ≤ xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) J k ∧ xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) J k + 8 ≤ Q.x1 + Q.L1 := fun k hk => by
    have x := imono G.g1 0 k (Nat.zero_le _) hk.le; have y := imono G.g1 (k + 1) (2 ^ J) hk le_rfl; have z := G.g1 k hk
    rw [(xp_ends J).1] at x; rw [(xp_ends J).2] at y; exact ⟨x, z.trans y⟩
  have b : ∀ k < 2 ^ J, Q.x2 ≤ xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) J k ∧ xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) J k + 8 ≤ Q.x2 + Q.L2 := fun k hk => by
    have x := imono G.g2 0 k (Nat.zero_le _) hk.le; have y := imono G.g2 (k + 1) (2 ^ J) hk le_rfl; have z := G.g2 k hk
    rw [(xp_ends J).1] at x; rw [(xp_ends J).2] at y; exact ⟨x, z.trans y⟩
  have tl : Q.t0 + 8 ≤ Q.t1 := by
    have : Q.len / 2 ^ J ≤ Q.len := div_le_self Q.hlen.le (one_le_pow₀ (by norm_num))
    unfold Box.t1; linarith [G.gt]
  have tw : Q.t0 ≤ tplane Q J k2 ∧ tplane Q J k2 + 8 ≤ Q.t1 := by
    have m := mono_of_step (n := 2 ^ J) (p := tplane Q J) fun k _ => by rw [tp_step]; linarith [G.gt]
    have x := m 0 k2 (Nat.zero_le _) h2.le; have y := m (k2 + 1) (2 ^ J) h2 le_rfl
    have t0 : tplane Q J 0 = Q.t0 := by unfold tplane; simp
    have t1 : tplane Q J (2 ^ J) = Q.t1 := by unfold tplane Box.t1; push_cast; field_simp
    rw [t0] at x; rw [t1, tp_step] at y; exact ⟨x, by linarith [G.gt]⟩
  have a0 := a 0 (by positivity); have b0 := b 0 (by positivity)
  have s1 := G.s1 f k1 h1; have s2 := G.s2 f k2 h2
  have a1 := a k1 h1; have b1 := b k1 h1; have b2 := b k2 h2
  constructor
  · unfold Box.sites; rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
    unfold st; cases f <;> simp only <;> omega
  · intro t t1 t2
    rw [region_eq]
    unfold win at t1 t2; unfold st faceFoot faceDepth
    unfold pl1 at s1 ⊢; unfold pl2 at s2 ⊢
    have ts := tp_step (Q := Q) J k2
    cases f <;> simp only [Set.mem_prod, Set.mem_Ico] at * <;> push_cast <;> (refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)

/-! ## Shares -/
/-- the leaf with number `r` under the tile `A` is under `T` -/
def Und (J j₀ : ℕ) (T A : Tile) (r : ℕ) : Prop := A.f = T.f ∧ (A.k1 * 2 ^ (J - j₀) + dX (J - j₀) r) / 2 ^ (J - T.j) = T.k1 ∧ (A.k2 * 2 ^ (J - j₀) + dY (J - j₀) r) / 2 ^ (J - T.j) = T.k2
open Classical in
theorem shares {j₀ : ℕ} (hJ : j₀ ≤ J) {T : Tile} (hj : T.j ≤ J) (hT : TileIdx T) (n : Tile → ℕ) (w : Tile → ℝ) (hw : ∀ A, |w A| ≤ 1) :
    |(∑ A ∈ tilesAt j₀, ∑ r ∈ Finset.range (n A), if Und J j₀ T A r then w A else 0) - dyad j₀ (fun A => w A * n A) T| ≤ 1 := by
  unfold dyad
  split_ifs with h
  · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le h
    have e0 : T.j - j₀ = i := by omega
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hj
    have e1 : J - T.j = e := by omega
    have e2 : J - j₀ = i + e := by omega
    set A₀ : Tile := ⟨T.f, j₀, T.k1 / 2 ^ i, T.k2 / 2 ^ i⟩ with hA₀
    have mA : A₀ ∈ tilesAt j₀ := by have := anc_mem hT h; rwa [e0] at this
    have pe : 0 < 2 ^ e := by positivity
    have pi : 0 < 2 ^ i := by positivity
    have und : ∀ A ∈ tilesAt j₀, ∀ r, Und J j₀ T A r ↔ A = A₀ ∧ (dX i r = T.k1 % 2 ^ i ∧ dY i r = T.k2 % 2 ^ i) := fun A hA r => by
      obtain ⟨af, aj, a1, a2⟩ := A
      have aj' := (mem_tilesAt_D.1 hA).1
      simp only at aj'; subst aj'
      unfold Und; rw [e1, e2, hA₀]; simp only [Tile.mk.injEq, true_and]
      have q : ∀ a x k : ℕ, x / 2 ^ e < 2 ^ i → ((a * 2 ^ (i + e) + x) / 2 ^ e = k ↔ a = k / 2 ^ i ∧ x / 2 ^ e = k % 2 ^ i) := fun a x k hx => by
        rw [pow_add, ← mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ pe]
        constructor
        · intro h
          rw [← h]
          exact ⟨by rw [Nat.add_mul_div_right _ _ pi, Nat.div_eq_of_lt hx, zero_add], by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]⟩
        · rintro ⟨h1, h2⟩
          rw [h1, h2, mul_comm]; exact Nat.mod_add_div _ _
      rw [q a1 _ _ (by rw [dX_anc]; exact dX_lt i r), q a2 _ _ (by rw [dY_anc]; exact dY_lt i r), dX_anc, dY_anc]
      tauto
    have ev : (∑ A ∈ tilesAt j₀, ∑ r ∈ Finset.range (n A), if Und J j₀ T A r then w A else 0) = w A₀ * (((Finset.range (n A₀)).filter fun r => dX i r = T.k1 % 2 ^ i ∧ dY i r = T.k2 % 2 ^ i).card : ℝ) := by
      rw [Finset.sum_eq_single_of_mem A₀ mA]
      · rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [und A₀ mA r, true_and]; split_ifs <;> simp
      · intro A hA hne
        exact Finset.sum_eq_zero fun r _ => if_neg fun h => hne ((und A hA r).1 h).1
    rw [ev, e0]
    show |w A₀ * _ - w A₀ * (n A₀ : ℝ) / 4 ^ i| ≤ 1
    rw [mul_div_assoc, ← mul_sub, abs_mul]
    exact mul_le_one₀ (hw _) (abs_nonneg _) (share i _ _ _ (Nat.mod_lt _ pi) (Nat.mod_lt _ pi))
  · push_neg at h
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_lt h
    have e1 : J - T.j = (J - j₀) + (j₀ - T.j) := by omega
    have und : ∀ A ∈ tilesAt j₀, ∀ r, Und J j₀ T A r ↔ A.f = T.f ∧ A.k1 / 2 ^ (j₀ - T.j) = T.k1 ∧ A.k2 / 2 ^ (j₀ - T.j) = T.k2 := fun A hA r => by
      unfold Und
      have q : ∀ a x : ℕ, x < 2 ^ (J - j₀) → (a * 2 ^ (J - j₀) + x) / 2 ^ (J - T.j) = a / 2 ^ (j₀ - T.j) := fun a x hx => by
        rw [e1, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add]
      rw [q _ _ (dX_lt _ _), q _ _ (dY_lt _ _)]
    have ev : (∑ A ∈ tilesAt j₀, ∑ r ∈ Finset.range (n A), if Und J j₀ T A r then w A else 0) = ∑ A ∈ (tilesAt j₀).filter (fun A => A.f = T.f ∧ A.k1 / 2 ^ (j₀ - T.j) = T.k1 ∧ A.k2 / 2 ^ (j₀ - T.j) = T.k2), w A * n A := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun A hA => ?_
      simp only [und A hA]
      split_ifs
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      · simp
    rw [ev]; simp

/-! ## The list of pins -/
theorem filt_sum {α : Type*} (l : List α) (p : α → Bool) (g : α → ℝ) : ((l.filter p).map g).sum = (l.map fun a => if p a then g a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]
open Classical in
theorem pins_sum {N : ℕ} (u : Fin N → Unit1) (f : Fin N → Face) (t : Fin N → ℝ) (Q : Box) (T : Tile) (g : Action → ℝ) :
    ((pinsOn u f t Q T).map g).sum = ∑ i, if f i = T.f ∧ faceFoot (f i) (u i).x (t i) ∈ T.region Q then g ⟨t i, u i, f i, faceFoot (f i) (u i).x (t i), .added⟩ else 0 := by
  unfold pinsOn pinList
  rw [filt_sum, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun i _ => by simp only [Function.comp, decide_eq_true_eq]

theorem small_num {s l x z : ℝ} (s10 : 10 ≤ s) (l0 : 0 ≤ l) (ll : l ≤ (s ^ 4)⁻¹) (hx : x ≤ s ^ 3 + (s + 1)) (hz : z ≤ 6 * s ^ 2) : 6 * l * (x + z + 2) < 4 := by
  have s0 : 0 < s := by linarith
  have p2 : 10 * s ^ 2 ≤ s ^ 3 := by nlinarith [sq_nonneg s]
  have p1 : 10 * s ≤ s ^ 2 := by nlinarith
  have c5 : x + z + 2 ≤ 2 * s ^ 3 := by linarith
  have c6 : 6 * l * (x + z + 2) ≤ 6 * l * (2 * s ^ 3) := mul_le_mul_of_nonneg_left c5 (by positivity)
  have c6' : 6 * l * (2 * s ^ 3) ≤ 6 * (s ^ 4)⁻¹ * (2 * s ^ 3) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have c7 : 6 * (s ^ 4)⁻¹ * (2 * s ^ 3) = 12 / s := by field_simp; ring
  have c8 : 12 / s < 4 := by rw [div_lt_iff₀ s0]; linarith
  linarith

set_option maxHeartbeats 1000000 in
/-- **the placement of the pins** -/
theorem placement (P₀ : Params) (c : DConst) : Core_placement P₀ c := by
  classical
  intro j₀
  refine ⟨(P₀.B : ℝ) * 2 ^ (j₀ + 1) + 10, fun S hS Q lam hQ hD wf t2 n sg hsg hn => ?_⟩
  set B := S.P.B with hB
  have eB : B = P₀.B := hS.same.B
  rw [← eB] at hD
  obtain ⟨i₀, hi₀⟩ := hS.d1.Bdy
  have B256 : (256 : ℝ) ≤ B := by
    have : B = 256 * 2 ^ i₀ := hi₀
    rw [this]; push_cast; have : (1 : ℝ) ≤ 2 ^ i₀ := one_le_pow₀ (by norm_num)
    linarith
  have B0 : 0 < B := by have : (0 : ℝ) < B := by linarith
                        exact_mod_cast this
  have p2 : (1 : ℝ) ≤ 2 ^ (j₀ + 1) := one_le_pow₀ (by norm_num)
  have sB : (B : ℝ) ≤ Q.s := by nlinarith
  have s10 : (10 : ℝ) ≤ Q.s := by linarith
  have s0 : (0 : ℝ) < Q.s := by linarith
  set J := lastLevel B Q.s with hJd
  have J1 : (2 : ℝ) ^ J ≤ Q.s / B := two_pow_lastLevel_le B0 sB
  have J2 : Q.s / B < 2 * (2 : ℝ) ^ J := lt_two_pow_lastLevel
  have Bp : (0 : ℝ) < B := by linarith
  have hJ : j₀ ≤ J := by
    have : (2 : ℝ) ^ (j₀ + 1) ≤ Q.s / B := by rw [le_div_iff₀ Bp]; linarith
    have : (2 : ℝ) ^ (j₀ + 1) < 2 ^ (J + 1) := by rw [pow_succ 2 J]; linarith
    have := (pow_lt_pow_iff_right₀ (show (1 : ℝ) < 2 by norm_num)).1 this
    omega
  -- geometry
  obtain ⟨⟨l1, l2, l3, l4⟩, eL, dL, eT⟩ := hQ
  have JB : (B : ℝ) * 2 ^ J ≤ Q.s := by rw [le_div_iff₀ Bp] at J1; linarith
  have Lb : ∀ L : ℕ, b₀ ∣ L → |(L : ℝ) - Q.s| ≤ b₀ / 2 → (B : ℤ) * 2 ^ J ≤ L := fun L hL hd => by
    obtain ⟨q, rfl⟩ := hL
    have h := (abs_le.1 hd).1
    have e : (B : ℝ) * 2 ^ J = 256 * ((2 ^ i₀ * 2 ^ J : ℕ) : ℝ) := by rw [show B = 256 * 2 ^ i₀ from hi₀]; push_cast; ring
    rw [e] at JB
    have b : ((b₀ : ℕ) : ℝ) = 256 := by norm_num [b₀]
    push_cast at h; rw [b] at h
    have : ((2 ^ i₀ * 2 ^ J : ℕ) : ℝ) < q + 1 := by linarith
    have : 2 ^ i₀ * 2 ^ J < q + 1 := by exact_mod_cast this
    have : 2 ^ i₀ * 2 ^ J ≤ q := by omega
    have : B * 2 ^ J ≤ b₀ * q := by rw [show B = b₀ * 2 ^ i₀ from hi₀, mul_assoc]; exact Nat.mul_le_mul_left _ this
    exact_mod_cast this
  have dB : (b₀ : ℤ) ∣ (B : ℤ) := by exact_mod_cast (⟨2 ^ i₀, hi₀⟩ : b₀ ∣ B)
  have B8 : (8 : ℤ) ≤ B := by have : (8 : ℝ) ≤ B := by linarith
                              exact_mod_cast this
  have G : Geo Q J := by
    refine ⟨fun k hk => ?_, fun k hk => ?_, ?_⟩
    · have := (xp_gap (up := Q.ph.up1) l1 (hi := Q.x1 + Q.L1) (by rw [show Q.x1 + Q.L1 - Q.ph.o.1 = (Q.x1 - Q.ph.o.1) + (Q.L1 : ℤ) by ring]; exact dvd_add l1 (by exact_mod_cast l3)) dB J (by rw [add_sub_cancel_left]; exact Lb _ l3 dL) k).2 hk
      linarith
    · have := (xp_gap (up := Q.ph.up2) l2 (hi := Q.x2 + Q.L2) (by rw [show Q.x2 + Q.L2 - Q.ph.o.2 = (Q.x2 - Q.ph.o.2) + (Q.L2 : ℤ) by ring]; exact dvd_add l2 (by exact_mod_cast l4)) dB J (by rw [add_sub_cancel_left]; exact Lb _ l4 (eL ▸ dL)) k).2 hk
      linarith
    · rw [eT, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ J)]; nlinarith [show (0 : ℝ) < 2 ^ J by positivity]
  -- the index set of the pins
  let I := Σ A : {A // A ∈ tilesAt j₀}, Fin (n A.1)
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let k1 : I → ℕ := fun x => x.1.1.k1 * 2 ^ (J - j₀) + dX (J - j₀) x.2
  let k2 : I → ℕ := fun x => x.1.1.k2 * 2 ^ (J - j₀) + dY (J - j₀) x.2
  have pJ : 2 ^ J = 2 ^ j₀ * 2 ^ (J - j₀) := by rw [← pow_add]; congr 1; omega
  have lt : ∀ a x : ℕ, a < 2 ^ j₀ → x < 2 ^ (J - j₀) → a * 2 ^ (J - j₀) + x < 2 ^ J := fun a x ha hx => by
    rw [pJ]; calc _ < a * 2 ^ (J - j₀) + 2 ^ (J - j₀) := by omega
      _ = (a + 1) * 2 ^ (J - j₀) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ha
  have h1 : ∀ x, k1 x < 2 ^ J := fun x => lt _ _ (mem_tilesAt_D.1 x.1.2).2.1 (dX_lt _ _)
  have h2 : ∀ x, k2 x < 2 ^ J := fun x => lt _ _ (mem_tilesAt_D.1 x.1.2).2.2 (dY_lt _ _)
  let let1 : ℤ → Letter × Letter := fun z => if z = 1 then (.e, .c) else (.c, .e)
  let u : Fin (Fintype.card I) → Unit1 := fun i => ⟨st Q J (e i).1.1.f (k1 (e i)) (k2 (e i)), (let1 (sg (e i).1.1)).1, (let1 (sg (e i).1.1)).2⟩
  let f : Fin (Fintype.card I) → Face := fun i => (e i).1.1.f
  have dn : ∀ i, (u i).dn = sg (e i).1.1 := fun i => by
    rcases hsg (e i).1.1 with h | h <;> simp [u, let1, h, Unit1.dn, Letter.n]
  have pm : ∀ i, pinMove (u i).a (u i).a' = true := fun i => by
    rcases hsg (e i).1.1 with h | h <;> simp only [u, let1, h] <;> rfl
  have cardI : Fintype.card I = ∑ A ∈ tilesAt j₀, n A := by
    simp only [I, Fintype.card_sigma, Fintype.card_fin]; exact Finset.sum_coe_sort (tilesAt j₀) n
  -- sums over the pins
  have reidx : ∀ g : Tile → ℕ → ℝ, ∑ i, g (e i).1.1 (e i).2 = ∑ A ∈ tilesAt j₀, ∑ r ∈ Finset.range (n A), g A r := fun g => by
    rw [Equiv.sum_comp e fun x : I => g x.1.1 x.2, Fintype.sum_sigma, ← Finset.sum_coe_sort (tilesAt j₀) fun A => ∑ r ∈ Finset.range (n A), g A r]
    exact Finset.sum_congr rfl fun (A : {A // A ∈ tilesAt j₀}) _ => (Finset.sum_range fun r => g A.1 r).symm
  -- the number of forbidden times
  let F : Finset ℝ := lam.clock.toFinset ∪ (Finset.range (2 ^ J + 1)).image (tplane Q J)
  set l := Q.s ^ (-c.Csep) with hl
  have l0 : 0 < l := Real.rpow_pos_of_pos s0 _
  have small : 6 * l * (F.card + (Fintype.card I : ℕ) + 2) < 4 := by
    have ll : l ≤ (Q.s ^ 4)⁻¹ := by
      rw [hl, ← Real.rpow_natCast, ← Real.rpow_neg s0.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by have := hS.d1.sep; push_cast; linarith)
    have Js : (2 : ℝ) ^ J ≤ Q.s := J1.trans (div_le_self s0.le (by linarith))
    have c1 : ((lam.clock.toFinset).card : ℝ) ≤ Q.s ^ 3 := by
      have a := (List.toFinset_card_le lam.clock).trans (clock_le (J := J) wf)
      have b : ((∑ T ∈ tilesAt J, KP Q lam T : ℕ) : ℝ) ≤ 1 * Q.s ^ (2 + 3 * S.P.σ) := t2
      have x := hS.exp
      have g : Q.s ^ (2 + 3 * S.P.σ) ≤ Q.s ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by have := x.d17b; have := x.σpos; have := x.θpos; linarith)
      have r : Q.s ^ (3 : ℝ) = Q.s ^ 3 := by exact_mod_cast Real.rpow_natCast Q.s 3
      have a' : ((lam.clock.toFinset).card : ℝ) ≤ ((∑ T ∈ tilesAt J, KP Q lam T : ℕ) : ℝ) := by exact_mod_cast a
      exact a'.trans (b.trans (by rw [one_mul]; exact g.trans r.le))
    have c2 : (((Finset.range (2 ^ J + 1)).image (tplane Q J)).card : ℝ) ≤ Q.s + 1 := by
      have a := Finset.card_image_le (s := Finset.range (2 ^ J + 1)) (f := tplane Q J)
      rw [Finset.card_range] at a
      have a' : (((Finset.range (2 ^ J + 1)).image (tplane Q J)).card : ℝ) ≤ 2 ^ J + 1 := by exact_mod_cast a
      linarith
    have c3 : (F.card : ℝ) ≤ Q.s ^ 3 + (Q.s + 1) := by
      have a : (F.card : ℝ) ≤ (lam.clock.toFinset).card + ((Finset.range (2 ^ J + 1)).image (tplane Q J)).card := by exact_mod_cast Finset.card_union_le _ _
      linarith
    have c4 : ((Fintype.card I : ℕ) : ℝ) ≤ 6 * Q.s ^ 2 := by
      rw [cardI]; push_cast
      have a : ∑ A ∈ tilesAt j₀, (n A : ℝ) ≤ (tilesAt j₀).card * 4 ^ (J - j₀) := by rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ hn
      have b := mul_le_mul_of_nonneg_right (card_tilesAt j₀) (show (0 : ℝ) ≤ 4 ^ (J - j₀) by positivity)
      have d : (4 : ℝ) ^ j₀ * 4 ^ (J - j₀) = (2 ^ J) ^ 2 := by rw [← pow_add, show j₀ + (J - j₀) = J by omega, ← pow_mul, mul_comm J 2, pow_mul]; norm_num
      have g : ((2 : ℝ) ^ J) ^ 2 ≤ Q.s ^ 2 := pow_le_pow_left₀ (by positivity) Js 2
      rw [mul_assoc, d] at b; linarith
    exact small_num s10 l0.le ll c3 c4 
  obtain ⟨s, hs1, hs2⟩ := slots F l0 _ (fun i => win Q J (f i) (k2 (e i))) small
  have inw : ∀ i, ∀ t ∈ Set.Icc (s i) (s i + l), win Q J (f i) (k2 (e i)) < t ∧ t < win Q J (f i) (k2 (e i)) + 4 := fun i t ht => ⟨(hs1 i).1.trans_le ht.1, ht.2.trans_lt (hs1 i).2.1⟩
  have ok := fun i => st_ok G (f i) (h1 (e i)) (h2 (e i))
  have far : ∀ i, ∀ t ∈ Set.Icc (s i) (s i + l), ∀ r ∈ F, l ≤ |t - r| := fun i t ht r hr => by
    have a := (hs1 i).2.2 r hr
    have b : |s i - r| ≤ |t - r| + |s i - t| := by rw [add_comm]; exact abs_sub_le _ _ _
    have d : |s i - t| ≤ l := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
    linarith
  refine ⟨Fintype.card I, u, f, s, ⟨pm, fun i => (ok i).1, fun i => ?_, fun i t ht => ((ok i).2 t (inw i t ht).1 (inw i t ht).2).2.1, fun i j hij => ?_, fun i t ht r hr => ?_, fun i t ht k hk => ?_⟩, cardI, ?_, ?_⟩
  · have a := (ok i).2 (s i) (hs1 i).1 (by linarith [(hs1 i).2.1])
    have b := (ok i).2 (s i + l) (by linarith [(hs1 i).1]) (hs1 i).2.1
    exact ⟨a.2.2.1, b.2.2.2⟩
  · linarith [hs2 i j hij]
  · exact far i t ht r (Finset.mem_union_left _ (List.mem_toFinset.2 hr))
  · exact far i t ht _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le hk))))
  · simp only [dn]
    have := reidx fun A _ => (sg A : ℝ)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    have h : ((∑ i, sg (e i).1.1 : ℤ) : ℝ) = ((∑ A ∈ tilesAt j₀, sg A * n A : ℤ) : ℝ) := by push_cast; rw [this]; exact Finset.sum_congr rfl fun A _ => mul_comm _ _
    exact_mod_cast h
  · intro t ht T hT
    obtain ⟨tj, tm⟩ := mem_allTiles hT
    have tx : TileIdx T := (mem_tilesAt_D.1 tm).2
    have cond : ∀ i, (f i = T.f ∧ faceFoot (f i) (u i).x (t i) ∈ T.region Q) ↔ Und J j₀ T (e i).1.1 (e i).2 := fun i => by
      have m := ((ok i).2 (t i) (inw i _ (ht i)).1 (inw i _ (ht i)).2).1
      unfold Und
      refine and_congr_right fun hf => ?_
      exact G.anc (h1 (e i)) (h2 (e i)) m hf.symm tj tx
    have len : ((pinsOn u f t Q T).length : ℝ) = ((pinsOn u f t Q T).map fun _ => (1 : ℝ)).sum := by simp
    have sdn : (sumDn (pinsOn u f t Q T) : ℝ) = ((pinsOn u f t Q T).map fun a => (a.u.dn : ℝ)).sum := by
      unfold sumDn; generalize pinsOn u f t Q T = L
      induction L with
      | nil => simp
      | cons a L ih => simp only [List.map_cons, List.sum_cons]; rw [Int.cast_add, ih]
    rw [len, sdn, pins_sum, pins_sum]
    simp only [cond, dn]
    rw [reidx fun A r => if Und J j₀ T A r then (1 : ℝ) else 0, reidx fun A r => if Und J j₀ T A r then (sg A : ℝ) else 0]
    have a := shares hJ tj tx n (fun _ => 1) (fun _ => by simp)
    have b := shares hJ tj tx n (fun A => (sg A : ℝ)) (fun A => by rcases hsg A with h | h <;> simp [h])
    simp only [one_mul] at a
    refine ⟨a, ?_⟩
    push_cast; exact b
/-- the type of the field `place` of `Asm19` -/
example (P₀ : Params) (c : DConst) : ∀ k, KOk P₀ c k → Core_placement P₀ (c.kk k) := fun _ _ => placement _ _
#print axioms placement
end FH.K
