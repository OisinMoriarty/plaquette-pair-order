/-
FH.QF_Out: the six faces of a near-cube `Q` with regular data as items (`RI`), with the planes of its last level near their ideal places. No axioms, no `sorry`.
-/
import FH.QF_Reg
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin
open Classical in
/-- half-actions on a face -/
def itA (l : List Action) (f : Face) : Finset (Fin l.length) := Finset.univ.filter fun n => (l.get n).f = f
def p1 (l : List Action) (n : Fin l.length) : ℝ := (l.get n).foot.1
def p2 (l : List Action) (n : Fin l.length) : ℝ := (l.get n).foot.2
def wA (l : List Action) (n : Fin l.length) : ℝ := -((l.get n).u.dn : ℝ)
def wS (P : Params) (f : Face) (w : Word) (x : Site) : ℝ := (if f = .thi then 1 else -1) * (((w x).n : ℝ) - P.ν)
def wf (f : Face) (lam : Record) : Word := if f = .tlo then lam.wlo else lam.whi
theorem fl_lat (P : Params) (B : Box) (R : Record) {f : Face} (h : f.temporal = false) (j a b : ℕ) :
    flux P B R ⟨f, j, a, b⟩ = ∑ n ∈ rc (itA R.acts f) (p1 R.acts) (p2 R.acts) (pl1 B f j a) (pl1 B f j (a + 1)) (pl2 B f j b) (pl2 B f j (b + 1)), wA R.acts n := by
  classical
  rw [flux_lat P B R (T := ⟨f, j, a, b⟩) h]
  unfold sumDn onTile
  rw [lsum]; push_cast; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext n; simp only [rc, itA, p1, p2, Finset.mem_filter, Finset.mem_univ, true_and, region_eq, Set.mem_prod, Set.mem_Ico]
theorem kp_lat (B : Box) (R : Record) (f : Face) (j a b : ℕ) :
    KP B R ⟨f, j, a, b⟩ = (rc (itA R.acts f) (p1 R.acts) (p2 R.acts) (pl1 B f j a) (pl1 B f j (a + 1)) (pl2 B f j b) (pl2 B f j (b + 1))).card := by
  classical
  have := lsum R.acts (fun a' => a'.f = f ∧ a'.foot ∈ (⟨f, j, a, b⟩ : Tile).region B) fun _ => (1 : ℕ)
  unfold KP onTile
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, Finset.sum_const] at this
  rw [this]; congr 1
  ext n; simp only [rc, itA, p1, p2, Finset.mem_filter, Finset.mem_univ, true_and, region_eq, Set.mem_prod, Set.mem_Ico]
theorem site_rc (B : Box) (f : Face) (j a b : ℕ) : (⟨f, j, a, b⟩ : Tile).sites B = rc B.sites (fun x => (x.1 : ℝ)) (fun x => (x.2 : ℝ)) (pl1 B f j a) (pl1 B f j (a + 1)) (pl2 B f j b) (pl2 B f j (b + 1)) := by
  classical
  ext x; simp only [Tile.sites, rc, Finset.mem_filter, region_eq, Set.mem_prod, Set.mem_Ico]
theorem fl_tem (P : Params) (B : Box) (R : Record) {f : Face} (h : f.temporal = true) (hl : ∀ a ∈ R.acts, a.f.temporal = false) (j a b : ℕ) :
    flux P B R ⟨f, j, a, b⟩ = ∑ x ∈ rc B.sites (fun x => (x.1 : ℝ)) (fun x => (x.2 : ℝ)) (pl1 B f j a) (pl1 B f j (a + 1)) (pl2 B f j b) (pl2 B f j (b + 1)), wS P f (wf f R) x := by
  classical
  have z : onTile B R ⟨f, j, a, b⟩ = [] := List.filter_eq_nil_iff.2 fun a' ha' => by
    simp only [decide_eq_true_eq]; intro h'; have := hl a' ha'; rw [h'.1] at this; exact absurd (h.symm.trans this) (by simp)
  rw [← site_rc]
  unfold flux wS
  rw [z, ← Finset.mul_sum, Finset.sum_sub_distrib]
  cases f <;> simp [Face.temporal] at h <;> simp [wf, NP, count, sumDn, mul_comm]
/-! ### the planes -/
theorem xp_ideal (o : ℤ) (up : Bool) (lo : ℤ) (L : ℕ) (h1 : (b₀ : ℤ) ∣ lo - o) (h2 : b₀ ∣ L) (j k : ℕ) (hk : k ≤ 2 ^ j) : |(xplane o up lo (lo + L) j k : ℝ) - (lo + k * ((L : ℝ) / 2 ^ j))| ≤ 128 * j := by
  obtain ⟨α, hα⟩ := h1
  obtain ⟨W, hW⟩ := h2
  have hb : ((b₀ : ℕ) : ℤ) = 256 := rfl
  have e1 : lo = o + 256 * α := by rw [hb] at hα; omega
  have e2 : lo + L = o + 256 * (α + W) := by rw [hW]; push_cast; rw [hb]; omega
  have e3 : (L : ℝ) = 256 * W := by rw [hW]; push_cast; norm_num [b₀]
  have H := plane_ideal (up := up) (α := α) (β := α + W) j k hk
  rw [e2, e1, xplane_eq, e3]
  have H' : (2 * |2 ^ j * (gplane up α (α + W) j k : ℝ) - (2 ^ j * α + k * W)| : ℝ) ≤ j * 2 ^ j := by
    have := (Int.cast_le (R := ℝ)).2 H; push_cast at this; convert this using 5; ring
  have hp : (0:ℝ) < 2 ^ j := by positivity
  have e : ((o + 256 * gplane up α (α + W) j k : ℤ) : ℝ) - (((o + 256 * α : ℤ) : ℝ) + k * (256 * W / 2 ^ j)) = 256 / 2 ^ j * (2 ^ j * (gplane up α (α + W) j k : ℝ) - (2 ^ j * α + k * W)) := by push_cast; field_simp; ring
  rw [e, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ hp]
  linarith
/-- sizes of a near-cube -/
structure NQ (Q : Box) (κ : ℝ) (J : ℕ) (r : ℝ) : Prop where
  lat : Q.OnLattice
  L1 : |(Q.L1 : ℝ) - Q.s| ≤ κ
  L2 : |(Q.L2 : ℝ) - Q.s| ≤ κ
  len : |Q.len - Q.s| ≤ κ
  kJ : κ ≤ 2 ^ J
  er : r = Q.s / 2 ^ J
  r8 : 8192 ≤ r
variable {Q : Box} {κ r : ℝ} {J : ℕ} {P : Params} {Pal : Palette} {lam : Record}
theorem NQ.k0 (h : NQ Q κ J r) : 0 ≤ κ := (abs_nonneg _).trans h.L1
/-- one spatial direction -/
theorem dirX (o : ℤ) (up : Bool) (lo : ℤ) (L : ℕ) (h1 : (b₀ : ℤ) ∣ lo - o) (h2 : b₀ ∣ L) {s κ r : ℝ} {J : ℕ} (hs : |(L : ℝ) - s| ≤ κ) (kJ : κ ≤ 2 ^ J) (er : r = s / 2 ^ J) (r8 : 8192 ≤ r) :
    Gr (fun k => (xplane o up lo (lo + L) J k : ℝ)) (2 ^ J) (r - 257) ∧ (∀ k < 2 ^ J, |((xplane o up lo (lo + L) J (k + 1) : ℝ) - xplane o up lo (lo + L) J k) - r| ≤ 257) ∧ ∀ b ≤ 2 ^ J, |(xplane o up lo (lo + L) J b : ℝ) - ((xplane o up lo (lo + L) J 0 : ℝ) + b * r)| ≤ 128 * J + κ := by
  have hp : (0:ℝ) < 2 ^ J := by positivity
  have w : ∀ k < 2 ^ J, |((xplane o up lo (lo + L) J (k + 1) : ℝ) - xplane o up lo (lo + L) J k) - r| ≤ 257 := fun k hk => by
    have := tile_width o up lo L h1 h2 s κ hs J k hk
    push_cast at this; rw [er]
    have q : κ / 2 ^ J ≤ 1 := by rw [div_le_one hp]; exact kJ
    exact this.le.trans (by linarith)
  refine ⟨⟨by linarith, fun k hk => by have := abs_le.1 (w k hk); linarith [this.1]⟩, w, fun b hb => ?_⟩
  have H := xp_ideal o up lo L h1 h2 J b hb
  rw [xp0]
  have b1 : (b : ℝ) ≤ 2 ^ J := by exact_mod_cast hb
  have e : |(b : ℝ) * ((L : ℝ) / 2 ^ J) - b * r| ≤ κ := by
    rw [er, ← mul_sub, ← sub_div, abs_mul, abs_div, abs_of_pos hp, abs_of_nonneg (Nat.cast_nonneg b)]
    calc (b : ℝ) * (|(L : ℝ) - s| / 2 ^ J) ≤ 2 ^ J * (κ / 2 ^ J) := by gcongr
      _ = κ := by field_simp
  have t := abs_sub_le (xplane o up lo (lo + L) J b : ℝ) (lo + b * ((L : ℝ) / 2 ^ J)) (lo + b * r)
  rw [add_sub_add_left_eq_sub] at t; linarith
theorem dirT (h : NQ Q κ J r) : Gr (tplane Q J) (2 ^ J) (r - 257) ∧ (∀ k < 2 ^ J, |(tplane Q J (k + 1) - tplane Q J k) - r| ≤ 257) ∧ ∀ b ≤ 2 ^ J, |tplane Q J b - (tplane Q J 0 + b * r)| ≤ 128 * J + κ := by
  have hp : (0:ℝ) < 2 ^ J := by positivity
  have r8 := h.r8
  have q : κ / 2 ^ J ≤ 1 := by rw [div_le_one hp]; exact h.kJ
  have w : ∀ k < 2 ^ J, |(tplane Q J (k + 1) - tplane Q J k) - r| ≤ 257 := fun k hk => by
    have : (tplane Q J (k + 1) - tplane Q J k) - r = (Q.len - Q.s) / 2 ^ J := by unfold tplane; rw [h.er]; push_cast; field_simp; ring
    rw [this, abs_div, abs_of_pos hp]
    have : |Q.len - Q.s| / 2 ^ J ≤ κ / 2 ^ J := by gcongr; exact h.len
    linarith
  refine ⟨⟨by linarith, fun k hk => by have := abs_le.1 (w k hk); linarith [this.1]⟩, w, fun b hb => ?_⟩
  have b1 : (b : ℝ) ≤ 2 ^ J := by exact_mod_cast hb
  have e : tplane Q J b - (tplane Q J 0 + b * r) = b * ((Q.len - Q.s) / 2 ^ J) := by unfold tplane; rw [h.er]; push_cast; field_simp; ring
  rw [e, abs_mul, abs_div, abs_of_pos hp, abs_of_nonneg (Nat.cast_nonneg b)]
  have : (b : ℝ) * (|Q.len - Q.s| / 2 ^ J) ≤ 2 ^ J * (κ / 2 ^ J) := by gcongr; exact h.len
  have e2 : (2:ℝ) ^ J * (κ / 2 ^ J) = κ := by field_simp
  have : (0:ℝ) ≤ 128 * J := by positivity
  linarith
theorem dir (h : NQ Q κ J r) (f : Face) : (Gr (pl1 Q f J) (2 ^ J) (r - 257) ∧ Gr (pl2 Q f J) (2 ^ J) (r - 257)) ∧ ((∀ k < 2 ^ J, |(pl1 Q f J (k + 1) - pl1 Q f J k) - r| ≤ 257) ∧ ∀ k < 2 ^ J, |(pl2 Q f J (k + 1) - pl2 Q f J k) - r| ≤ 257) ∧
    (∀ b ≤ 2 ^ J, |pl1 Q f J b - (pl1 Q f J 0 + b * r)| ≤ 128 * J + κ) ∧ ∀ b ≤ 2 ^ J, |pl2 Q f J b - (pl2 Q f J 0 + b * r)| ≤ 128 * J + κ := by
  obtain ⟨l1, l2, l3, l4⟩ := h.lat
  obtain ⟨a1, a2, a3⟩ := dirX Q.ph.o.1 Q.ph.up1 Q.x1 Q.L1 l1 l3 h.L1 h.kJ h.er h.r8
  obtain ⟨b1, b2, b3⟩ := dirX Q.ph.o.2 Q.ph.up2 Q.x2 Q.L2 l2 l4 h.L2 h.kJ h.er h.r8
  obtain ⟨c1, c2, c3⟩ := dirT h
  cases f
  exacts [⟨⟨b1, c1⟩, ⟨b2, c2⟩, b3, c3⟩, ⟨⟨b1, c1⟩, ⟨b2, c2⟩, b3, c3⟩, ⟨⟨a1, c1⟩, ⟨a2, c2⟩, a3, c3⟩, ⟨⟨a1, c1⟩, ⟨a2, c2⟩, a3, c3⟩, ⟨⟨a1, b1⟩, ⟨a2, b2⟩, a3, b3⟩, ⟨⟨a1, b1⟩, ⟨a2, b2⟩, a3, b3⟩]
theorem ends (Q : Box) (f : Face) (J : ℕ) : (pl1 Q f J 0 = pl1 Q f 0 0 ∧ pl1 Q f J (2 ^ J) = pl1 Q f 0 1) ∧ pl2 Q f J 0 = pl2 Q f 0 0 ∧ pl2 Q f J (2 ^ J) = pl2 Q f 0 1 := by
  have t0 : tplane Q J 0 = tplane Q 0 0 := by simp [tplane]
  have t1 : tplane Q J (2 ^ J) = tplane Q 0 1 := by simp [tplane]
  have x0 : ∀ o up lo hi, xplane o up lo hi J 0 = xplane o up lo hi 0 0 := fun o up lo hi => by rw [xp0, xp0]
  have x1 : ∀ o up lo hi, xplane o up lo hi J (2 ^ J) = xplane o up lo hi 0 1 := fun o up lo hi => by rw [xp1]; exact (xp1 o up lo hi 0).symm
  cases f <;> simp only [pl1, pl2, x0, x1, t0, t1, and_self]
/-- feet of half-actions are in the face -/
theorem foot_in (hw : WellFormed Q lam) (hh : ∀ a ∈ lam.acts, a.kind = .half) {a : Action} (ha : a ∈ lam.acts) : a.f.temporal = false ∧ (pl1 Q a.f 0 0 ≤ a.foot.1 ∧ a.foot.1 < pl1 Q a.f 0 1) ∧ pl2 Q a.f 0 0 ≤ a.foot.2 ∧ a.foot.2 < pl2 Q a.f 0 1 := by
  obtain ⟨w1, w2, w3, w4, w5⟩ := hw a ha
  have k := hh a ha
  have w5 := w5 (by rw [k]; simp); have w4 := (w4 k).1
  refine ⟨w4, ?_⟩
  simp only [Box.sites, Finset.mem_product, Finset.mem_Ico] at w1
  have c : ∀ x y : ℤ, x ≤ y ↔ (x : ℝ) ≤ y := fun x y => Int.cast_le.symm
  have c' : ∀ x y : ℤ, x < y ↔ (x : ℝ) < y := fun x y => Int.cast_lt.symm
  have T : tplane Q 0 0 ≤ a.t ∧ a.t < tplane Q 0 1 := by unfold tplane; simp only [Nat.cast_zero, mul_zero, zero_div, add_zero, Nat.cast_one, mul_one, pow_zero, div_one]; exact ⟨w2.le, w3⟩
  generalize a.f = f at w4 w5 ⊢
  cases f <;> simp [Face.temporal] at w4 <;> rw [w5.1] <;> simp only [pl1, pl2, xplane, faceFoot, if_true, one_ne_zero, if_false] <;> refine ⟨⟨?_, ?_⟩, T⟩
  all_goals first | exact (c _ _).1 (by omega) | exact (c' _ _).1 (by omega)
theorem n_bd (l : Letter) : 0 ≤ (l.n : ℝ) ∧ (l.n : ℝ) ≤ 2 := by cases l <;> simp [Letter.n]
/-- **lateral faces** -/
theorem ri_lat (h : NQ Q κ J r) (hJ : J = lastLevel P.B Q.s) {v : Face → ℝ} (hR : Regular Pal P Q lam v) {f : Face} (hf : f.temporal = false) :
    RI (itA lam.acts f) (p1 lam.acts) (p2 lam.acts) (wA lam.acts) (pl1 Q f J) (pl2 Q f J) J (r - 257) (|v f| * r ^ 2 + 6) (v f) r ∧
      ∀ b < 2 ^ J, ∀ c < 2 ^ J, ((tl (itA lam.acts f) (p1 lam.acts) (p2 lam.acts) (pl1 Q f J) (pl2 Q f J) b c).card : ℝ) ≤ |v f| * r ^ 2 + 6 := by
  classical
  have d := dir h f
  have wid : ∀ j a b, (⟨f, j, a, b⟩ : Tile).width Q = Q.s / 2 ^ j := fun _ _ _ => rfl
  have mem : ∀ j ≤ J, ∀ a < 2 ^ j, ∀ b < 2 ^ j, (⟨f, j, a, b⟩ : Tile) ∈ allTiles P.B Q := fun j hj a ha b hb => by
    unfold allTiles; exact Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (by rw [← hJ]; omega), mem_tilesAt_D.2 ⟨rfl, ha, hb⟩⟩
  have tfl : ∀ b c, ∑ n ∈ tl (itA lam.acts f) (p1 lam.acts) (p2 lam.acts) (pl1 Q f J) (pl2 Q f J) b c, wA lam.acts n = flux P Q lam ⟨f, J, b, c⟩ := fun b c => (fl_lat P Q lam hf J b c).symm
  have card : ∀ b < 2 ^ J, ∀ c < 2 ^ J, ((tl (itA lam.acts f) (p1 lam.acts) (p2 lam.acts) (pl1 Q f J) (pl2 Q f J) b c).card : ℝ) ≤ |v f| * r ^ 2 + 6 := fun b hb c hc => by
    have T := (hR.face f).lat hf ⟨f, J, b, c⟩ (by rw [← hJ]; exact mem_tilesAt_D.2 ⟨rfl, hb, hc⟩) rfl
    obtain ⟨⟨F, π, so, hp⟩, -⟩ := T
    have e : tl (itA lam.acts f) (p1 lam.acts) (p2 lam.acts) (pl1 Q f J) (pl2 Q f J) b c = rc (itA lam.acts f) (p1 lam.acts) (p2 lam.acts) (pl1 Q f J b) (pl1 Q f J (b + 1)) (pl2 Q f J c) (pl2 Q f J (c + 1)) := rfl
    rw [e, ← kp_lat]
    have l := hp.length_eq; rw [List.length_map] at l
    have l2 := port_len F π so
    have s : sumDn (onTile Q lam ⟨f, J, b, c⟩) = -F := by
      rw [← port_dn F π so, ← (hp.map dnL).sum_eq, List.map_map]; rfl
    have fl := (hR.face f).r1 _ (mem J le_rfl b hb c hc) rfl
    rw [flux_lat P Q lam (T := ⟨f, J, b, c⟩) hf, s, wid, ← h.er] at fl
    have : |(F : ℝ)| ≤ |v f| * r ^ 2 + 4 := by
      have a := abs_add_le (-((-F : ℤ) : ℝ) - v f * r ^ 2) (v f * r ^ 2)
      rw [sub_add_cancel, abs_mul, abs_of_nonneg (sq_nonneg r)] at a; push_cast at a fl; rw [neg_neg] at a fl; linarith
    have n : ((F.natAbs : ℕ) : ℝ) = |(F : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    unfold KP; rw [l]
    have : (((portLetters F π so).length : ℕ) : ℝ) ≤ F.natAbs + 2 := by exact_mod_cast l2
    linarith
  refine ⟨⟨d.1.1, d.1.2, fun n hn => ?_, by positivity, fun b hb c hc => ?_, fun j k => flux P Q lam ⟨f, j, k.1, k.2⟩ - v f * (Q.s / 2 ^ j) ^ 2, fun j k => ?_, fun j hj k h1 h2 => ?_, fun b hb c hc => ?_⟩, card⟩
  · have := foot_in hR.wf hR.half (List.get_mem lam.acts n)
    have e : (lam.acts.get n).f = f := (Finset.mem_filter.1 hn).2
    rw [e] at this; obtain ⟨e1, e2, e3⟩ := ends Q f J
    rw [e1.1, e1.2, e2, e3]; exact this.2
  · refine le_trans (le_trans (Finset.sum_le_card_nsmul _ _ 1 fun n hn => ?_) (by rw [nsmul_eq_mul, mul_one])) (card b hb c hc)
    -- every letter of a port changes the occupation by at most one
    have T := (hR.face f).lat hf ⟨f, J, b, c⟩ (by rw [← hJ]; exact mem_tilesAt_D.2 ⟨rfl, hb, hc⟩) rfl
    obtain ⟨⟨F, π, so, hp⟩, -⟩ := T
    obtain ⟨n1, n2⟩ := Finset.mem_filter.1 hn
    have m : lam.acts.get n ∈ onTile Q lam ⟨f, J, b, c⟩ := List.mem_filter.2 ⟨List.get_mem _ _, by
      simp only [decide_eq_true_eq, region_eq]; exact ⟨(Finset.mem_filter.1 n1).2, n2⟩⟩
    have m := hp.mem_iff.1 (List.mem_map_of_mem m)
    have : ∀ l ∈ portLetters F π so, |((l.2.n - l.1.n : ℤ) : ℝ)| ≤ 1 := fun l hl => by
      unfold portLetters at hl
      rcases List.mem_append.1 hl with hl | hl
      · have := (List.mem_replicate.1 hl).2; split_ifs at this <;> rw [this] <;> norm_num [Letter.n]
      · cases π <;> cases so <;> simp at hl <;> rcases hl with hl | hl <;> rw [hl] <;> norm_num [Letter.n]
    have := this _ m
    unfold wA; rw [abs_neg]; exact this
  · simp only
    rw [flux_kids h.lat P lam f j k, Finset.sum_sub_distrib]; congr 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]; push_cast; field_simp; ring
  · have := (hR.face f).r1 _ (mem j hj k.1 h1 k.2 h2) rfl; rw [wid] at this; exact this
  · rw [tfl, h.er]; simp only; ring
/-- **temporal faces** -/
theorem ri_tem (h : NQ Q κ J r) (hJ : J = lastLevel P.B Q.s) {v : Face → ℝ} (hR : Regular Pal P Q lam v) (hν : |P.ν - 1| ≤ 1 / 400) {f : Face} (hf : f.temporal = true) :
    RI Q.sites (fun x => (x.1 : ℝ)) (fun x => (x.2 : ℝ)) (wS P f (wf f lam)) (pl1 Q f J) (pl2 Q f J) J (r - 257) (12 * r ^ 2) (v f) r := by
  classical
  have d := dir h f
  have r8 := h.r8
  have hl : ∀ a ∈ lam.acts, a.f.temporal = false := fun a ha => (foot_in hR.wf hR.half ha).1
  have wid : ∀ j a b, (⟨f, j, a, b⟩ : Tile).width Q = Q.s / 2 ^ j := fun _ _ _ => rfl
  have mem : ∀ j ≤ J, ∀ a < 2 ^ j, ∀ b < 2 ^ j, (⟨f, j, a, b⟩ : Tile) ∈ allTiles P.B Q := fun j hj a ha b hb => by
    unfold allTiles; exact Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (by rw [← hJ]; omega), mem_tilesAt_D.2 ⟨rfl, ha, hb⟩⟩
  have PL : ∀ j k, pl1 Q f j k = (xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) j k : ℝ) ∧ pl2 Q f j k = (xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) j k : ℝ) := fun j k => by cases f <;> simp [Face.temporal] at hf <;> exact ⟨rfl, rfl⟩
  refine ⟨d.1.1, d.1.2, fun x hx => ?_, by positivity, fun b hb c hc => ?_, fun j k => flux P Q lam ⟨f, j, k.1, k.2⟩ - v f * (Q.s / 2 ^ j) ^ 2, fun j k => ?_, fun j hj k h1 h2 => ?_, fun b hb c hc => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := ends Q f J
    rw [e1.1, e1.2, e2, e3, (PL _ _).1, (PL _ _).1, (PL _ _).2, (PL _ _).2]
    simp only [Box.sites, Finset.mem_product, Finset.mem_Ico] at hx
    simp only [xplane, if_true, one_ne_zero, if_false, Int.cast_le, Int.cast_lt]; exact hx
  · have one : ∀ x, |wS P f (wf f lam) x| ≤ 4 := fun x => by
      unfold wS; rw [abs_mul]
      have a := n_bd (wf f lam x); have b := abs_le.1 hν
      have : |(if f = Face.thi then (1:ℝ) else -1)| = 1 := by split_ifs <;> simp
      rw [this, one_mul, abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
    refine (Finset.sum_le_card_nsmul _ _ 4 fun x _ => one x).trans ?_
    rw [nsmul_eq_mul]
    have w1 := abs_le.1 (d.2.1.1 b hb); have w2 := abs_le.1 (d.2.1.2 c hc)
    have ca : ((tl Q.sites (fun x => (x.1 : ℝ)) (fun x => (x.2 : ℝ)) (pl1 Q f J) (pl2 Q f J) b c).card : ℝ) ≤ (pl1 Q f J (b + 1) - pl1 Q f J b) * (pl2 Q f J (c + 1) - pl2 Q f J c) := by
      rw [(PL _ _).1, (PL _ _).1, (PL _ _).2, (PL _ _).2] at *
      set a0 := xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) J b; set a1 := xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) J (b + 1)
      set b0 := xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) J c; set b1 := xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) J (c + 1)
      have sb : tl Q.sites (fun x => (x.1 : ℝ)) (fun x => (x.2 : ℝ)) (pl1 Q f J) (pl2 Q f J) b c ⊆ Finset.Ico a0 a1 ×ˢ Finset.Ico b0 b1 := fun x hx => by
        have := (Finset.mem_filter.1 hx).2
        rw [(PL _ _).1, (PL _ _).1, (PL _ _).2, (PL _ _).2] at this
        simp only [Int.cast_le, Int.cast_lt] at this
        exact Finset.mem_product.2 ⟨Finset.mem_Ico.2 this.1, Finset.mem_Ico.2 this.2⟩
      have := Finset.card_le_card sb
      rw [Finset.card_product, Int.card_Ico, Int.card_Ico] at this
      have p1 : a0 ≤ a1 := (Int.cast_le (R := ℝ)).1 (by linarith [w1.1]); have p2 : b0 ≤ b1 := (Int.cast_le (R := ℝ)).1 (by linarith [w2.1])
      refine (Nat.cast_le (α := ℝ).2 this).trans (le_of_eq ?_)
      rw [Nat.cast_mul]; congr 1
      · rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]; push_cast; rfl
      · rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]; push_cast; rfl
    have : (pl1 Q f J (b + 1) - pl1 Q f J b) * (pl2 Q f J (c + 1) - pl2 Q f J c) ≤ (r + 257) * (r + 257) := by
      apply mul_le_mul <;> linarith [w1.1, w1.2, w2.1, w2.2]
    nlinarith
  · simp only
    rw [flux_kids h.lat P lam f j k, Finset.sum_sub_distrib]; congr 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]; push_cast; field_simp; ring
  · have := (hR.face f).r1 _ (mem j hj k.1 h1 k.2 h2) rfl; rw [wid] at this; exact this
  · have := fl_tem P Q lam hf hl J b c
    simp only; rw [this, h.er]; simp only [tl, rc]; ring
end FH.QF
#print axioms FH.QF.ri_lat
#print axioms FH.QF.ri_tem
