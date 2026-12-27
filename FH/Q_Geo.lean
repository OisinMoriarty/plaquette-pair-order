/-
FH.Q_Geo: the eight children of a box (level 1 of its own dyadic grid): sites, times, division into two time layers, tiles of the children as tiles of the box, near-cube bounds, boundary cells. No axioms, no `sorry`.
-/
import FH.Q_Glue
import FH.D_CiteRaw
import FH.DX_Stmt
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QG
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
abbrev V8 := Fin 2 × Fin 2 × Fin 2
def ch (Q : Box) (v : V8) : Box := subBox Q 1 v.1 v.2.1 v.2.2
def px (Q : Box) (k : ℕ) : ℤ := xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) 1 k
def py (Q : Box) (k : ℕ) : ℤ := xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) 1 k
def pt (Q : Box) (k : ℕ) : ℝ := tplane Q 1 k
/-- the children have positive sides -/
structure Big (Q : Box) : Prop where
  lat : Q.OnLattice
  x : ∀ k < 2, px Q k + 256 ≤ px Q (k + 1)
  y : ∀ k < 2, py Q k + 256 ≤ py Q (k + 1)
theorem px0 (Q : Box) : px Q 0 = Q.x1 := by simp [px, xplane]
theorem px2 (Q : Box) : px Q 2 = Q.x1 + Q.L1 := by simp [px, xplane]
theorem py0 (Q : Box) : py Q 0 = Q.x2 := by simp [py, xplane]
theorem py2 (Q : Box) : py Q 2 = Q.x2 + Q.L2 := by simp [py, xplane]
theorem pt0 (Q : Box) : pt Q 0 = Q.t0 := by simp [pt, tplane]
theorem pt1 (Q : Box) : pt Q 1 = Q.t0 + Q.len / 2 := by simp [pt, tplane]
theorem pt2 (Q : Box) : pt Q 2 = Q.t1 := by simp [pt, tplane, Box.t1]
variable {Q : Box}
theorem ch_t0 (v : V8) : (ch Q v).t0 = pt Q v.2.2 := rfl
theorem ch_t1 (v : V8) : (ch Q v).t1 = pt Q (v.2.2 + 1) := by
  show pt Q v.2.2 + Q.len / 2 ^ 1 = _; unfold pt tplane; push_cast; ring
theorem ch_x1 (v : V8) : (ch Q v).x1 = px Q v.1 := rfl
theorem ch_x2 (v : V8) : (ch Q v).x2 = py Q v.2.1 := rfl
theorem ch_X1 (h : Big Q) (v : V8) : (ch Q v).x1 + (ch Q v).L1 = px Q (v.1 + 1) := by
  have := h.x v.1 v.1.2
  show px Q v.1 + ((px Q (v.1 + 1) - px Q v.1).toNat : ℤ) = _; omega
theorem ch_X2 (h : Big Q) (v : V8) : (ch Q v).x2 + (ch Q v).L2 = py Q (v.2.1 + 1) := by
  have := h.y v.2.1 v.2.1.2
  show py Q v.2.1 + ((py Q (v.2.1 + 1) - py Q v.2.1).toNat : ℤ) = _; omega
theorem ch_s (v : V8) : (ch Q v).s = Q.s / 2 := by show Q.s / 2 ^ 1 = _; norm_num
theorem ch_len (v : V8) : (ch Q v).len = Q.len / 2 := by show Q.len / 2 ^ 1 = _; norm_num
theorem ch_ph (v : V8) : (ch Q v).ph = Q.ph := rfl
theorem mem_ch (h : Big Q) {v : V8} {x : Site} : x ∈ (ch Q v).sites ↔ (px Q v.1 ≤ x.1 ∧ x.1 < px Q (v.1 + 1)) ∧ py Q v.2.1 ≤ x.2 ∧ x.2 < py Q (v.2.1 + 1) := by
  rw [mem_s, ch_X1 h, ch_X2 h, ch_x1, ch_x2]
theorem mem_Q {x : Site} : x ∈ Q.sites ↔ (px Q 0 ≤ x.1 ∧ x.1 < px Q 2) ∧ py Q 0 ≤ x.2 ∧ x.2 < py Q 2 := by
  rw [mem_s, px0, px2, py0, py2]
theorem f2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
theorem two (h : Big Q) : Two Finset.univ (ch Q) Q (pt Q 1) := by
  have hl := Q.hlen
  have a0 := h.x 0 (by norm_num); have a1 := h.x 1 (by norm_num); have b0 := h.y 0 (by norm_num); have b1 := h.y 1 (by norm_num)
  simp only [zero_add, one_add_one_eq_two] at a0 a1 b0 b1
  have t2 : Q.t1 = Q.t0 + Q.len := rfl
  have T0 := pt0 Q; have T1 := pt1 Q; have T2 := pt2 Q
  refine ⟨⟨?_, ?_, ?_, ?_, Set.finite_singleton _⟩, ⟨by linarith, by linarith⟩, ?_⟩
  · intro v _
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · rw [mem_ch h] at hx; rw [mem_Q]
      obtain ⟨a, b, c⟩ := v
      rcases f2 a with rfl | rfl <;> rcases f2 b with rfl | rfl <;> simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two] at hx <;> omega
    · rw [ch_t0]; rcases f2 v.2.2 with h | h <;> rw [h] <;> simp only [Fin.val_zero, Fin.val_one] <;> linarith
    · rw [ch_t1]; rcases f2 v.2.2 with h | h <;> rw [h] <;> simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two] <;> linarith
  · intro x hx t h1 h2 h3
    rw [mem_Q] at hx
    simp only [Set.mem_singleton_iff] at h3
    have ea : ∃ a : Fin 2, px Q a ≤ x.1 ∧ x.1 < px Q (a + 1) := by
      by_cases hc : x.1 < px Q 1
      · exact ⟨0, by simpa using ⟨hx.1.1, hc⟩⟩
      · exact ⟨1, by simpa using ⟨not_lt.1 hc, hx.1.2⟩⟩
    have eb : ∃ a : Fin 2, py Q a ≤ x.2 ∧ x.2 < py Q (a + 1) := by
      by_cases hc : x.2 < py Q 1
      · exact ⟨0, by simpa using ⟨hx.2.1, hc⟩⟩
      · exact ⟨1, by simpa using ⟨not_lt.1 hc, hx.2.2⟩⟩
    have ec : ∃ a : Fin 2, pt Q a < t ∧ t < pt Q (a + 1) := by
      by_cases hc : t < pt Q 1
      · exact ⟨0, by simpa [T0] using ⟨h1, hc⟩⟩
      · exact ⟨1, by simpa [T2] using ⟨lt_of_le_of_ne (not_lt.1 hc) (Ne.symm h3), h2⟩⟩
    obtain ⟨a, ha⟩ := ea; obtain ⟨b, hb⟩ := eb; obtain ⟨c, hc⟩ := ec
    exact ⟨(a, b, c), Finset.mem_univ _, (mem_ch h).2 ⟨ha, hb⟩, by rw [ch_t0]; exact hc.1, by rw [ch_t1]; exact hc.2⟩
  · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ x t h1 h2 h3 h4
    rw [mem_ch h] at h1 h3
    rw [ch_t0, ch_t1] at h2 h4
    have e1 : a = a' := by rcases f2 a with rfl | rfl <;> rcases f2 a' with rfl | rfl <;> simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two] at h1 h3 <;> first | rfl | (exfalso; omega)
    have e2 : b = b' := by rcases f2 b with rfl | rfl <;> rcases f2 b' with rfl | rfl <;> simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two] at h1 h3 <;> first | rfl | (exfalso; omega)
    have e3 : c = c' := by rcases f2 c with rfl | rfl <;> rcases f2 c' with rfl | rfl <;> simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two] at h2 h4 <;> first | rfl | (exfalso; linarith [h2.1, h2.2, h4.1, h4.2])
    rw [e1, e2, e3]
  · have v1 : ∀ v : V8, (ch Q v).vol = ((px Q (v.1 + 1) - px Q v.1 : ℤ) : ℝ) * ((py Q (v.2.1 + 1) - py Q v.2.1 : ℤ) : ℝ) * (Q.len / 2) := fun v => by
      unfold Box.vol; rw [ch_len]
      have e1 : (((ch Q v).L1 : ℕ) : ℤ) = px Q (v.1 + 1) - px Q v.1 := by have := ch_X1 h v; rw [ch_x1] at this; omega
      have e2 : (((ch Q v).L2 : ℕ) : ℤ) = py Q (v.2.1 + 1) - py Q v.2.1 := by have := ch_X2 h v; rw [ch_x2] at this; omega
      rw [← e1, ← e2]; push_cast; ring
    have e1 : ((Q.L1 : ℕ) : ℝ) = px Q 2 - px Q 0 := by rw [px2, px0]; push_cast; ring
    have e2 : ((Q.L2 : ℕ) : ℝ) = py Q 2 - py Q 0 := by rw [py2, py0]; push_cast; ring
    simp only [v1, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two]
    unfold Box.vol; rw [e1, e2]; push_cast; ring
  · intro v _
    rw [ch_t0, ch_t1]
    rcases f2 v.2.2 with h | h <;> rw [h] <;> simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two, T0, T2]
    · left; simp
    · right; simp

/-- the index of a tile of the child in the grid of the box -/
def emb (v : V8) (T : Tile) : Tile := match T.f with
  | .x1lo | .x1hi => ⟨T.f, T.j + 1, 2 ^ T.j * v.2.1 + T.k1, 2 ^ T.j * v.2.2 + T.k2⟩
  | .x2lo | .x2hi => ⟨T.f, T.j + 1, 2 ^ T.j * v.1 + T.k1, 2 ^ T.j * v.2.2 + T.k2⟩
  | .tlo | .thi => ⟨T.f, T.j + 1, 2 ^ T.j * v.1 + T.k1, 2 ^ T.j * v.2.1 + T.k2⟩
theorem ch_px (h : Big Q) (v : V8) (j m : ℕ) (hm : m ≤ 2 ^ j) :
    xplane Q.ph.o.1 Q.ph.up1 (ch Q v).x1 ((ch Q v).x1 + (ch Q v).L1) j m = xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) (j + 1) (2 ^ j * v.1 + m) := by
  rw [ch_X1 h, ch_x1, Nat.add_comm j 1]; exact xplane_restrict _ _ _ _ 1 v.1 j m hm
theorem ch_py (h : Big Q) (v : V8) (j m : ℕ) (hm : m ≤ 2 ^ j) :
    xplane Q.ph.o.2 Q.ph.up2 (ch Q v).x2 ((ch Q v).x2 + (ch Q v).L2) j m = xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) (j + 1) (2 ^ j * v.2.1 + m) := by
  rw [ch_X2 h, ch_x2, Nat.add_comm j 1]; exact xplane_restrict _ _ _ _ 1 v.2.1 j m hm
theorem ch_pt (v : V8) (j m : ℕ) : tplane (ch Q v) j m = tplane Q (j + 1) (2 ^ j * v.2.2 + m) := by
  have : (2 : ℝ) ^ j ≠ 0 := by positivity
  unfold tplane; rw [ch_t0, ch_len]; unfold pt tplane; push_cast; rw [pow_succ]; field_simp; ring
theorem emb_f (v : V8) (T : Tile) : (emb v T).f = T.f := by obtain ⟨f, j, a, b⟩ := T; cases f <;> rfl
theorem emb_j (v : V8) (T : Tile) : (emb v T).j = T.j + 1 := by obtain ⟨f, j, a, b⟩ := T; cases f <;> rfl
theorem emb_region (h : Big Q) (v : V8) {T : Tile} (h1 : T.k1 < 2 ^ T.j) (h2 : T.k2 < 2 ^ T.j) : (emb v T).region Q = T.region (ch Q v) := by
  obtain ⟨f, j, a, b⟩ := T
  simp only at h1 h2
  have x0 := ch_px h v j a h1.le; have x1 := ch_px h v j (a + 1) h1; have y0 := ch_py h v j b h2.le; have y1 := ch_py h v j (b + 1) h2
  have y0' := ch_py h v j a h1.le; have y1' := ch_py h v j (a + 1) h1
  have t0 := ch_pt (Q := Q) v j b; have t1 := ch_pt (Q := Q) v j (b + 1)
  cases f <;> simp only [emb, Tile.region, ivl1, ivl2, ivlt, ch_ph, x0, x1, y0, y1, y0', y1', t0, t1, Nat.add_assoc]
theorem emb_width (v : V8) (T : Tile) : (emb v T).width Q = T.width (ch Q v) := by
  unfold Tile.width; rw [emb_j, ch_s, pow_succ]; field_simp
theorem fin2_le (i : Fin 2) : (i : ℕ) ≤ 1 := by have := i.2; omega
theorem emb_lt (v : V8) {T : Tile} (h1 : T.k1 < 2 ^ T.j) (h2 : T.k2 < 2 ^ T.j) : (emb v T).k1 < 2 ^ (T.j + 1) ∧ (emb v T).k2 < 2 ^ (T.j + 1) := by
  have a := Nat.mul_le_mul_left (2 ^ T.j) (fin2_le v.1); have b := Nat.mul_le_mul_left (2 ^ T.j) (fin2_le v.2.1); have c := Nat.mul_le_mul_left (2 ^ T.j) (fin2_le v.2.2)
  obtain ⟨f, j, k, l⟩ := T
  simp only at h1 h2 a b c
  cases f <;> simp only [emb, pow_succ] <;> omega
theorem last_half {B : ℕ} (hB : 0 < B) {s : ℝ} (hs : 2 * (B : ℝ) ≤ s) : lastLevel B s = lastLevel B (s / 2) + 1 := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  obtain ⟨a1, a2⟩ := lastLevel_spec B s hB (by linarith)
  obtain ⟨b1, b2⟩ := lastLevel_spec B (s / 2) hB (by linarith)
  set m := lastLevel B s; set n := lastLevel B (s / 2)
  have p1 : (0 : ℝ) < 2 ^ m := by positivity
  have p2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [le_div_iff₀ p1] at a1; rw [div_lt_iff₀ p1] at a2; rw [le_div_iff₀ p2] at b1; rw [div_lt_iff₀ p2] at b2
  have c1 : (2 : ℝ) ^ m < 2 ^ (n + 2) := by rw [pow_add]; nlinarith
  have c2 : (2 : ℝ) ^ n < 2 ^ m := by nlinarith
  have d1 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 c1
  have d2 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 c2
  omega
theorem emb_mem {B : ℕ} (hB : 0 < B) (hs : 2 * (B : ℝ) ≤ Q.s) (v : V8) {T : Tile} (hT : T ∈ allTiles B (ch Q v)) : emb v T ∈ allTiles B Q := by
  obtain ⟨h1, h2⟩ := mem_allTiles hT
  obtain ⟨-, h3, h4⟩ := mem_tilesAt_D.1 h2
  have := emb_lt v h3 h4
  refine Finset.mem_biUnion.2 ⟨T.j + 1, Finset.mem_range.2 ?_, mem_tilesAt_D.2 ⟨emb_j v T, this.1, this.2⟩⟩
  rw [last_half hB hs]; rw [ch_s] at h1; omega
theorem ch_lat (h : Big Q) (v : V8) : (ch Q v).OnLattice := by
  obtain ⟨h1, h2, h3, h4⟩ := h.lat
  have key : ∀ (o : ℤ) (up : Bool) (lo : ℤ) (L : ℕ), (b₀ : ℤ) ∣ lo - o → b₀ ∣ L → ∀ k, (b₀ : ℤ) ∣ xplane o up lo (lo + L) 1 k - o := fun o up lo L a b k => by
    have b' : (b₀ : ℤ) ∣ lo + L - o := by have : (b₀ : ℤ) ∣ (L : ℤ) := by exact_mod_cast b
                                          rw [show lo + (L : ℤ) - o = (lo - o) + L by ring]; exact dvd_add a this
    simp only [xplane]
    split_ifs
    · exact a
    · exact b'
    all_goals unfold roundTo; split_ifs <;> simp
  have a := fun k => key _ Q.ph.up1 _ _ h1 h3 k
  have b := fun k => key _ Q.ph.up2 _ _ h2 h4 k
  refine ⟨a v.1, b v.2.1, ?_, ?_⟩
  · have e : (((ch Q v).L1 : ℕ) : ℤ) = (px Q (v.1 + 1) - Q.ph.o.1) - (px Q v.1 - Q.ph.o.1) := by have := ch_X1 h v; rw [ch_x1] at this; omega
    have := dvd_sub (a (v.1 + 1)) (a v.1); unfold px at e; rw [← e] at this; exact_mod_cast this
  · have e : (((ch Q v).L2 : ℕ) : ℤ) = (py Q (v.2.1 + 1) - Q.ph.o.2) - (py Q v.2.1 - Q.ph.o.2) := by have := ch_X2 h v; rw [ch_x2] at this; omega
    have := dvd_sub (b (v.2.1 + 1)) (b v.2.1); unfold py at e; rw [← e] at this; exact_mod_cast this
end FH.QG
