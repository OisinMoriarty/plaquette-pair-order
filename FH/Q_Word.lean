/-
FH.Q_Word: the word on the middle time plane (Definition D.5, elementary temporal tiles): on every elementary tile the palette word with the prescribed physical count and parity; counts on all levels and on the quarter.
No axioms, no `sorry`.
-/
import FH.Q_Flux
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QG
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {Q : Box} {J : ℕ} {Pal : Palette}
/-- quarter `(a,b)` and tile of the middle time plane -/
abbrev MI := (Fin 2 × Fin 2) × ℕ × ℕ
def mR (Q : Box) (J : ℕ) (q : MI) : Finset Site := (⟨.tlo, J, q.2.1, q.2.2⟩ : Tile).sites (ch Q (q.1.1, q.1.2, 0))
/-- all four temporal copies of a tile have the same sites -/
theorem mR_eq (h : Big Q) (a b c : Fin 2) (f : Face) (hf : f.temporal = true) (j k1 k2 : ℕ) : (⟨f, j, k1, k2⟩ : Tile).sites (ch Q (a, b, c)) = mR Q j ((a, b), k1, k2) := by
  classical
  have s : (ch Q (a, b, c)).sites = (ch Q (a, b, 0)).sites := by ext x; rw [mem_ch h, mem_ch h]
  have r : (⟨f, j, k1, k2⟩ : Tile).region (ch Q (a, b, c)) = (⟨.tlo, j, k1, k2⟩ : Tile).region (ch Q (a, b, 0)) := by
    cases f <;> simp [Face.temporal] at hf <;> rfl
  unfold mR Tile.sites; rw [s, r]
theorem mR_rect (h : Big Q) (hW : Wid Q J) (a b : Fin 2) {k1 k2 : ℕ} (h1 : k1 < 2 ^ J) (h2 : k2 < 2 ^ J) :
    ∃ (z : Site) (L1 L2 : ℕ), 16 ≤ L1 ∧ 16 ≤ L2 ∧ mR Q J ((a, b), k1, k2) = Finset.Ico z.1 (z.1 + L1) ×ˢ Finset.Ico z.2 (z.2 + L2) ∧
      (L1 : ℤ) = xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) (J + 1) (2 ^ J * a + k1 + 1) - xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) (J + 1) (2 ^ J * a + k1) ∧
      (L2 : ℤ) = xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) (J + 1) (2 ^ J * b + k2 + 1) - xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) (J + 1) (2 ^ J * b + k2) := by
  classical
  have w1 := hW.x _ (ix_lt a h1); have w2 := hW.y _ (ix_lt b h2)
  set X0 := xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) (J + 1) (2 ^ J * a + k1) with hX0
  set X1 := xplane Q.ph.o.1 Q.ph.up1 Q.x1 (Q.x1 + Q.L1) (J + 1) (2 ^ J * a + k1 + 1) with hX1
  set Y0 := xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) (J + 1) (2 ^ J * b + k2) with hY0
  set Y1 := xplane Q.ph.o.2 Q.ph.up2 Q.x2 (Q.x2 + Q.L2) (J + 1) (2 ^ J * b + k2 + 1) with hY1
  refine ⟨(X0, Y0), (X1 - X0).toNat, (Y1 - Y0).toNat, by omega, by omega, ?_, by omega, by omega⟩
  have e1 := ch_px h (a, b, 0) J k1 h1.le; have e2 := ch_px h (a, b, 0) J (k1 + 1) h1; have e3 := ch_py h (a, b, 0) J k2 h2.le; have e4 := ch_py h (a, b, 0) J (k2 + 1) h2
  rw [← Nat.add_assoc] at e2 e4
  have hsub := tile_sub (ch_lat h (a, b, 0)) .tlo J k1 k2 h1 h2
  ext ⟨x, y⟩
  have key : (((x : ℝ), (y : ℝ)) ∈ (⟨.tlo, J, k1, k2⟩ : Tile).region (ch Q (a, b, 0))) ↔ (X0 ≤ x ∧ x < X1) ∧ Y0 ≤ y ∧ y < Y1 := by
    simp only [Tile.region, ivl1, ivl2, ch_ph, e1, e2, e3, e4, Set.mem_prod, Set.mem_Ico, Int.cast_le, Int.cast_lt]
    exact Iff.rfl
  unfold mR Tile.sites
  rw [Finset.mem_filter]; simp only
  rw [key]
  simp only [Finset.mem_product, Finset.mem_Ico]
  constructor
  · rintro ⟨-, h3⟩; omega
  · intro h3
    have h4 : (X0 ≤ x ∧ x < X1) ∧ Y0 ≤ y ∧ y < Y1 := by omega
    refine ⟨?_, h4⟩
    have h5 := hsub (key.2 h4)
    simp only [Tile.region, ivl1, ivl2, xplane, if_true, zero_add, one_ne_zero, if_false, Set.mem_prod, Set.mem_Ico, Int.cast_le, Int.cast_lt] at h5
    rw [mem_s]; exact h5
theorem mR_uniq (h : Big Q) {q q' : MI} (h1 : q.2.1 < 2 ^ J ∧ q.2.2 < 2 ^ J) (h2 : q'.2.1 < 2 ^ J ∧ q'.2.2 < 2 ^ J) {x : Site} (hx : x ∈ mR Q J q) (hx' : x ∈ mR Q J q') : q = q' := by
  classical
  obtain ⟨⟨a, b⟩, k1, k2⟩ := q; obtain ⟨⟨a', b'⟩, l1, l2⟩ := q'
  unfold mR Tile.sites at hx hx'
  rw [Finset.mem_filter] at hx hx'
  have hv : ((a, b, 0) : V8) = (a', b', 0) := by
    have D := (two h).D
    have hl : ∀ v : V8, v.2.2 = 0 → (ch Q v).t0 < (pt Q 0 + pt Q 1) / 2 ∧ (pt Q 0 + pt Q 1) / 2 < (ch Q v).t1 := fun v hv => by
      have := (two h).lt; have T0 := pt0 Q
      rw [ch_t0, ch_t1, hv]; simp only [Fin.val_zero, zero_add]; constructor <;> linarith
    exact D.dis _ (Finset.mem_univ _) _ (Finset.mem_univ _) x _ hx.1 (hl _ rfl) hx'.1 (hl _ rfl)
  simp only [Prod.mk.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  have hs := tile_sub (ch_lat h (a, b, 0)) .tlo J k1 k2 h1.1 h1.2 hx.2
  obtain ⟨m1, -, m2, -, -, u⟩ := tile_partition (ch_lat h (a, b, 0)) .tlo J _ hs
  obtain ⟨e1, e2⟩ := u _ _ hx.2; obtain ⟨e3, e4⟩ := u _ _ hx'.2
  simp only at e1 e2 e3 e4; rw [e1, e2, e3, e4]
open Classical in
/-- the word on the middle plane: counts `M`, parities `π` -/
def mw (Pal : Palette) (Q : Box) (J : ℕ) (M : MI → ℤ) (π : MI → ZMod 2) : Word := fun x =>
  if hx : ∃ q : MI, (q.2.1 < 2 ^ J ∧ q.2.2 < 2 ^ J) ∧ x ∈ mR Q J q then Pal.tw (mR Q J hx.choose) (M hx.choose) (π hx.choose) x else .e
variable {M : MI → ℤ} {π : MI → ZMod 2}
theorem mw_on (h : Big Q) {q : MI} (hq : q.2.1 < 2 ^ J ∧ q.2.2 < 2 ^ J) {x : Site} (hx : x ∈ mR Q J q) : mw Pal Q J M π x = Pal.tw (mR Q J q) (M q) (π q) x := by
  have hh : ∃ q : MI, (q.2.1 < 2 ^ J ∧ q.2.2 < 2 ^ J) ∧ x ∈ mR Q J q := ⟨q, hq, hx⟩
  unfold mw; rw [dif_pos hh, mR_uniq h hh.choose_spec.1 hq hh.choose_spec.2 hx]
/-- physical counts within half the area (l. 3182: "count `N`") -/
def Cnt (Q : Box) (J : ℕ) (M : MI → ℤ) : Prop := ∀ q : MI, q.2.1 < 2 ^ J → q.2.2 < 2 ^ J → |(M q : ℝ) - (mR Q J q).card| ≤ (mR Q J q).card / 2
theorem mw_tile (h : Big Q) (hW : Wid Q J) (hM : Cnt Q J M) {q : MI} (h1 : q.2.1 < 2 ^ J) (h2 : q.2.2 < 2 ^ J) :
    count (mR Q J q) (mw Pal Q J M π) = M q ∧ parity (mR Q J q) (mw Pal Q J M π) = π q := by
  obtain ⟨z, L1, L2, l1, l2, e, -⟩ := mR_rect h hW q.1.1 q.1.2 h1 h2
  have := Pal.tw_ok z L1 L2 (M q) (π q) l1 l2
  have hb := hM q h1 h2
  rw [show mR Q J q = _ from e] at hb
  obtain ⟨a, b, -⟩ := this hb
  rw [← e] at a b
  constructor
  · rw [← a]; exact Finset.sum_congr rfl fun x hx => by rw [mw_on h ⟨h1, h2⟩ hx]
  · rw [← b]; exact Finset.sum_congr rfl fun x hx => by rw [mw_on h ⟨h1, h2⟩ hx]
theorem mw_std (h : Big Q) (hW : Wid Q J) (hM : Cnt Q J M) (a b c : Fin 2) {f : Face} (hf : f.temporal = true) {k1 k2 : ℕ} (h1 : k1 < 2 ^ J) (h2 : k2 < 2 ^ J) :
    StdTemporal Pal (ch Q (a, b, c)) (mw Pal Q J M π) ⟨f, J, k1, k2⟩ := by
  refine ⟨π ((a, b), k1, k2), fun x hx => ?_⟩
  unfold NP
  rw [mR_eq h a b c f hf] at hx ⊢
  rw [(mw_tile h hW hM (q := ((a, b), k1, k2)) h1 h2).1]
  exact mw_on h ⟨h1, h2⟩ hx
/-- sums over a quarter -/
theorem quarter_sum {A : Type*} [AddCommMonoid A] (h : Big Q) (a b c : Fin 2) (J : ℕ) (g : Site → A) :
    ∑ x ∈ (ch Q (a, b, c)).sites, g x = ∑ k ∈ Finset.range (2 ^ J), ∑ l ∈ Finset.range (2 ^ J), ∑ x ∈ mR Q J ((a, b), k, l), g x := by
  classical
  have s : (ch Q (a, b, c)).sites = (ch Q (a, b, 0)).sites := by ext x; rw [mem_ch h, mem_ch h]
  rw [s, ← Finset.sum_product']
  simp only [mR, Tile.sites, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x hx => (level_ind (ch_lat h (a, b, 0)) .tlo J _ (g x) (site_root .tlo rfl x hx)).symm
theorem np_mw (h : Big Q) (hW : Wid Q J) {N : Fin 2 × Fin 2 → ℕ → ℕ × ℕ → ℤ} (hN : ∀ e, Addv (N e)) (hM : Cnt Q J M) (e : ∀ q : MI, M q = N q.1 J q.2) (a b c : Fin 2) {f : Face} (hf : f.temporal = true)
    {j : ℕ} (hj : j ≤ J) {k1 k2 : ℕ} (h1 : k1 < 2 ^ j) (h2 : k2 < 2 ^ j) : NP (ch Q (a, b, c)) (mw Pal Q J M π) ⟨f, j, k1, k2⟩ = N (a, b) j (k1, k2) := by
  have A1 : Addv fun j (k : ℕ × ℕ) => (NP (ch Q (a, b, c)) (mw Pal Q J M π) ⟨f, j, k.1, k.2⟩ : ℝ) := fun j k => NP_kids (ch_lat h _) _ f j k
  have A2 : Addv fun j (k : ℕ × ℕ) => (N (a, b) j k : ℝ) := fun j k => by simp only; rw [hN (a, b) j k]; push_cast; rfl
  have := addv_ext A1 A2 (J := J) (fun k h1 h2 => by
    unfold NP; rw [mR_eq h a b c f hf, (mw_tile h hW hM (q := ((a, b), k)) h1 h2).1, e]) j hj (k1, k2) h1 h2
  exact_mod_cast this
theorem cnt_mw (h : Big Q) (hW : Wid Q J) {N : Fin 2 × Fin 2 → ℕ → ℕ × ℕ → ℤ} (hN : ∀ e, Addv (N e)) (hM : Cnt Q J M) (e : ∀ q : MI, M q = N q.1 J q.2) (a b c : Fin 2) :
    count (ch Q (a, b, c)).sites (mw Pal Q J M π) = N (a, b) 0 (0, 0) ∧
      parity (ch Q (a, b, c)).sites (mw Pal Q J M π) = ∑ k ∈ Finset.range (2 ^ J), ∑ l ∈ Finset.range (2 ^ J), π ((a, b), k, l) := by
  constructor
  · unfold count; rw [quarter_sum h a b c J, ← addv_sum (hN (a, b)) J]
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => ?_
    exact (mw_tile h hW hM (q := ((a, b), k, l)) (Finset.mem_range.1 hk) (Finset.mem_range.1 hl)).1.trans (e _)
  · unfold parity; rw [quarter_sum h a b c J]
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => ?_
    exact (mw_tile h hW hM (q := ((a, b), k, l)) (Finset.mem_range.1 hk) (Finset.mem_range.1 hl)).2
end FH.QG
