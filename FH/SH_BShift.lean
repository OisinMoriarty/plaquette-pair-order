/-
  Translation of repeatable-cell geometry. Integer spatial offsets in
  b₀ℤ preserve the rounded tile lattice. Time offsets are unrestricted.
-/
import FH.SH_BCost
noncomputable section
namespace FH.QG.SH.B
open FH FH.Fin FH.QF FH.KG FH.HX.Cu Finset Classical
variable {Q W : Box} {z : Site} {m : ℕ} {y : Site × ℝ}

theorem round_shift (o : ℤ) (up : Bool) {z : ℤ} (hz : (b₀ : ℤ) ∣ z) (a b : ℤ) :
    roundTo o up (((a + z + (b + z) : ℤ) : ℚ) / 2) =
      roundTo o up (((a + b : ℤ) : ℚ) / 2) + z := by
  obtain ⟨u, rfl⟩ := hz
  have he : ((((a + (b₀ : ℤ) * u + (b + (b₀ : ℤ) * u) : ℤ) : ℚ) / 2) - o) / b₀ =
      ((((a + b : ℤ) : ℚ) / 2) - o) / b₀ + u := by norm_num [b₀]; ring
  unfold roundTo
  rw [he, Int.floor_add_intCast, Int.ceil_add_intCast]
  split <;> ring

theorem xp_shift (o : ℤ) (up : Bool) {z : ℤ} (hz : (b₀ : ℤ) ∣ z) (a b : ℤ) (j i : ℕ) :
    xplane o up (a + z) (b + z) j i = xplane o up a b j i + z := by
  induction j generalizing i with
  | zero => simp only [xplane]; split <;> rfl
  | succ j ih =>
    simp only [xplane]
    split
    · exact ih _
    · rw [ih, ih, round_shift o up hz]

structure Shift (Q W : Box) (z : Site) : Prop where
  x1 : W.x1 = Q.x1 + z.1
  x2 : W.x2 = Q.x2 + z.2
  L1 : W.L1 = Q.L1
  L2 : W.L2 = Q.L2
  s : W.s = Q.s
  len : W.len = Q.len
  ph : W.ph = Q.ph
  dx : (b₀ : ℤ) ∣ z.1
  dy : (b₀ : ℤ) ∣ z.2

def offset (Q : Box) (m : ℕ) (y : Site × ℝ) (u : N3) : Site :=
  (Q.x1 + u 0 * m - y.1.1, Q.x2 + u 1 * m - y.1.2)

theorem shift_cell (hm : 0 < m) (u : N3) (h1 : (b₀ : ℤ) ∣ Q.x1 - y.1.1)
    (h2 : (b₀ : ℤ) ∣ Q.x2 - y.1.2) (hd : b₀ ∣ m) :
    Shift (cutBox m hm y) (cell Q m hm y u) (offset Q m y u) := by
  have hd' : (b₀ : ℤ) ∣ (m : ℤ) := by exact_mod_cast hd
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [cutBox, cell, offset]
  · simp [cutBox, cell, offset]
  · simp only [offset]; rw [add_sub_right_comm]; exact dvd_add h1 (dvd_mul_of_dvd_right hd' _)
  · simp only [offset]; rw [add_sub_right_comm]; exact dvd_add h2 (dvd_mul_of_dvd_right hd' _)

namespace Shift
theorem mem (h : Shift Q W z) (x : Site) : R3.eAdd z x ∈ W.sites ↔ x ∈ Q.sites := by
  rw [mem_s, mem_s, h.x1, h.x2, h.L1, h.L2]; simp only [R3.eAdd, Equiv.coe_fn_mk]; omega

theorem iv1 (h : Shift Q W z) (j i : ℕ) (a : ℝ) : a + z.1 ∈ ivl1 W j i ↔ a ∈ ivl1 Q j i := by
  simp only [ivl1, h.ph, h.x1, h.L1, add_right_comm Q.x1 z.1 (Q.L1 : ℤ), xp_shift _ _ h.dx,
    Set.mem_Ico, Int.cast_add, add_le_add_iff_right, add_lt_add_iff_right]

theorem iv2 (h : Shift Q W z) (j i : ℕ) (a : ℝ) : a + z.2 ∈ ivl2 W j i ↔ a ∈ ivl2 Q j i := by
  simp only [ivl2, h.ph, h.x2, h.L2, add_right_comm Q.x2 z.2 (Q.L2 : ℤ), xp_shift _ _ h.dy,
    Set.mem_Ico, Int.cast_add, add_le_add_iff_right, add_lt_add_iff_right]

theorem ivt (h : Shift Q W z) (j i : ℕ) (a : ℝ) :
    a + (W.t0 - Q.t0) ∈ ivlt W j i ↔ a ∈ ivlt Q j i := by
  have ht (b : ℕ) : tplane W j b = tplane Q j b + (W.t0 - Q.t0) := by
    rw [tplane, tplane, h.len]; ring
  simp only [ivlt, Set.mem_Ico, ht, add_le_add_iff_right, add_lt_add_iff_right]

theorem region (h : Shift Q W z) (T : Tile) (x : Site) (t : ℝ) :
    faceFoot T.f (R3.eAdd z x) (t + (W.t0 - Q.t0)) ∈ T.region W ↔
      faceFoot T.f x t ∈ T.region Q := by
  obtain ⟨f, j, i, k⟩ := T
  cases f <;> simp only [faceFoot, R3.eAdd, Equiv.coe_fn_mk, Int.cast_add, Tile.region,
    Set.mem_prod, h.iv1, h.iv2, h.ivt]

theorem sites (h : Shift Q W z) {T : Tile} (hf : T.f.temporal = true) :
    T.sites W = (T.sites Q).map (R3.eAdd z).toEmbedding := by
  ext x
  obtain ⟨y, rfl⟩ := (R3.eAdd z).surjective x
  rw [mem_map_equiv, Equiv.symm_apply_apply, Tile.sites, Tile.sites, mem_filter, mem_filter, h.mem]
  have he := h.region T y 0
  have ef : ∀ (x : Site) (t : ℝ), faceFoot T.f x t = ((x.1 : ℝ), (x.2 : ℝ)) := by
    intro x t
    cases h' : T.f <;> simp only [h', Face.temporal] at hf <;> first | contradiction | rfl
  rw [ef, ef] at he
  exact and_congr_right' he

theorem count_eq (h : Shift Q W z) {T : Tile} (hf : T.f.temporal = true) {w w' : Word}
    (hw : ∀ x ∈ Q.sites, w' (R3.eAdd z x) = w x) : NP W w' T = NP Q w T := by
  rw [NP, NP, count, count, h.sites hf, sum_map]
  exact sum_congr rfl fun x hx => congrArg Letter.n (hw x (mem_filter.1 hx).1)

theorem adj (z x y : Site) : adjacent (R3.eAdd z x) (R3.eAdd z y) ↔ adjacent x y := by
  simp [adjacent, R3.eAdd]
theorem mobile (h : Shift Q W z) {T : Tile} (hf : T.f.temporal = true) {w w' : Word}
    (hw : ∀ x ∈ Q.sites, w' (R3.eAdd z x) = w x) : Mobile (T.sites W) w' ↔ Mobile (T.sites Q) w := by
  have he (x : Site) (hx : x ∈ T.sites Q) : w' (R3.eAdd z x) = w x := hw x (mem_filter.1 hx).1
  have hm (x : Site) : R3.eAdd z x ∈ T.sites W ↔ x ∈ T.sites Q := by
    rw [h.sites hf, mem_map_equiv, Equiv.symm_apply_apply]
  constructor
  · rintro (⟨x, hx, hb⟩ | ⟨x, hx, y, hy, ha, hs, heq⟩)
    · obtain ⟨u, rfl⟩ := (R3.eAdd z).surjective x
      rw [hm] at hx; rw [he _ hx] at hb; exact Or.inl ⟨u, hx, hb⟩
    · obtain ⟨u, rfl⟩ := (R3.eAdd z).surjective x
      obtain ⟨v, rfl⟩ := (R3.eAdd z).surjective y
      rw [hm] at hx hy; rw [he _ hx] at hs; rw [he _ hx, he _ hy] at heq
      exact Or.inr ⟨u, hx, v, hy, (adj _ _ _).1 ha, hs, heq⟩
  · rintro (⟨x, hx, hb⟩ | ⟨x, hx, y, hy, ha, hs, heq⟩)
    · exact Or.inl ⟨_, (hm _).2 hx, by rw [he _ hx]; exact hb⟩
    · exact Or.inr ⟨_, (hm _).2 hx, _, (hm _).2 hy, (adj _ _ _).2 ha,
        by rw [he _ hx]; exact hs, by rw [he _ hx, he _ hy]; exact heq⟩
end Shift
#print axioms Shift.region
#print axioms Shift.mobile
end FH.QG.SH.B
