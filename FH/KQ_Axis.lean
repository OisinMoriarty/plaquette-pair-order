/-
FH.KQ_Axis: **a cube of `M = k w + r` grid units is divided into `k³` cubes of `w` units and slabs of thickness `r`** (`cube_div`); every cube on the grid is a translate of the cube at the origin (`cube_tr`).
No axioms, no `sorry`.
-/
import FH.KQ_Div
import FH.KQ_Shift
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.KQ
open FH
/-- a cube of side `b₀ w` with corner on the grid `b₀ℤ³` -/
def GCube (w : ℕ) (B : Box) : Prop := B.IsCube ∧ B.s = (b₀ : ℝ) * w ∧ (B.L1 : ℝ) = (b₀ : ℝ) * w ∧ ∃ u v j : ℤ, B.x1 = b₀ * u ∧ B.x2 = b₀ * v ∧ B.t0 = (b₀ : ℝ) * j
theorem gc_vol {w : ℕ} {B : Box} (h : GCube w B) : B.vol = ((b₀ : ℝ) * w) ^ 3 := by
  obtain ⟨⟨-, h1, -, h2⟩, h3, h4, -⟩ := h
  unfold Box.vol; rw [← h1, h2, h3, h4]; ring
theorem cb_vol {M : ℕ} (h : 1 ≤ M) : (cubeBox M).vol = ((b₀ : ℝ) * M) ^ 3 := by
  unfold Box.vol cubeBox; simp only [max_eq_left h]; push_cast; ring
theorem cb_len {M : ℕ} (h : 1 ≤ M) : (cubeBox M).len = (b₀ : ℝ) * M := by
  unfold cubeBox; simp only [max_eq_left h]
theorem cube_tr {S : State} (hP : PotOk S.P S.Φ) {w : ℕ} (hw : 1 ≤ w) {B : Box} (h : GCube w B) {str : ℝ} {b : V3_D} {x : EReal} (H : openSup S str (cubeBox w) b ≤ x) : openSup S str B b ≤ x := by
  obtain ⟨⟨-, h1, -, h2⟩, h3, h4, u, v, j, e1, e2, e3⟩ := h
  have l1 : B.L1 = b₀ * w := by exact_mod_cast h4
  have ev : ∀ u : ℤ, Even (-((b₀ : ℤ) * u)) := fun u => by
    rw [even_neg]; exact Even.mul_right (by rw [show ((b₀ : ℕ) : ℤ) = 256 by norm_num [b₀]]; decide) u
  refine openSup_tr hP (a := (-((b₀ : ℤ) * u), -((b₀ : ℤ) * v))) (j := -((b₀ : ℤ) * j)) (ev u) (ev v) (Q' := cubeBox w) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ str b H
  · show (0 : ℤ) = _; rw [e1]; ring
  · show (0 : ℤ) = _; rw [e2]; ring
  · show b₀ * max w 1 = _; rw [max_eq_left hw, l1]
  · show b₀ * max w 1 = _; rw [max_eq_left hw, ← h1, l1]
  · show (0 : ℝ) = _; rw [e3]; push_cast; ring
  · rw [cb_len hw, h2, h3]
/-- the lengths along one axis, in grid units -/
def ax (k w r : ℕ) (i : ℕ) : ℕ := if i < k then w else r
theorem ax_sum (k w r : ℕ) : ∀ n, n = k + (if r = 0 then 0 else 1) → ∑ i ∈ Finset.range n, b₀ * ax k w r i = b₀ * (k * w + r) := by
  rintro _ rfl
  have h : ∑ i ∈ Finset.range k, b₀ * ax k w r i = b₀ * (k * w) := by
    rw [Finset.sum_congr rfl fun i hi => by rw [ax, if_pos (Finset.mem_range.1 hi)]]; simp; ring
  split_ifs with hr
  · rw [add_zero, h, hr, add_zero]
  · rw [Finset.sum_range_succ, h, ax, if_neg (lt_irrefl _)]; ring
theorem cube_div {S : State} {Φ : MPot} (h : Sup S Φ) {cμ : ℝ} (hμ : |S.P.μ| ≤ cμ * S.P.ε₀) (hν : |S.P.ν| ≤ 6) {b : Fin 3 → ℝ} (hb : n3 b ≤ 1) {str : ℝ} (h0 : 0 ≤ str)
    {M k w r : ℕ} (hM : M = k * w + r) (hk : 1 ≤ k) (hw : 1 ≤ w) {p A : ℝ}
    (H : ∀ B, GCube w B → openSup S str B b ≤ ((p * ((b₀ : ℝ) * w) ^ 3 + A * ((b₀ : ℝ) * w) ^ 3 : ℝ) : EReal)) :
    openSup S str (cubeBox M) b ≤ ((p * ((b₀ : ℝ) * M) ^ 3 + A * ((b₀ : ℝ) * M) ^ 3 + ((16 + 2112 * S.P.τ) * (3 * (k + 1)) + (Kb S.P.τ cμ + |p| + |A|) * (3 * ((b₀ : ℝ) * r))) * ((b₀ : ℝ) * M) ^ 2 : ℝ) : EReal) := by
  have b0 : 0 < b₀ := by norm_num [b₀]
  have M1 : 1 ≤ M := by rw [hM]; have := Nat.mul_le_mul hk hw; omega
  set n := k + (if r = 0 then 0 else 1) with hn
  set a := fun i => b₀ * ax k w r i with ha
  have s := ax_sum k w r n hn
  have p1 : ∀ i < n, 1 ≤ a i := fun i hi => by
    refine Nat.mul_pos b0 ?_
    unfold ax; split_ifs with h
    · exact hw
    · rw [hn] at hi; split_ifs at hi with h' <;> omega
  have Q1 : (cubeBox M).L1 = b₀ * M := by show b₀ * max M 1 = _; rw [max_eq_left M1]
  have Q2 : (cubeBox M).L2 = b₀ * M := Q1
  have Q3 : (cubeBox M).len = (b₀ : ℝ) * M := cb_len M1
  have nk : k ≤ n := by omega
  have nk' : n ≤ k + 1 := by rw [hn]; split_ifs <;> omega
  have hd : FHGR.Div (cubeBox M).L1 (cubeBox M).L2 (cubeBox M).len (n, n, n) a a fun i => (a i : ℝ) := by
    refine ⟨⟨by show 0 < n; omega, by show 0 < n; omega, by show 0 < n; omega⟩, by rw [Q1, hM]; exact s, by rw [Q2, hM]; exact s, ?_, p1, p1, fun i hi => by exact_mod_cast p1 i hi⟩
    rw [Q3, hM, ← Nat.cast_sum]; dsimp only; rw [s]; push_cast; ring
  have N0 : (0 : ℝ) ≤ (b₀ : ℝ) * M := by positivity
  have sk : ∀ j : ℕ, ∑ i ∈ Finset.range j, a i = b₀ * ∑ i ∈ Finset.range j, ax k w r i := fun j => by rw [Finset.mul_sum]
  have key := div_up h hμ hν hb h0 (c := (k, k, k)) hd ⟨nk, nk, nk⟩ (D := (b₀ : ℝ) * M) (by rw [Q1]; push_cast; exact le_rfl) (by rw [Q2]; push_cast; exact le_rfl) (by rw [Q3]) (p := p) (A := A)
    fun i hi => by
      obtain ⟨i1, i2, i3⟩ := FHGR.mem_grid.1 hi
      dsimp only at i1 i2 i3
      have hi' : i ∈ FHGR.grid (n, n, n) := FHGR.mem_grid.2 ⟨lt_of_lt_of_le i1 nk, lt_of_lt_of_le i2 nk, lt_of_lt_of_le i3 nk⟩
      have e1 : a i.1 = b₀ * w := by simp only [ha, ax]; rw [if_pos i1]
      have e2 : a i.2.1 = b₀ * w := by simp only [ha, ax]; rw [if_pos i2]
      have e3 : a i.2.2 = b₀ * w := by simp only [ha, ax]; rw [if_pos i3]
      obtain ⟨c1, c2, c3⟩ := FHGR.gbox_cube (Q := cubeBox M) hd (Dvd.intro w rfl : b₀ ∣ b₀ * w) hi' e1 e2 (by exact_mod_cast e3)
      have G : GCube w (FHGR.gbox (cubeBox M) a a (fun i => (a i : ℝ)) i) := by
        refine ⟨c1, by rw [c2]; push_cast; rfl, by rw [c3]; push_cast; rfl, ((∑ l ∈ Finset.range i.1, ax k w r l : ℕ) : ℤ), ((∑ l ∈ Finset.range i.2.1, ax k w r l : ℕ) : ℤ), ((∑ l ∈ Finset.range i.2.2, ax k w r l : ℕ) : ℤ), ?_, ?_, ?_⟩
        · show (0 : ℤ) + ((∑ l ∈ Finset.range i.1, a l : ℕ) : ℤ) = _; rw [sk, zero_add, Nat.cast_mul]
        · show (0 : ℤ) + ((∑ l ∈ Finset.range i.2.1, a l : ℕ) : ℤ) = _; rw [sk, zero_add, Nat.cast_mul]
        · show (0 : ℝ) + ∑ l ∈ Finset.range i.2.2, ((a l : ℕ) : ℝ) = _
          rw [← Nat.cast_sum, sk, zero_add, Nat.cast_mul, Int.cast_natCast]
      rw [gc_vol G]; exact H _ G
  refine key.trans (EReal.coe_le_coe_iff.2 ?_)
  have sc : ∑ i ∈ Finset.range k, (a i : ℝ) = (b₀ : ℝ) * M - b₀ * r := by
    rw [Finset.sum_congr rfl fun i hi => by simp only [ha, ax]; rw [if_pos (Finset.mem_range.1 hi)]]
    rw [hM]; simp; ring
  dsimp only
  rw [sc, cb_vol M1]
  set N : ℝ := (b₀ : ℝ) * M
  set t : ℝ := (b₀ : ℝ) * r
  have t0 : 0 ≤ t := by positivity
  have tN : t ≤ N := by
    have : (r : ℝ) ≤ M := by exact_mod_cast (by omega : r ≤ M)
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hτ := S.P.hτ
  have K0 : 0 ≤ Kb S.P.τ cμ + |p| + |A| := by unfold Kb; positivity
  have v : N ^ 3 - (N - t) * (N - t) * (N - t) ≤ 3 * t * N ^ 2 := by nlinarith [mul_nonneg t0 (sq_nonneg t), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 tN), mul_nonneg t0 t0]
  have m1 := mul_le_mul_of_nonneg_left v K0
  have nn : (n : ℝ) ≤ k + 1 := by exact_mod_cast nk'
  have m2 : (16 + 2112 * S.P.τ) * (((n : ℝ) + n + n) * N ^ 2) ≤ (16 + 2112 * S.P.τ) * (3 * (k + 1)) * N ^ 2 := by
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (by positivity)
  linarith
end FH.KQ
#print axioms FH.KQ.cube_div
#print axioms FH.KQ.cube_tr
