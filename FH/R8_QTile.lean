/-
FH.R8_QTile. A three-piece partition of each coordinate with an aligned
central cube. Both remaining intervals have length at least half a mesh,
including for nonintegral time origins.
-/
import FH.KQ_Axis
import FH.F8_Score
open MeasureTheory Filter Topology
noncomputable section
namespace FH.R8.Q
open FH FH.F8
variable {M u l : ℝ}

def tri {α : Type} (a b c : α) (i : ℕ) : α := if i = 0 then a else if i = 1 then b else c

theorem tri_sum {α : Type} [AddCommMonoid α] (a b c : α) :
    ∑ i ∈ Finset.range 3, tri a b c i = a + b + c := by
  simp [Finset.sum_range_succ, tri]

theorem tri_lo {α : Type} [Preorder α] {x a b c : α} (h1 : x ≤ a) (h2 : x ≤ b) (h3 : x ≤ c) (i : ℕ) :
    x ≤ tri a b c i := by
  unfold tri
  split_ifs <;> assumption

theorem align_Z (x : ℤ) (s : ℕ) :
    ∃ a : ℕ, s ≤ a ∧ a ≤ s + 256 ∧ ∃ k : ℤ, x + a = (b₀ : ℤ) * k := by
  refine ⟨s + (-(x + s) % 256).toNat, ?_, ?_, -(-(x + s) / 256), ?_⟩
  · omega
  · omega
  · norm_num [b₀]
    omega

theorem align_R (x u : ℝ) :
    ∃ a : ℝ, u ≤ a ∧ a ≤ u + 256 ∧ ∃ k : ℤ, x + a = (b₀ : ℝ) * k := by
  let k : ℤ := ⌈(x + u) / 256⌉
  have h1 : (x + u) / 256 ≤ k := Int.le_ceil _
  have h2 : (k : ℝ) < (x + u) / 256 + 1 := Int.ceil_lt_add_one _
  refine ⟨256 * k - x, by linarith, by linarith, k, ?_⟩
  norm_num [b₀]

theorem axis_Z (x : ℤ) {M u l : ℕ} (hu : 512 ≤ u) (hl : u ≤ l) (hf : 2 * u + l ≤ M) :
    ∃ a : ℕ → ℕ, (∑ i ∈ Finset.range 3, a i) = M ∧
        (∀ i, (u : ℝ) / 2 ≤ a i) ∧ a 1 = l ∧ ∃ k : ℤ, x + a 0 = (b₀ : ℤ) * k := by
  obtain ⟨a, ha, ha', h⟩ := align_Z x u
  refine ⟨tri a l (M - a - l), by rw [tri_sum]; omega, ?_, rfl, h⟩
  intro i
  have h' : u ≤ 2 * tri a l (M - a - l) i := by
    unfold tri
    split_ifs <;> omega
  rw [div_le_iff₀ (by norm_num), mul_comm]
  exact_mod_cast h'

theorem axis_R (x : ℝ) (hu : 512 ≤ u) (hl : u ≤ l) (hf : 2 * u + l ≤ M) :
    ∃ a : ℕ → ℝ, (∑ i ∈ Finset.range 3, a i) = M ∧
        (∀ i, u / 2 ≤ a i) ∧ a 1 = l ∧ ∃ k : ℤ, x + a 0 = (b₀ : ℝ) * k := by
  obtain ⟨a, ha, ha', h⟩ := align_R x u
  exact ⟨tri a l (M - a - l), by rw [tri_sum]; ring, tri_lo (by linarith) (by linarith) (by linarith), rfl, h⟩

structure Interior (B Q : Box) : Prop where
  l₁ : Q.x1 + 16 < B.x1
  l₂ : Q.x2 + 16 < B.x2
  l₃ : Q.t0 + 16 < B.t0
  r₁ : B.x1 + B.L1 + 16 < Q.x1 + Q.L1
  r₂ : B.x2 + B.L2 + 16 < Q.x2 + Q.L2
  r₃ : B.t1 + 16 < Q.t1

theorem inside {B Q : Box} (h : Interior B Q) {x : Site} {t : ℝ}
    (hx : x ∈ B.sites) (ht : B.t0 < t) (ht' : t < B.t1) (f : Face) :
    16 < faceDepth Q f x t := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := FH.HX.Cu.mem_s.1 hx
  obtain ⟨l₁, l₂, l₃, r₁, r₂, r₃⟩ := h
  cases f <;> simp only [faceDepth]
  · exact_mod_cast (show (16 : ℤ) < x.1 - Q.x1 by omega)
  · exact_mod_cast (show (16 : ℤ) < Q.x1 + Q.L1 - 1 - x.1 by omega)
  · exact_mod_cast (show (16 : ℤ) < x.2 - Q.x2 by omega)
  · exact_mod_cast (show (16 : ℤ) < Q.x2 + Q.L2 - 1 - x.2 by omega)
  · linarith
  · linarith

abbrev trip : ℕ × ℕ × ℕ := (3, 3, 3)
abbrev mid : ℕ × ℕ × ℕ := (1, 1, 1)

theorem mid_in : mid ∈ FHGR.grid trip := FHGR.mem_grid.2 (by decide)

theorem at_mid {a : ℕ → ℕ} (ha : ∀ i, u / 2 ≤ a i) (hu : 512 ≤ u)
    {M : ℕ} (e : ∑ i ∈ Finset.range 3, a i = M) :
    16 < a 0 ∧ a 0 + a 1 + 16 < M := by
  have h0 : (16 : ℝ) < a 0 := by linarith [ha 0]
  have h2 : (16 : ℝ) < a 2 := by linarith [ha 2]
  have h0' : 16 < a 0 := by exact_mod_cast h0
  have h2' : 16 < a 2 := by exact_mod_cast h2
  simp [Finset.sum_range_succ] at e
  omega

theorem mk_frame {Q : Box} (h12 : Q.L1 = Q.L2) (hlen : Q.len = Q.L1)
    {u k : ℕ} (hu : 512 ≤ u) (hl : u ≤ b₀ * k) (hf : 2 * u + b₀ * k ≤ Q.L1) :
    ∃ (a1 a2 : ℕ → ℕ) (a3 : ℕ → ℝ), FHGR.Div Q.L1 Q.L2 Q.len trip a1 a2 a3 ∧
      (∀ i ∈ FHGR.grid trip, Large (FHGR.gbox Q a1 a2 a3 i) ((u : ℝ) / 2)) ∧
      KQ.GCube k (FHGR.gbox Q a1 a2 a3 mid) ∧ Interior (FHGR.gbox Q a1 a2 a3 mid) Q := by
  obtain ⟨a1, e1, h1, t1, r, hr⟩ := axis_Z Q.x1 hu hl hf
  obtain ⟨a2, e2, h2, t2, s, hs⟩ := axis_Z Q.x2 hu hl (hf.trans_eq h12)
  have hu' : (512 : ℝ) ≤ u := by exact_mod_cast hu
  obtain ⟨a3, e3, h3, t3, t, ht⟩ := axis_R Q.t0 hu' (l := ↑(b₀ * k)) (by exact_mod_cast hl)
    (M := Q.len) (by rw [hlen]; exact_mod_cast hf)
  have one : 1 ≤ (u : ℝ) / 2 := by linarith
  have d : FHGR.Div Q.L1 Q.L2 Q.len trip a1 a2 a3 :=
    ⟨by decide, e1, e2, e3, fun i _ => by exact_mod_cast one.trans (h1 i),
        fun i _ => by exact_mod_cast one.trans (h2 i), fun i _ => one.trans (h3 i)⟩
  refine ⟨a1, a2, a3, d, fun i hi => ⟨h1 _, h2 _, ?_⟩, ?_, ?_⟩
  · rw [FHGR.gbox_len d hi]
    exact h3 _
  · obtain ⟨q, q1, q2⟩ := FHGR.gbox_cube (Q := Q) d (dvd_mul_right b₀ k) mid_in t1 t2 t3
    rw [Nat.cast_mul] at q1 q2
    exact ⟨q, q1, q2, r, s, t, by simpa [FHGR.gbox, mid] using hr,
        by simpa [FHGR.gbox, mid] using hs, by simpa [FHGR.gbox, mid] using ht⟩
  · obtain ⟨x0, x2⟩ := at_mid h1 hu' e1
    obtain ⟨y0, y2⟩ := at_mid h2 hu' e2
    simp [Finset.sum_range_succ] at e3
    have E := FHGR.gbox_len (Q := Q) d mid_in
    constructor
    · simp [FHGR.gbox]; omega
    · simp [FHGR.gbox]; omega
    · simp [FHGR.gbox]; linarith [h3 0]
    · simp [FHGR.gbox]; omega
    · simp [FHGR.gbox]; omega
    · unfold Box.t1
      rw [E]
      simp [FHGR.gbox]
      linarith [h3 2]

end FH.R8.Q
#print axioms FH.R8.Q.mk_frame
