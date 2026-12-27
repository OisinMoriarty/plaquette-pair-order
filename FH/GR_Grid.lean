/-
FH.GR_Grid: cutting a box or a torus along grid planes, for G.18, G.19, G.20. Named citations: `CutN`, `CutT` (Lemma B.7(2)), `F4u` (Lemma F.4), `HolZ`,
`CvxT` (Hölder in the field). Proved: the bookkeeping of volumes, the filling of an axis by intervals of length `D` and one of length in `[D,2D)`, the
halving with rounding. No axioms, no `sorry`.
-/
import FH.GR_17
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR
open FH FHG
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}

/-- box `i` of the division of `Q` with axis lengths `a₁, a₂, a₃`; its phase starts at its own corner, nominal side = its time length -/
def gbox (Q : Box) (a1 a2 : ℕ → ℕ) (a3 : ℕ → ℝ) (i : ℕ × ℕ × ℕ) : Box where
  x1 := Q.x1 + ((∑ r ∈ Finset.range i.1, a1 r : ℕ) : ℤ)
  x2 := Q.x2 + ((∑ r ∈ Finset.range i.2.1, a2 r : ℕ) : ℤ)
  L1 := a1 i.1
  L2 := a2 i.2.1
  t0 := Q.t0 + ∑ r ∈ Finset.range i.2.2, a3 r
  len := if 0 < a3 i.2.2 then a3 i.2.2 else 1
  s := a3 i.2.2
  ph := { Q.ph with o := (Q.x1 + ((∑ r ∈ Finset.range i.1, a1 r : ℕ) : ℤ), Q.x2 + ((∑ r ∈ Finset.range i.2.1, a2 r : ℕ) : ℤ)) }
  hlen := by split_ifs with h <;> [exact h; exact one_pos]
def grid (n : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ × ℕ) := Finset.range n.1 ×ˢ (Finset.range n.2.1 ×ˢ Finset.range n.2.2)
/-- supremum over unrestricted walls of the open unmarked kernel -/
def So (M : Model) (F : Fix3) (q : Par) (μ m D z0 : ℝ) (b : Fin 3 → ℝ) (B : Box) : ℝ≥0∞ :=
  ⨆ (lam : Record) (_ : Unrestr B lam), Zu M F q μ m D z0 b .open_ B lam fun _ => 1
/-- a division of sides `L₁, L₂, L₃` into pieces of length at least 1 -/
structure Div (L1 L2 : ℕ) (L3 : ℝ) (n : ℕ × ℕ × ℕ) (a1 a2 : ℕ → ℕ) (a3 : ℕ → ℝ) : Prop where
  n0 : 0 < n.1 ∧ 0 < n.2.1 ∧ 0 < n.2.2
  s1 : ∑ r ∈ Finset.range n.1, a1 r = L1
  s2 : ∑ r ∈ Finset.range n.2.1, a2 r = L2
  s3 : ∑ r ∈ Finset.range n.2.2, a3 r = L3
  p1 : ∀ r < n.1, 1 ≤ a1 r
  p2 : ∀ r < n.2.1, 1 ≤ a2 r
  p3 : ∀ r < n.2.2, 1 ≤ a3 r

/-! ## named citations -/

/-- NAMED. Lemma B.7(2) for unmarked kernels: seam area at most `(n₁+n₂+n₃)D²`. A fixed exterior history meets only terms at `∂Q`, area `≤ 6D²`. -/
def CutN (M : Model) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∃ t : Thr, ∃ Cc > 0, ∀ q : Par, q.Ok F t → ∀ μ m (D z0 : ℝ) (b : Fin 3 → ℝ) (Q : Box)
  (lam : Record) (ext : ExtM) (n : ℕ × ℕ × ℕ) (a1 a2 : ℕ → ℕ) (a3 : ℕ → ℝ), 1 ≤ D → InI M F q D μ → PotOkM q.ε₀ (Pref M F q μ D) → n3 b ≤ 1 → 0 ≤ z0 → z0 ≤ 1 →
  WallOk Q lam ext → (Q.L1 : ℝ) ≤ D → (Q.L2 : ℝ) ≤ D → Q.len ≤ D → Div Q.L1 Q.L2 Q.len n a1 a2 a3 →
  Zu M F q μ m D z0 b ext Q lam (fun _ => 1) ≤ er (Real.exp (Cc * (n.1 + n.2.1 + n.2.2) * D ^ 2)) * ∏ i ∈ grid n, So M F q μ m D z0 b (gbox Q a1 a2 a3 i)
/-- NAMED. Opening a torus of side and period `d ∈ [fR, R]` (Lemma B.7(2)) and passing from the prefix at `d` to the one at `R` (Theorem C.12(d), tails);
the periodic integral is positive and finite. -/
def CutT (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ Cc > 0, ∀ f > 0, ∃ R0, ∀ q : Par, ∀ μ m (R : ℝ) (d : ℕ)
  (b : Fin 3 → ℝ), R0 ≤ R → SPrAll rk M F q t s₀ R → InI M F q R μ → Sub M q.ε μ m → n3 b ≤ 1 → Even d → f * R ≤ d → (d : ℝ) ≤ R →
  Zp M F q μ m d d b ≠ 0 ∧ Zp M F q μ m d d b ≠ ⊤ ∧ ∀ (n : ℕ × ℕ × ℕ) (a1 a2 : ℕ → ℕ) (a3 : ℕ → ℝ), Div d d d n a1 a2 a3 →
  Zp M F q μ m d d b ≤ er (Real.exp (Cc * (n.1 + n.2.1 + n.2.2) * R ^ 2)) * ∏ i ∈ grid n, So M F q μ m R 0 b (gbox (tbox d d) a1 a2 a3 i)
/-- NAMED. Lemma F.4 for one box with constant field, unmarked, pins at price `∞` or at least `R^{κ₁}`, sides in `[w₁, R]`; prefix at `R`. -/
def F4u (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ C3 > 0, ∃ C4 > 0, ∃ R0, ∀ q : Par, ∀ μ m (R w1 z0 : ℝ)
  (b : Fin 3 → ℝ) (B : Box) (lam : Record), R0 ≤ R → SPrAll rk M F q t s₀ R → InI M F q R μ → Sub M q.ε μ m → n3 b ≤ 1 → 0 ≤ z0 → z0 ≤ Real.exp (-(R ^ F.X.κ₁)) →
  1 ≤ w1 → w1 ≤ B.L1 → w1 ≤ B.L2 → w1 ≤ B.len → (B.L1 : ℝ) ≤ R → (B.L2 : ℝ) ≤ R → B.len ≤ R → Unrestr B lam →
  upper (Zu M F q μ m R z0 b .open_ B lam fun _ => 1) ((prm M F q μ m).p * B.vol + C3 * sq3 b * B.vol + C4 * (B.vol * w1 ^ (-1 + F.σ)))
/-- NAMED. "For a fixed wall the log is convex in `z`" (Hölder). -/
def HolZ (M : Model) : Prop := ∀ (F : Fix3) (q : Par) (μ m D z0 : ℝ) (Q : Box) (lam : Record) (x y : Fin 3 → ℝ) (α β : ℝ), 0 < α → 0 < β → α + β = 1 →
  Zu M F q μ m D z0 (fun i => α * x i + β * y i) .open_ Q lam (fun _ => 1) ≤
    Zu M F q μ m D z0 x .open_ Q lam (fun _ => 1) ^ α * Zu M F q μ m D z0 y .open_ Q lam (fun _ => 1) ^ β
/-- NAMED. The same for the periodic pressure, along a ray. -/
def CvxT (M : Model) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (d : ℕ) (z : Fin 3 → ℝ), 1 ≤ d →
  PotOkM q.ε₀ (Pref M F q μ d) → ConvexOn ℝ Set.univ fun s : ℝ => Pp M F q μ m d d fun i => s * z i

/-! ## bookkeeping -/

theorem sum3 (s t u : Finset ℕ) (f g h : ℕ → ℝ) : ∑ i ∈ s ×ˢ (t ×ˢ u), f i.1 * g i.2.1 * h i.2.2 = (∑ r ∈ s, f r) * (∑ r ∈ t, g r) * ∑ r ∈ u, h r := by
  rw [Finset.sum_product]
  simp only [Finset.sum_product]
  rw [mul_assoc, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

variable {Q : Box} {n c : ℕ × ℕ × ℕ} {a1 a2 : ℕ → ℕ} {a3 : ℕ → ℝ}
theorem mem_grid {i : ℕ × ℕ × ℕ} : i ∈ grid n ↔ i.1 < n.1 ∧ i.2.1 < n.2.1 ∧ i.2.2 < n.2.2 := by simp [grid]
theorem gbox_len {L1 L2 : ℕ} {L3 : ℝ} (h : Div L1 L2 L3 n a1 a2 a3) {i} (hi : i ∈ grid n) : (gbox Q a1 a2 a3 i).len = a3 i.2.2 := by
  have := h.p3 _ (mem_grid.1 hi).2.2
  simp only [gbox]; rw [if_pos (by linarith)]
theorem gbox_vol {L1 L2 : ℕ} {L3 : ℝ} (h : Div L1 L2 L3 n a1 a2 a3) {i} (hi : i ∈ grid n) :
    (gbox Q a1 a2 a3 i).vol = (a1 i.1 : ℝ) * a2 i.2.1 * a3 i.2.2 := by unfold Box.vol; rw [gbox_len h hi]; rfl
theorem gbox_cube {D : ℕ} {L1 L2 : ℕ} {L3 : ℝ} (h : Div L1 L2 L3 n a1 a2 a3) (hD : b₀ ∣ D) {i} (hi : i ∈ grid n) (e1 : a1 i.1 = D) (e2 : a2 i.2.1 = D)
    (e3 : a3 i.2.2 = D) : (gbox Q a1 a2 a3 i).IsCube ∧ (gbox Q a1 a2 a3 i).s = D ∧ ((gbox Q a1 a2 a3 i).L1 : ℝ) = D := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, e3, by simp [gbox, e1]⟩
  · simp [gbox]
  · simp [gbox]
  · simpa [gbox, e1] using hD
  · simpa [gbox, e2] using hD
  · simp [gbox, e1, e2]
  · simp only [gbox, e1, e3, sub_self, abs_zero]; positivity
  · rw [gbox_len h hi]; rfl

/-- boxes with index below `c` cost `A` per volume, the others `A + B` -/
theorem grid_bound {Z : ℝ≥0∞} {S : ℕ × ℕ × ℕ → ℝ≥0∞} {k p A B : ℝ} {L1 L2 : ℕ} {L3 : ℝ} (h : Div L1 L2 L3 n a1 a2 a3) (hc : c.1 ≤ n.1 ∧ c.2.1 ≤ n.2.1 ∧ c.2.2 ≤ n.2.2)
    (hZ : Z ≤ er (Real.exp k) * ∏ i ∈ grid n, S i)
    (h1 : ∀ i ∈ grid c, S i ≤ er (Real.exp (p * ((a1 i.1 : ℝ) * a2 i.2.1 * a3 i.2.2) + A * ((a1 i.1 : ℝ) * a2 i.2.1 * a3 i.2.2))))
    (h2 : ∀ i ∈ grid n, i ∉ grid c → S i ≤ er (Real.exp (p * ((a1 i.1 : ℝ) * a2 i.2.1 * a3 i.2.2) + (A + B) * ((a1 i.1 : ℝ) * a2 i.2.1 * a3 i.2.2)))) :
    upper Z (k + p * ((L1 : ℝ) * L2 * L3) + A * ((L1 : ℝ) * L2 * L3) + B * ((L1 : ℝ) * L2 * L3 -
      (∑ r ∈ Finset.range c.1, (a1 r : ℝ)) * (∑ r ∈ Finset.range c.2.1, (a2 r : ℝ)) * ∑ r ∈ Finset.range c.2.2, a3 r)) := by
  classical
  set v : ℕ × ℕ × ℕ → ℝ := fun i => (a1 i.1 : ℝ) * a2 i.2.1 * a3 i.2.2 with hv
  have sb : grid c ⊆ grid n := fun i hi => by
    have := mem_grid.1 hi; exact mem_grid.2 ⟨by omega, by omega, by omega⟩
  have T : ∀ i ∈ grid n, S i ≤ er (Real.exp (p * v i + A * v i + if i ∈ grid c then 0 else B * v i)) := by
    intro i hi
    by_cases hic : i ∈ grid c
    · rw [if_pos hic, add_zero]; exact h1 i hic
    · rw [if_neg hic]; refine (h2 i hi hic).trans (le_of_eq ?_); congr 2; ring
  have t := hZ.trans (mul_le_mul_left' (Finset.prod_le_prod' T) _)
  rw [er_exp_sum, er_exp_add] at t
  refine upper.mono (upper_of_le t) (le_of_eq ?_)
  have sv : ∑ i ∈ grid n, v i = (L1 : ℝ) * L2 * L3 := by
    rw [← h.s1, ← h.s2, ← h.s3]; push_cast; exact sum3 _ _ _ (fun r => (a1 r : ℝ)) (fun r => (a2 r : ℝ)) a3
  have sc : ∑ i ∈ grid c, v i = (∑ r ∈ Finset.range c.1, (a1 r : ℝ)) * (∑ r ∈ Finset.range c.2.1, (a2 r : ℝ)) * ∑ r ∈ Finset.range c.2.2, a3 r := by
    exact sum3 _ _ _ (fun r => (a1 r : ℝ)) (fun r => (a2 r : ℝ)) a3
  have si : ∑ i ∈ grid n, (if i ∈ grid c then 0 else B * v i) = B * (∑ i ∈ grid n, v i - ∑ i ∈ grid c, v i) := by
    rw [← Finset.sum_sdiff sb, ← Finset.sum_sdiff (f := v) sb]
    rw [Finset.sum_congr rfl (fun i hi => if_neg (Finset.mem_sdiff.1 hi).2), Finset.sum_congr (s₁ := grid c) rfl (fun i hi => if_pos hi)]
    rw [Finset.sum_const_zero, ← Finset.mul_sum]; ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, si, sv, sc]; ring

/-! ## filling an axis -/

/-- `L = D + … + D + r`, `D ≤ r < 2D` -/
theorem fill {L D : ℝ} (hD : 0 < D) (h : D ≤ L) : let n := ⌊L / D⌋₊; let a : ℕ → ℝ := fun r => if r + 1 < n then D else L - (n - 1) * D
    0 < n ∧ (n : ℝ) ≤ L / D ∧ ∑ r ∈ Finset.range n, a r = L ∧ (∀ r < n, D ≤ a r ∧ a r ≤ L) ∧ (∀ r < n - 1, a r = D) ∧
      0 ≤ ∑ r ∈ Finset.range (n - 1), a r ∧ L - 2 * D ≤ ∑ r ∈ Finset.range (n - 1), a r := by
  intro n a
  have n1 : 1 ≤ n := Nat.one_le_floor_iff _ |>.2 ((one_le_div hD).2 h)
  have n2 : (n : ℝ) ≤ L / D := Nat.floor_le (div_nonneg (hD.le.trans h) hD.le)
  have n3 : L / D < n + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hD] at n2; rw [div_lt_iff₀ hD] at n3
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have kr : (n : ℝ) = k + 1 := by rw [hk]; push_cast; ring
  have ac : ∀ r < n - 1, a r = D := fun r hr => if_pos (by omega)
  have sk : ∑ r ∈ Finset.range (n - 1), a r = k * D := by
    rw [Finset.sum_congr rfl fun r hr => ac r (Finset.mem_range.1 hr)]; simp [hk]
  have al : a k = L - (n - 1) * D := if_neg (by omega)
  refine ⟨n1, (le_div_iff₀ hD).2 n2, ?_, fun r hr => ?_, ac, ?_, ?_⟩
  · rw [show Finset.range n = Finset.range ((n - 1) + 1) by congr 1; omega, Finset.sum_range_succ, sk, show n - 1 = k by omega, al, kr]; ring
  · by_cases hr1 : r + 1 < n
    · rw [ac r (by omega)]; exact ⟨le_rfl, h⟩
    · rw [show r = k by omega, al]
      exact ⟨by linarith, by have : 0 ≤ (k : ℝ) * D := by positivity
                             rw [kr]; linarith⟩
  · rw [sk]; positivity
  · rw [sk]; rw [kr] at n3; linarith

set_option maxHeartbeats 1600000 in
/-- the filling of three sides; the volume outside the cubes of side `D` -/
theorem fill3 {L1 L2 D : ℕ} {L3 R : ℝ} (hD : 0 < D) (h1 : D ≤ L1) (h2 : D ≤ L2) (h3 : (D : ℝ) ≤ L3) (u1 : (L1 : ℝ) ≤ R) (u2 : (L2 : ℝ) ≤ R) (u3 : L3 ≤ R) :
    ∃ n c a1 a2 a3, Div L1 L2 L3 n a1 a2 a3 ∧ (c.1 ≤ n.1 ∧ c.2.1 ≤ n.2.1 ∧ c.2.2 ≤ n.2.2) ∧ (∀ i ∈ grid c, a1 i.1 = D ∧ a2 i.2.1 = D ∧ a3 i.2.2 = D) ∧
      (∀ i ∈ grid n, ((D : ℝ) ≤ a1 i.1 ∧ (D : ℝ) ≤ a2 i.2.1 ∧ (D : ℝ) ≤ a3 i.2.2) ∧ (a1 i.1 : ℝ) ≤ R ∧ (a2 i.2.1 : ℝ) ≤ R ∧ a3 i.2.2 ≤ R) ∧
      ((n.1 : ℝ) + n.2.1 + n.2.2 ≤ 3 * (R / D)) ∧
      (L1 : ℝ) * L2 * L3 - (∑ r ∈ Finset.range c.1, (a1 r : ℝ)) * (∑ r ∈ Finset.range c.2.1, (a2 r : ℝ)) * ∑ r ∈ Finset.range c.2.2, a3 r ≤
        2 * D * (L2 * L3 + L1 * L3 + L1 * L2) := by
  have D0 : (0 : ℝ) < D := by exact_mod_cast hD
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have ax : ∀ L : ℕ, D ≤ L → ∃ a : ℕ → ℕ, ∀ r < ⌊(L : ℝ) / D⌋₊, (a r : ℝ) = if r + 1 < ⌊(L : ℝ) / D⌋₊ then (D : ℝ) else L - (⌊(L : ℝ) / D⌋₊ - 1) * D := by
    intro L hL
    refine ⟨fun r => if r + 1 < ⌊(L : ℝ) / D⌋₊ then D else L - (⌊(L : ℝ) / D⌋₊ - 1) * D, fun r hr => ?_⟩
    dsimp only
    split_ifs with h
    · rfl
    · have a : 1 ≤ ⌊(L : ℝ) / D⌋₊ := by omega
      have b : (⌊(L : ℝ) / D⌋₊ - 1) * D ≤ L := by
        have c : (⌊(L : ℝ) / D⌋₊ : ℝ) ≤ L / D := Nat.floor_le (by positivity)
        rw [le_div_iff₀ D0] at c
        exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (by exact_mod_cast c)
      rw [Nat.cast_sub b]; push_cast [Nat.cast_sub a]; ring
  obtain ⟨a1, e1⟩ := ax L1 h1
  obtain ⟨a2, e2⟩ := ax L2 h2
  obtain ⟨m1, l1, s1, p1, q1, z1, y1⟩ := fill (L := L1) D0 (by exact_mod_cast h1)
  obtain ⟨m2, l2, s2, p2, q2, z2, y2⟩ := fill (L := L2) D0 (by exact_mod_cast h2)
  obtain ⟨m3, l3, s3, p3, q3, z3, y3⟩ := fill D0 h3
  set n1 := ⌊(L1 : ℝ) / D⌋₊; set n2 := ⌊(L2 : ℝ) / D⌋₊; set n3 := ⌊L3 / D⌋₊
  dsimp only at p1 p2 p3
  have r1 : ∀ k ≤ n1, ∑ r ∈ Finset.range k, (a1 r : ℝ) = ∑ r ∈ Finset.range k, if r + 1 < n1 then (D : ℝ) else L1 - (n1 - 1) * D := fun k hk =>
    Finset.sum_congr rfl fun r hr => e1 r (by have := Finset.mem_range.1 hr; omega)
  have r2 : ∀ k ≤ n2, ∑ r ∈ Finset.range k, (a2 r : ℝ) = ∑ r ∈ Finset.range k, if r + 1 < n2 then (D : ℝ) else L2 - (n2 - 1) * D := fun k hk =>
    Finset.sum_congr rfl fun r hr => e2 r (by have := Finset.mem_range.1 hr; omega)
  refine ⟨(n1, n2, n3), (n1 - 1, n2 - 1, n3 - 1), a1, a2, _, ⟨⟨m1, m2, m3⟩, ?_, ?_, s3, ?_, ?_, fun r hr => D1.trans (p3 r hr).1⟩, ⟨Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _⟩,
    fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · have := (r1 n1 le_rfl).trans s1; exact_mod_cast this
  · have := (r2 n2 le_rfl).trans s2; exact_mod_cast this
  · intro r hr; have := (p1 r hr).1; rw [← e1 r hr] at this; exact_mod_cast D1.trans this
  · intro r hr; have := (p2 r hr).1; rw [← e2 r hr] at this; exact_mod_cast D1.trans this
  · obtain ⟨i1, i2, i3⟩ := mem_grid.1 hi
    replace i1 : i.1 < n1 - 1 := i1
    replace i2 : i.2.1 < n2 - 1 := i2
    refine ⟨?_, ?_, q3 _ i3⟩
    · have := (e1 i.1 (by omega)).trans (q1 _ i1); exact_mod_cast this
    · have := (e2 i.2.1 (by omega)).trans (q2 _ i2); exact_mod_cast this
  · obtain ⟨i1, i2, i3⟩ := mem_grid.1 hi
    have := p1 _ i1; have := p2 _ i2; have := p3 _ i3
    rw [e1 _ i1, e2 _ i2]
    exact ⟨⟨(p1 _ i1).1, (p2 _ i2).1, (p3 _ i3).1⟩, (p1 _ i1).2.trans u1, (p2 _ i2).2.trans u2, (p3 _ i3).2.trans u3⟩
  · have a := l1.trans (div_le_div_of_nonneg_right u1 D0.le); have b := l2.trans (div_le_div_of_nonneg_right u2 D0.le)
    have c := l3.trans (div_le_div_of_nonneg_right u3 D0.le)
    show (n1 : ℝ) + n2 + n3 ≤ _; linarith
  · show _ - (∑ r ∈ Finset.range (n1 - 1), (a1 r : ℝ)) * (∑ r ∈ Finset.range (n2 - 1), (a2 r : ℝ)) * _ ≤ _
    rw [r1 _ (Nat.sub_le _ _), r2 _ (Nat.sub_le _ _)]
    set U1 := ∑ r ∈ Finset.range (n1 - 1), if r + 1 < n1 then (D : ℝ) else L1 - (n1 - 1) * D
    set U2 := ∑ r ∈ Finset.range (n2 - 1), if r + 1 < n2 then (D : ℝ) else L2 - (n2 - 1) * D
    show (L1 : ℝ) * L2 * L3 - U1 * U2 * (∑ r ∈ Finset.range (n3 - 1), if r + 1 < n3 then (D : ℝ) else L3 - (n3 - 1) * D) ≤ _
    set U3 := ∑ r ∈ Finset.range (n3 - 1), if r + 1 < n3 then (D : ℝ) else L3 - (n3 - 1) * D
    have L10 : (0 : ℝ) ≤ L1 := Nat.cast_nonneg _
    have L20 : (0 : ℝ) ≤ L2 := Nat.cast_nonneg _
    have L30 : 0 ≤ L3 := by linarith
    have U10 : 0 ≤ U1 := z1
    have U20 : 0 ≤ U2 := z2
    have U30 : 0 ≤ U3 := z3
    by_cases k1 : L1 < 2 * (D : ℝ)
    · have := mul_nonneg (mul_nonneg U10 U20) U30
      have := mul_nonneg (mul_nonneg (sub_nonneg.2 k1.le) L20) L30
      have : 0 ≤ 2 * (D : ℝ) * (L1 * L3 + L1 * L2) := by positivity
      nlinarith
    by_cases k2 : L2 < 2 * (D : ℝ)
    · have := mul_nonneg (mul_nonneg U10 U20) U30
      have := mul_nonneg (mul_nonneg (sub_nonneg.2 k2.le) L10) L30
      have : 0 ≤ 2 * (D : ℝ) * (L2 * L3 + L1 * L2) := by positivity
      nlinarith
    by_cases k3 : L3 < 2 * (D : ℝ)
    · have := mul_nonneg (mul_nonneg U10 U20) U30
      have := mul_nonneg (mul_nonneg (sub_nonneg.2 k3.le) L10) L20
      have : 0 ≤ 2 * (D : ℝ) * (L2 * L3 + L1 * L3) := by positivity
      nlinarith
    push_neg at k1 k2 k3
    have a : (L1 - 2 * D) * (L2 - 2 * D) * (L3 - 2 * D) ≤ U1 * U2 * U3 :=
      mul_le_mul (mul_le_mul y1 y2 (by linarith) U10) y3 (by linarith) (by positivity)
    have b : (L1 : ℝ) * L2 * L3 - 2 * D * (L2 * L3 + L1 * L3 + L1 * L2) ≤ (L1 - 2 * D) * (L2 - 2 * D) * (L3 - 2 * D) := by
      have h1 := mul_nonneg (mul_nonneg (sub_nonneg.2 k3) D0.le) D0.le
      have h2 := mul_nonneg (mul_nonneg L10 D0.le) D0.le
      have h3 := mul_nonneg (mul_nonneg L20 D0.le) D0.le
      have e : ((L1 : ℝ) - 2 * D) * (L2 - 2 * D) * (L3 - 2 * D) - (L1 * L2 * L3 - 2 * D * (L2 * L3 + L1 * L3 + L1 * L2)) =
        4 * ((L3 - 2 * D) * D * D) + 4 * (L1 * D * D) + 4 * (L2 * D * D) := by ring
      linarith
    linarith

/-- a cube of side `D`, `D - 2D' ∈ {0} ∪ [1, 256]`: eight cubes of side `D'` and slabs of volume `≤ 768 D²` -/
theorem halve {D D' : ℕ} (hD : 1 ≤ D') (h1 : 2 * D' ≤ D) (h2 : D ≤ 2 * D' + 256) : ∃ (n : ℕ × ℕ × ℕ) (a : ℕ → ℕ),
    Div D D D n a a (fun r => (a r : ℝ)) ∧ (2 ≤ n.1 ∧ 2 ≤ n.2.1 ∧ 2 ≤ n.2.2) ∧ (∀ r < 2, a r = D') ∧ (∀ i ∈ grid n, 1 ≤ a i.1 ∧ 1 ≤ a i.2.1 ∧ 1 ≤ a i.2.2 ∧
      a i.1 ≤ D ∧ a i.2.1 ≤ D ∧ a i.2.2 ≤ D) ∧ (n.1 : ℝ) + n.2.1 + n.2.2 ≤ 9 ∧
      (D : ℝ) * D * D - (∑ r ∈ Finset.range 2, (a r : ℝ)) * (∑ r ∈ Finset.range 2, (a r : ℝ)) * ∑ r ∈ Finset.range 2, (a r : ℝ) ≤ 768 * D ^ 2 := by
  obtain ⟨k, a, hk, k3, s, ha, hp⟩ : ∃ (k : ℕ) (a : ℕ → ℕ), 2 ≤ k ∧ k ≤ 3 ∧ ∑ r ∈ Finset.range k, a r = D ∧ (∀ r < 2, a r = D') ∧ ∀ r < k, 1 ≤ a r ∧ a r ≤ D := by
    by_cases h : D = 2 * D'
    · exact ⟨2, fun _ => D', le_rfl, by omega, by simp [h], fun _ _ => rfl, fun _ _ => ⟨hD, by show D' ≤ D; omega⟩⟩
    · refine ⟨3, fun r => if r < 2 then D' else D - 2 * D', by omega, le_rfl, ?_, fun r hr => if_pos hr, fun r _ => ?_⟩
      · simp [Finset.sum_range_succ]; omega
      · dsimp only; split_ifs <;> omega
  refine ⟨(k, k, k), a, ⟨⟨by show 0 < k; omega, by show 0 < k; omega, by show 0 < k; omega⟩, s, s, by exact_mod_cast s, fun r hr => (hp r hr).1, fun r hr => (hp r hr).1,
    fun r hr => by exact_mod_cast (hp r hr).1⟩, ⟨hk, hk, hk⟩, ha, fun i hi => ?_, ?_, ?_⟩
  · obtain ⟨i1, i2, i3⟩ := mem_grid.1 hi
    exact ⟨(hp _ i1).1, (hp _ i2).1, (hp _ i3).1, (hp _ i1).2, (hp _ i2).2, (hp _ i3).2⟩
  · have : (k : ℝ) ≤ 3 := by exact_mod_cast k3
    show (k : ℝ) + k + k ≤ 9; linarith
  · have e : ∑ r ∈ Finset.range 2, (a r : ℝ) = 2 * D' := by simp [Finset.sum_range_succ, ha 0 (by omega), ha 1 (by omega)]; ring
    rw [e]
    have a1 : 2 * (D' : ℝ) ≤ D := by exact_mod_cast h1
    have a2 : (D : ℝ) ≤ 2 * D' + 256 := by exact_mod_cast h2
    have a0 : (0 : ℝ) ≤ D' := Nat.cast_nonneg _
    set u := 2 * (D' : ℝ)
    have : 0 ≤ u := by positivity
    have e : (D : ℝ) * D * D - u * u * u = (D - u) * (D ^ 2 + D * u + u ^ 2) := by ring
    rw [e]
    have : (D : ℝ) ^ 2 + D * u + u ^ 2 ≤ 3 * D ^ 2 := by nlinarith
    calc (D - u) * (D ^ 2 + D * u + u ^ 2) ≤ 256 * (3 * D ^ 2) := mul_le_mul (by linarith) this (by positivity) (by norm_num)
      _ = _ := by ring

end FHGR
#print axioms FHGR.grid_bound
#print axioms FHGR.gbox_cube
#print axioms FHGR.fill3
#print axioms FHGR.halve
