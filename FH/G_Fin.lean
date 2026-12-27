/-
FH.G_Fin: the finite and elementary steps of Part G, proved outright. No axioms, no `sorry`, no hypotheses beyond those shown.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open Filter Topology Matrix
noncomputable section
namespace FHG.Fin

/-! ## G.14: the claim in the horizontal lower bound, and the mixed lower bound -/

theorem mvt_le {f f' : ℝ → ℝ} {a b B : ℝ} (hab : a < b) (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) (hB : ∀ x ∈ Set.Ioo a b, f' x ≤ B) : f b - f a ≤ B * (b - a) := by
  obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope f f' hab hc hd
  have h := hB x hx
  rw [e, div_le_iff₀ (by linarith)] at h
  exact h

/-- the claim of G.14 (l. 2932): items 1–4 give `8 G(x₀) > c r²` -/
theorem drift {F G F' G' : ℝ → ℝ} {x0 r c K et : ℝ} (hx : 0 ≤ x0) (hr : 0 < r) (hxr : x0 < r ^ 2) (hc : 0 < c) (hc1 : c ≤ 1)
    (hK : 1 ≤ K) (he : 8 * et ≤ c * r ^ 2) (hK2 : 32 * K ^ 2 * r ≤ c ^ 2)
    (Fc : ContinuousOn F (Set.Icc x0 (r ^ 2))) (Gc : ContinuousOn G (Set.Icc x0 (r ^ 2)))
    (Fd : ∀ x ∈ Set.Ioo x0 (r ^ 2), HasDerivAt F (F' x) x) (Gd : ∀ x ∈ Set.Ioo x0 (r ^ 2), HasDerivAt G (G' x) x)
    (h1 : c * r ^ 2 - et ≤ F (r ^ 2)) (h2 : F x0 ≤ G x0 + et) (h3 : ∀ x ∈ Set.Ioo x0 (r ^ 2), G' x ^ 2 ≤ 9 * K ^ 2)
    (h4 : ∀ x ∈ Set.Ioo x0 (r ^ 2), r * F' x ^ 2 ≤ K * G x + K ^ 2 * (r ^ 2 + x + et)) : c * r ^ 2 < 8 * G x0 := by
  by_contra hn
  push_neg at hn
  have r2 : 0 < r ^ 2 := by positivity
  have cr : c * r ^ 2 ≤ r ^ 2 := by nlinarith
  have Gb : ∀ x ∈ Set.Ioo x0 (r ^ 2), G x ≤ 4 * K * r ^ 2 := by
    intro x hx'
    have := mvt_le (f := G) (f' := G') (B := 3 * K) hx'.1 (Gc.mono (Set.Icc_subset_Icc_right hx'.2.le))
      (fun y hy => Gd y ⟨hy.1, hy.2.trans hx'.2⟩) (fun y hy => by
        have := h3 y ⟨hy.1, hy.2.trans hx'.2⟩
        exact le_of_sq_le_sq (by nlinarith) (by linarith) |> fun h => h)
    have a1 : 3 * K * (x - x0) ≤ 3 * K * r ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith [hx'.2]
    nlinarith
  have Fb : ∀ x ∈ Set.Ioo x0 (r ^ 2), F' x ≤ c / 2 := by
    intro x hx'
    have g := Gb x hx'
    have f := h4 x hx'
    have b1 : r * F' x ^ 2 ≤ r * (c / 2) ^ 2 := by
      have k1 : K * G x ≤ 4 * K ^ 2 * r ^ 2 := by nlinarith
      have k2 : K ^ 2 * (r ^ 2 + x + et) ≤ K ^ 2 * (3 * r ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith [hx'.2]
      have k3 : r * (32 * K ^ 2 * r) ≤ r * c ^ 2 := mul_le_mul_of_nonneg_left hK2 hr.le
      nlinarith
    have b2 := le_of_mul_le_mul_left b1 hr
    exact le_of_sq_le_sq b2 (by linarith)
  have := mvt_le hxr Fc Fd Fb
  have a2 : c / 2 * (r ^ 2 - x0) ≤ c / 2 * r ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
  have a3 : 0 < c * r ^ 2 := by positivity
  linarith

set_option maxHeartbeats 1600000 in
/-- Horizontal lower bound of G.14 from (G10), (G26), (G27), (G25), (G19), all at one torus and with the same error `e u²`. `P b g s` is
`P_d(b e, v = 0; g; s)`, `Dg = ∂_g P`, `Ds = ∂_s P` at `s = 0`, `k = 1/(4√2 τ)`. Constants `K, r` depend on `c0, C, k` only. -/
theorem core14 {P : ℝ → ℝ → ℝ → ℝ} {Dg Ds : ℝ → ℝ → ℝ} {p u w e c0 C k c K r : ℝ} (hu : 0 < u) (hw : 0 < w) (e0 : 0 ≤ e) (e1 : e ≤ 1)
    (hc0 : 0 < c0) (hC : 0 < C) (hk : 0 < k) (dc : c = min c0 1) (dK : K = 1 + (3 * C + 1) / k) (dr : r = c ^ 2 / (32 * K ^ 2))
    (hwr : w < r ^ 2 * u ^ 2) (hwe : C * w ≤ e * u ^ 2) (hs : 80 * e ≤ c * r ^ 2)
    (g10 : ∀ g, w ≤ g → g ≤ r ^ 2 * u ^ 2 → p + c0 * g - e * u ^ 2 ≤ P 0 g 0)
    (g26 : ∀ g, w ≤ g → g ≤ r ^ 2 * u ^ 2 → ∀ b, (b = u ∨ b = 2 * u) → P 0 g 0 - e * u ^ 2 ≤ P b g 0)
    (g27 : ∀ g, w ≤ g → g ≤ r ^ 2 * u ^ 2 → ∀ b s, (b = u ∧ s = 0 ∨ b = 2 * u ∧ s = u ∨ b = u ∧ s = r * u) →
      P b g 0 + s * Ds b g ≤ (P (2 * b) g 0 + P 0 g (2 * s)) / 2 + C * s ^ 2 + e * u ^ 2)
    (g25 : ∀ g, w ≤ g → g ≤ r ^ 2 * u ^ 2 → P (4 * u) g 0 ≤ p + C * ((4 * u) ^ 2 + g) + e * u ^ 2 ∧
      ∀ s, (s = 0 ∨ s = 2 * u ∨ s = 2 * (r * u)) → P 0 g s ≤ p + C * (s ^ 2 + g) + e * u ^ 2)
    (g19 : ∀ g, w ≤ g → g ≤ r ^ 2 * u ^ 2 → ∀ b, (b = u ∨ b = 2 * u) → k * b * Dg b g ^ 2 ≤ Ds b g)
    (dif : ∀ g, w ≤ g → g ≤ r ^ 2 * u ^ 2 → ∀ b, (b = u ∨ b = 2 * u) → HasDerivAt (fun g => P b g 0) (Dg b g) g) :
    p + c * r ^ 2 / 8 * u ^ 2 < P (2 * u) w 0 := by
  have u2 : 0 < u ^ 2 := by positivity
  have c0' : 0 < c := by rw [dc]; positivity
  have c1 : c ≤ 1 := by rw [dc]; exact min_le_right _ _
  have cc : c ≤ c0 := by rw [dc]; exact min_le_left _ _
  have q0 : 0 < (3 * C + 1) / k := by positivity
  have hK : 1 ≤ K := by rw [dK]; linarith
  have Kk : 3 * C + 1 ≤ K * k := by
    have : (3 * C + 1) / k ≤ K := by rw [dK]; linarith
    rwa [div_le_iff₀ hk] at this
  have r0 : 0 < r := by rw [dr]; positivity
  have r1 : r ≤ 1 := by rw [dr, div_le_one (by positivity)]; nlinarith
  have rr : r ^ 2 ≤ 1 := by nlinarith
  have hx0 : 0 < w / u ^ 2 := by positivity
  have hxr : w / u ^ 2 < r ^ 2 := by rwa [div_lt_iff₀ u2]
  have rng : ∀ x, w / u ^ 2 ≤ x → x ≤ r ^ 2 → w ≤ x * u ^ 2 ∧ x * u ^ 2 ≤ r ^ 2 * u ^ 2 := fun x h1 h2 =>
    ⟨by rwa [div_le_iff₀ u2] at h1, mul_le_mul_of_nonneg_right h2 u2.le⟩
  set F : ℝ → ℝ := fun x => (P u (x * u ^ 2) 0 - p) / u ^ 2
  set G : ℝ → ℝ := fun x => (P (2 * u) (x * u ^ 2) 0 - p) / u ^ 2
  have hF : ∀ x, P u (x * u ^ 2) 0 = p + F x * u ^ 2 := fun x => by simp only [F]; field_simp; ring
  have hG : ∀ x, P (2 * u) (x * u ^ 2) 0 = p + G x * u ^ 2 := fun x => by simp only [G]; field_simp; ring
  have der : ∀ b, (b = u ∨ b = 2 * u) → ∀ x, w / u ^ 2 ≤ x → x ≤ r ^ 2 →
      HasDerivAt (fun x => (P b (x * u ^ 2) 0 - p) / u ^ 2) (Dg b (x * u ^ 2)) x := by
    intro b hb x h1 h2
    obtain ⟨a1, a2⟩ := rng x h1 h2
    have := (((dif _ a1 a2 b hb).comp x ((hasDerivAt_id x).mul_const (u ^ 2))).sub_const p).div_const (u ^ 2)
    simp only [one_mul] at this
    rwa [mul_div_assoc, div_self u2.ne', mul_one] at this
  have lowF : ∀ x, w / u ^ 2 ≤ x → x ≤ r ^ 2 → c0 * x - 2 * e ≤ F x := by
    intro x h1 h2
    obtain ⟨a1, a2⟩ := rng x h1 h2
    have := g10 _ a1 a2; have := g26 _ a1 a2 u (Or.inl rfl); rw [hF] at this
    exact le_of_mul_le_mul_right (by nlinarith) u2
  have lowG : ∀ x, w / u ^ 2 ≤ x → x ≤ r ^ 2 → c0 * x - 2 * e ≤ G x := by
    intro x h1 h2
    obtain ⟨a1, a2⟩ := rng x h1 h2
    have := g10 _ a1 a2; have := g26 _ a1 a2 (2 * u) (Or.inr rfl); rw [hG] at this
    exact le_of_mul_le_mul_right (by nlinarith) u2
  have key := drift (F := F) (G := G) (F' := fun x => Dg u (x * u ^ 2)) (G' := fun x => Dg (2 * u) (x * u ^ 2)) (x0 := w / u ^ 2)
    (r := r) (c := c) (K := K) (et := 10 * e) hx0.le r0 hxr c0' c1 hK (by linarith)
    (by rw [dr]; apply le_of_eq; field_simp)
    (fun x hx => (der u (Or.inl rfl) x hx.1 hx.2).continuousAt.continuousWithinAt)
    (fun x hx => (der (2 * u) (Or.inr rfl) x hx.1 hx.2).continuousAt.continuousWithinAt)
    (fun x hx => der u (Or.inl rfl) x hx.1.le hx.2.le) (fun x hx => der (2 * u) (Or.inr rfl) x hx.1.le hx.2.le)
    ?_ ?_ ?_ ?_
  · have e' : P (2 * u) w 0 = p + G (w / u ^ 2) * u ^ 2 := by rw [← hG, div_mul_cancel₀ _ u2.ne']
    rw [e']; nlinarith [mul_lt_mul_of_pos_right key u2]
  · have := lowF (r ^ 2) hxr.le le_rfl
    nlinarith [mul_le_mul_of_nonneg_right cc (sq_nonneg r)]
  · have a := g27 w le_rfl hwr.le u 0 (Or.inl ⟨rfl, rfl⟩)
    have b := (g25 w le_rfl hwr.le).2 0 (Or.inl rfl)
    have l := lowG (w / u ^ 2) le_rfl hxr.le
    have e1' : P u w 0 = p + F (w / u ^ 2) * u ^ 2 := by rw [← hF, div_mul_cancel₀ _ u2.ne']
    have e2' : P (2 * u) w 0 = p + G (w / u ^ 2) * u ^ 2 := by rw [← hG, div_mul_cancel₀ _ u2.ne']
    rw [mul_zero, e1', e2'] at a
    have m : 0 ≤ c0 * (w / u ^ 2) := by positivity
    refine le_of_mul_le_mul_right ?_ u2
    have l' := mul_le_mul_of_nonneg_right l u2.le
    have m' : 0 ≤ c0 * (w / u ^ 2) * u ^ 2 := by positivity
    nlinarith
  · intro x hx
    obtain ⟨a1, a2⟩ := rng x hx.1.le hx.2.le
    have a := g27 _ a1 a2 (2 * u) u (Or.inr (Or.inl ⟨rfl, rfl⟩))
    obtain ⟨b1, b2⟩ := g25 _ a1 a2
    have b3 := b2 (2 * u) (Or.inr (Or.inl rfl))
    have b4 := g19 _ a1 a2 (2 * u) (Or.inr rfl)
    have l := lowG x hx.1.le hx.2.le
    rw [show 2 * (2 * u) = 4 * u by ring, hG] at a
    have x0' : 0 ≤ c0 * x := by have := hx0.trans hx.1; positivity
    have l' := mul_le_mul_of_nonneg_right (show -(2 * e) ≤ G x by linarith) u2.le
    have b5 := mul_le_mul_of_nonneg_left b4 hu.le
    set Y := Dg (2 * u) (x * u ^ 2) ^ 2
    have t1 : (k * Y) * (2 * u ^ 2) ≤ (6 * C + 2 * e) * (2 * u ^ 2) := by
      have := mul_le_mul_of_nonneg_left a2 hC.le; have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right rr u2.le) hC.le
      linarith
    have t2 := le_of_mul_le_mul_right t1 (by positivity)
    have t3 : k * Y ≤ k * (9 * K ^ 2) := by nlinarith [mul_le_mul_of_nonneg_left hK (show 0 ≤ K * k by linarith)]
    exact le_of_mul_le_mul_left t3 hk
  · intro x hx
    obtain ⟨a1, a2⟩ := rng x hx.1.le hx.2.le
    have a := g27 _ a1 a2 u (r * u) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have b3 := (g25 _ a1 a2).2 (2 * (r * u)) (Or.inr (Or.inr rfl))
    have b4 := g19 _ a1 a2 u (Or.inl rfl)
    have l := lowF x hx.1.le hx.2.le
    have lg := lowG x hx.1.le hx.2.le
    rw [hF, hG] at a
    have xp : 0 < x := hx0.trans hx.1
    have x0' : 0 ≤ c0 * x := by positivity
    have l' := mul_le_mul_of_nonneg_right (show -(2 * e) ≤ F x by linarith) u2.le
    have b5 := mul_le_mul_of_nonneg_left b4 (show 0 ≤ r * u by positivity)
    set Y := Dg u (x * u ^ 2) ^ 2
    have t1 : (k * (r * Y)) * u ^ 2 ≤ (G x / 2 + 3 * C * r ^ 2 + C * x / 2 + 4 * e) * u ^ 2 := by
      have := mul_nonneg e0 u2.le; linarith
    have t2 := le_of_mul_le_mul_right t1 u2
    have gk : -(2 * e) ≤ G x := by linarith
    have kK : 1 ≤ 2 * (K * k) := by nlinarith
    have t4 : G x / 2 ≤ k * (K * G x) + 2 * e * (K * k) := by nlinarith
    have KK : K * k ≤ K ^ 2 * k := by nlinarith [mul_le_mul_of_nonneg_left hK (show 0 ≤ K * k by linarith)]
    have t5 : 3 * C * r ^ 2 ≤ k * K ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg r)
    have t6 : C * x / 2 ≤ k * K ^ 2 * x := by nlinarith [mul_le_mul_of_nonneg_right (show C / 2 ≤ k * K ^ 2 by nlinarith) xp.le]
    have t7 : 2 * e * (K * k) + 4 * e ≤ k * K ^ 2 * (10 * e) := by nlinarith [mul_le_mul_of_nonneg_left KK e0, mul_le_mul_of_nonneg_left kK e0]
    refine le_of_mul_le_mul_left ?_ hk
    show k * (r * Y) ≤ k * (K * G x + K ^ 2 * (r ^ 2 + x + 10 * e))
    nlinarith

/-- the mixed lower bound of G.14 on scalars: `A = P⁺(b,v) - p`, given evenness and convexity in the two forms used.
`B` = excess at `(0,v)`, `B'` = excess at `(0,-v)`, `D` = excess at `(b/2,0)`; `x = |b|²`, `y = v²`. -/
theorem mixed {A B B' D x y ch cv Cv et : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hch : 0 < ch) (hcv : 0 < cv) (hCv : 0 < Cv)
    (e1 : B ≤ A) (e2 : D ≤ (A + B') / 2) (l1 : cv * y - et ≤ B) (l2 : ch * (x / 4) - et ≤ D) (u : B' ≤ Cv * y + et) (he : 0 ≤ et) :
    min (ch / 8) (min (cv / 2) (cv * ch / (8 * Cv))) * (x + y) - 3 * et ≤ A := by
  set k := min (ch / 8) (min (cv / 2) (cv * ch / (8 * Cv)))
  have k1 : k ≤ ch / 8 := min_le_left _ _
  have k2 : k ≤ cv / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have k3 : k ≤ cv * ch / (8 * Cv) := (min_le_right _ _).trans (min_le_right _ _)
  have k0 : 0 < k := by positivity
  by_cases h : 4 * Cv * y ≤ ch * x
  · have m1 : k * x ≤ ch / 8 * x := mul_le_mul_of_nonneg_right k1 hx
    have m2 : k * y ≤ cv * ch / (8 * Cv) * y := mul_le_mul_of_nonneg_right k3 hy
    have m3 : k * y ≤ cv / 2 * y := mul_le_mul_of_nonneg_right k2 hy
    nlinarith
  · push_neg at h
    have m1 : k * x ≤ cv / 2 * y := by
      have a1 : k * x ≤ cv * ch / (8 * Cv) * x := mul_le_mul_of_nonneg_right k3 hx
      have a2 : cv * ch / (8 * Cv) * x = cv / (8 * Cv) * (ch * x) := by ring
      have a3 : cv / (8 * Cv) * (ch * x) ≤ cv / (8 * Cv) * (4 * Cv * y) := mul_le_mul_of_nonneg_left h.le (by positivity)
      have a4 : cv / (8 * Cv) * (4 * Cv * y) = cv / 2 * y := by field_simp; ring
      linarith
    have m2 : k * y ≤ cv / 2 * y := mul_le_mul_of_nonneg_right k2 hy
    nlinarith

/-! ## G.5: from (H48), (G3) and the subgradient to (G8), large sides -/

/-- `p` is `p_R`, `pi` is `p_∞`, `pl` is `p_{ℓ,T}`, `w = R^{-1/2}`, `x = 1/R`, `e = 1/R+1/ℓ+1/T`. The constants are explicit and do not contain `C_y`. -/
theorem vertical {p pi pl : ℝ → ℝ} {μ v m mR w x e c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hw : 0 < w) (hx : w ^ 2 = x) (hxe : x ≤ e) (hx1 : x ≤ 1)
    (h48 : ∀ y ∈ ({v, w, -w} : Set ℝ), c * y ^ 2 - C * x ^ 2 ≤ p (μ + y) - p μ - mR * y ∧ p (μ + y) - p μ - mR * y ≤ C * y ^ 2)
    (g3 : ∀ y ∈ ({0, w, -w} : Set ℝ), |p (μ + y) - pi (μ + y)| ≤ C * x)
    (sub : ∀ y ∈ ({w, -w} : Set ℝ), pi μ + m * y ≤ pi (μ + y))
    (g3l : ∀ y ∈ ({0, v} : Set ℝ), |pl (μ + y) - p (μ + y)| ≤ C * e) :
    c / 2 * v ^ 2 - (9 * C ^ 2 / (2 * c) + 3 * C) * e ≤ pl (μ + v) - pl μ - m * v ∧
    pl (μ + v) - pl μ - m * v ≤ (C + c / 2) * v ^ 2 + (9 * C ^ 2 / (2 * c) + 3 * C) * e := by
  subst hx
  have a0 := abs_le.1 (g3 0 (by simp)); have a1 := abs_le.1 (g3 w (by simp)); have a2 := abs_le.1 (g3 (-w) (by simp))
  have b0 := abs_le.1 (g3l 0 (by simp)); have b1 := abs_le.1 (g3l v (by simp))
  have s1 := sub w (by simp); have s2 := sub (-w) (by simp)
  have u1 := (h48 w (by simp)).2; have u2 := (h48 (-w) (by simp)).2
  obtain ⟨v1, v2⟩ := h48 v (by simp)
  simp only [add_zero] at a0 b0
  have k1 : (m - mR) * w ≤ (3 * C * w) * w := by nlinarith only [a0.1, a0.2, a1.1, a1.2, s1, u1]
  have k2 : -(m - mR) * w ≤ (3 * C * w) * w := by nlinarith only [a0.1, a0.2, a2.1, a2.2, s2, u2]
  have k1' := le_of_mul_le_mul_right k1 hw
  have k2' := le_of_mul_le_mul_right k2 hw
  have k3 : |m - mR| ≤ 3 * C * w := abs_le.2 ⟨by linarith, k1'⟩
  have k4 : |(m - mR) * v| ≤ c / 2 * v ^ 2 + 9 * C ^ 2 / (2 * c) * w ^ 2 := by
    rw [abs_mul]
    have : |m - mR| * |v| ≤ 3 * C * w * |v| := mul_le_mul_of_nonneg_right k3 (abs_nonneg v)
    have e1 : c / 2 * v ^ 2 + 9 * C ^ 2 / (2 * c) * w ^ 2 - 3 * C * w * |v| = (c * |v| - 3 * C * w) ^ 2 / (2 * c) := by
      rw [← sq_abs v]; field_simp; ring
    have : 0 ≤ (c * |v| - 3 * C * w) ^ 2 / (2 * c) := by positivity
    linarith
  have k5 := abs_le.1 k4
  have x0 : 0 ≤ w ^ 2 := by positivity
  have z1 : 9 * C ^ 2 / (2 * c) * w ^ 2 ≤ 9 * C ^ 2 / (2 * c) * e := mul_le_mul_of_nonneg_left hxe (by positivity)
  have z2 : C * (w ^ 2) ^ 2 ≤ C * e := by
    apply mul_le_mul_of_nonneg_left _ hC.le; nlinarith only [hx1, hxe, x0]
  constructor <;> linarith [k5.1, k5.2, b0.1, b0.2, b1.1, b1.2]

/-! ## G.4: optimisation in the slope, tiling, two layers -/

/-- From `E ≥ e_L + μz - C₁μ²N - log 2` for `|μ| ≤ μ₁` to `(G5)` on the torus. -/
theorem charge {E eL z N C1 μ1 l2 : ℝ} (hN : 0 < N) (hC : 0 < C1) (hμ : 0 < μ1) (hz : |z| ≤ N / 2)
    (h : ∀ μ, |μ| ≤ μ1 → eL + μ * z - C1 * μ ^ 2 * N - l2 ≤ E) :
    eL + min (2 * μ1) (1 / (2 * C1)) / 2 * (z ^ 2 / N) - l2 ≤ E := by
  set c := min (2 * μ1) (1 / (2 * C1))
  have c0 : 0 < c := by positivity
  have c1 : c ≤ 2 * μ1 := min_le_left _ _
  have c2 : c * (2 * C1) ≤ 1 := by
    have := min_le_right (2 * μ1) (1 / (2 * C1)); rwa [le_div_iff₀ (by positivity)] at this
  have b : |c * z / N| ≤ μ1 := by
    rw [abs_div, abs_mul, abs_of_pos c0, abs_of_pos hN, div_le_iff₀ hN]
    calc c * |z| ≤ 2 * μ1 * (N / 2) := mul_le_mul c1 hz (abs_nonneg _) (by linarith)
      _ = μ1 * N := by ring
  have := h _ b
  have e1 : c * z / N * z - C1 * (c * z / N) ^ 2 * N = (c - C1 * c ^ 2) * (z ^ 2 / N) := by field_simp
  have e2 : c / 2 ≤ c - C1 * c ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_right e2 (show 0 ≤ z ^ 2 / N by positivity)
  linarith

/-- (G6) from the two-layer form of (G5): completing the square -/
theorem G6sq {v Z m a ν E e D : ℝ} (hm : 0 < m) (ha : 0 < a) (h : 2 * e + a / 2 * (Z ^ 2 / m) - D ≤ E) :
    v * (Z - (ν - 1) * m) - E ≤ -(2 * e) + v ^ 2 * m / (2 * a) + |v| * |ν - 1| * m + D := by
  have k : v ^ 2 * m / (2 * a) + a / 2 * (Z ^ 2 / m) - v * Z = (v * m - a * Z) ^ 2 / (2 * a * m) := by field_simp; ring
  have : 0 ≤ (v * m - a * Z) ^ 2 / (2 * a * m) := by positivity
  have k2 : -(v * (ν - 1)) ≤ |v| * |ν - 1| := by rw [← abs_mul]; exact neg_le_abs _
  nlinarith [mul_le_mul_of_nonneg_right k2 hm.le]

/-! ## G.10, Step 1: transfer matrices -/
section TM
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
theorem cs (u v : ι → ℝ) : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simp only [dotProduct, ← pow_two]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- sum of all entries of `(MᵀM)^k`: the free-end integral over `2k` slabs, up to the gluing cost -/
def tot (M : Matrix ι ι ℝ) (k : ℕ) : ℝ := (1 : ι → ℝ) ⬝ᵥ ((Mᵀ * M) ^ k *ᵥ 1)
omit [DecidableEq ι] in
theorem dpT (A : Matrix ι ι ℝ) (u v : ι → ℝ) : u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose]
theorem symP (M : Matrix ι ι ℝ) (k : ℕ) : ((Mᵀ * M) ^ k)ᵀ = (Mᵀ * M) ^ k := by
  rw [transpose_pow, transpose_mul, transpose_transpose]
theorem tot_add (M : Matrix ι ι ℝ) (i j : ℕ) : tot M (i + j) = ((Mᵀ * M) ^ i *ᵥ 1) ⬝ᵥ ((Mᵀ * M) ^ j *ᵥ 1) := by
  rw [tot, pow_add, ← mulVec_mulVec, dpT, symP]
theorem tot_add1 (M : Matrix ι ι ℝ) (i j : ℕ) :
    tot M (i + j + 1) = (M *ᵥ ((Mᵀ * M) ^ i *ᵥ 1)) ⬝ᵥ (M *ᵥ ((Mᵀ * M) ^ j *ᵥ 1)) := by
  rw [show i + j + 1 = i + (1 + j) by ring, tot_add, pow_add, pow_one, ← mulVec_mulVec, ← mulVec_mulVec, dpT, transpose_transpose]
theorem tot_logconvex (M : Matrix ι ι ℝ) (k : ℕ) : tot M (k + 1) ^ 2 ≤ tot M k * tot M (k + 2) := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [show 2 * j + 1 = j + (j + 1) by ring, show 2 * j = j + j by ring, show j + j + 2 = (j + 1) + (j + 1) by ring,
      tot_add, tot_add M j j, tot_add M (j + 1) (j + 1)]
    exact cs _ _
  · rw [show 2 * j + 1 + 1 = j + (j + 1) + 1 by ring, show 2 * j + 1 + 2 = (j + 1) + (j + 1) + 1 by ring,
      show 2 * j + 1 = j + j + 1 by ring, tot_add1, tot_add1 M j j, tot_add1 M (j + 1) (j + 1)]
    exact cs _ _
theorem tot_zero (M : Matrix ι ι ℝ) : tot M 0 = Fintype.card ι := by simp [tot, dotProduct]
/-- `∑_{ww'} M ≤ …`: `(∑M)² ≤ n · tot M 1` -/
theorem tot_one (M : Matrix ι ι ℝ) : (∑ i, ∑ j, M i j) ^ 2 ≤ Fintype.card ι * tot M 1 := by
  have h := cs (1 : ι → ℝ) (M *ᵥ 1)
  have e1 : (1 : ι → ℝ) ⬝ᵥ (M *ᵥ 1) = ∑ i, ∑ j, M i j := by simp [dotProduct, mulVec]
  have e2 : tot M 1 = (M *ᵥ 1) ⬝ᵥ (M *ᵥ 1) := by have := tot_add1 M 0 0; simpa using this
  rw [e1, ← e2] at h
  simpa [dotProduct] using h
/-- reflection inequality behind (G21): `(∑M)^{2k} ≤ n^{2k-1} · tot M k` for `k ≥ 1`, `∑M > 0`. With `n = 4^N` this is
`F(2ku) ≥ 2k F(u) - (2k-1) N log 4` before the gluing cost. -/
theorem reflect (M : Matrix ι ι ℝ) (hpos : 0 < ∑ i, ∑ j, M i j) (k : ℕ) :
    (∑ i, ∑ j, M i j) ^ (2 * (k + 1)) ≤ (Fintype.card ι : ℝ) ^ (2 * k + 1) * tot M (k + 1) := by
  set S := ∑ i, ∑ j, M i j
  set n : ℝ := ((Fintype.card ι : ℕ) : ℝ)
  have h1 : S ^ 2 ≤ n * tot M 1 := tot_one M
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  have n1 : 0 < n := by
    rcases n0.lt_or_eq with h | h
    · exact h
    · rw [← h] at h1; nlinarith
  have t1 : 0 < tot M 1 := by by_contra h; push_neg at h; nlinarith [mul_nonneg n0 (neg_nonneg.2 h)]
  have key : ∀ k, 0 < tot M (k + 1) ∧ tot M (k + 1) * tot M 1 ≤ n * tot M (k + 2) := by
    intro k
    induction k with
    | zero => refine ⟨t1, ?_⟩; have := tot_logconvex M 0; rw [tot_zero] at this; nlinarith [this]
    | succ k ih =>
      obtain ⟨p, i⟩ := ih
      have q : 0 < tot M (k + 2) := by by_contra h; push_neg at h; nlinarith [mul_pos p t1, mul_nonneg n0 (neg_nonneg.2 h)]
      refine ⟨q, ?_⟩
      have l := tot_logconvex M (k + 1)
      have l2 : tot M (k + 1) * (tot M (k + 2) * tot M 1) ≤ tot M (k + 1) * (n * tot M (k + 3)) := by
        calc tot M (k + 1) * (tot M (k + 2) * tot M 1) = tot M (k + 2) * (tot M (k + 1) * tot M 1) := by ring
          _ ≤ tot M (k + 2) * (n * tot M (k + 2)) := mul_le_mul_of_nonneg_left i q.le
          _ = n * tot M (k + 1 + 1) ^ 2 := by ring
          _ ≤ n * (tot M (k + 1) * tot M (k + 1 + 2)) := mul_le_mul_of_nonneg_left l n0
          _ = _ := by ring
      exact le_of_mul_le_mul_left l2 p
  induction k with
  | zero => simpa using h1
  | succ k ih =>
    have a := (key k).2
    calc S ^ (2 * (k + 1 + 1)) = S ^ (2 * (k + 1)) * S ^ 2 := by ring
      _ ≤ (n ^ (2 * k + 1) * tot M (k + 1)) * (n * tot M 1) := mul_le_mul ih h1 (by positivity) (mul_nonneg (by positivity) (key k).1.le)
      _ = n ^ (2 * k + 2) * (tot M (k + 1) * tot M 1) := by ring
      _ ≤ n ^ (2 * k + 2) * (n * tot M (k + 2)) := mul_le_mul_of_nonneg_left a (by positivity)
      _ = _ := by ring
omit [DecidableEq ι] in
/-- `Tr MᵀM = ∑M² ≥ n^{-2}(∑M)²` (before (G22)) -/
theorem traceTM (M : Matrix ι ι ℝ) : (∑ i, ∑ j, M i j) ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 * (Mᵀ * M).trace := by
  have e : (Mᵀ * M).trace = ∑ p : ι × ι, M p.2 p.1 ^ 2 := by
    simp [trace, Matrix.mul_apply, Fintype.sum_prod_type, pow_two]
  have h := cs (1 : ι × ι → ℝ) (fun p => M p.2 p.1)
  have e2 : ∑ i, ∑ j, M i j = ∑ p : ι × ι, M p.2 p.1 := by rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [e, e2]; simpa [dotProduct, Fintype.card_prod, pow_two] using h
end TM

/-- (G21): cutting and reflection give `|F(u) - u p_L| ≤ C`, with the same `p_L`, for every length -/
theorem G21 {F : ℕ → ℝ} {C p : ℝ} (sub : ∀ u v, 1 ≤ u → 1 ≤ v → F (u + v) ≤ F u + F v + C)
    (ref : ∀ n u, 1 ≤ n → 1 ≤ u → 2 * n * F u - 2 * n * C ≤ F (2 * n * u))
    (lim : Tendsto (fun u : ℕ => F u / u) atTop (𝓝 p)) (u : ℕ) (hu : 1 ≤ u) : u * p - C ≤ F u ∧ F u ≤ u * p + C := by
  have u0 : (0 : ℝ) < u := by exact_mod_cast hu
  have tn : Tendsto (fun n : ℕ => F (2 * (n + 1) * u) / ((2 * (n + 1) * u : ℕ) : ℝ)) atTop (𝓝 p) :=
    lim.comp (tendsto_atTop_mono (fun n => by
      show n ≤ 2 * (n + 1) * u
      exact le_trans (by omega : n ≤ 2 * (n + 1)) (Nat.le_mul_of_pos_right _ hu)) tendsto_id)
  have hC : ∀ n : ℕ, F ((n + 1) * u) ≤ (n + 1) * F u + n * C := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := sub ((n + 1) * u) u (by nlinarith) hu
      rw [show (n + 1 + 1) * u = (n + 1) * u + u by ring]; push_cast; linarith
  have C0 : 0 ≤ C := by
    have a := hC 1; have b := ref 1 u le_rfl hu
    norm_num at a b; linarith
  constructor
  · have : p ≤ (F u + C) / u := by
      refine le_of_tendsto tn (Eventually.of_forall fun n => ?_)
      have h := hC (2 * n + 1)
      rw [show (2 * n + 1 + 1) * u = 2 * (n + 1) * u by ring] at h
      rw [div_le_div_iff₀ (by positivity) u0]; push_cast at h ⊢
      nlinarith
    rw [le_div_iff₀ u0] at this; linarith
  · have : (F u - C) / u ≤ p := by
      refine ge_of_tendsto tn (Eventually.of_forall fun n => ?_)
      have h := ref (n + 1) u (by omega) hu
      rw [div_le_div_iff₀ u0 (by positivity)]; push_cast at h ⊢
      nlinarith
    rw [div_le_iff₀ u0] at this; linarith

/-! ## G.10, Step 4: absorption -/

/-- `S ≤ 1` for all states: terminal states have `S ≤ 1`; a rule bounds `S` by `¼ sup S` plus a small multiple of the sup, and the
order is well founded. No branch is counted.
The finiteness of the supremum () is not needed. -/
theorem absorb {α : Type*} (S : α → ℝ) (r : α → α → Prop) (wf : WellFounded r)
    (h : ∀ a, S a ≤ 1 ∨ ∃ (ex : Finset α) (w : α → ℝ) (b : α) (κ : ℝ), (∀ x ∈ ex, r x a ∧ 0 ≤ w x) ∧ ∑ x ∈ ex, w x ≤ 1 / 4 ∧ r b a ∧
      0 ≤ κ ∧ κ ≤ 1 / 4 ∧ S a ≤ (∑ x ∈ ex, w x * S x) + κ * S b) : ∀ a, S a ≤ 1 := by
  intro a
  induction a using wf.induction with
  | _ a ih =>
    rcases h a with h | ⟨ex, w, b, κ, h1, h2, h3, h4, h5, h6⟩
    · exact h
    · have : ∑ x ∈ ex, w x * S x ≤ ∑ x ∈ ex, w x := Finset.sum_le_sum fun x hx => by
        nlinarith [ih x (h1 x hx).1, (h1 x hx).2]
      nlinarith [ih b h3]

/-! ## Convexity along a ray: `a₀` may vary (G.18, D.16(i), D.0) -/

/-- (GP) and (G28) are stated for fixed `a₀`. In D.16(i) and G.18 one has `𝖺 = R^{-γ} = a₀(R) d^{-γ}`, `a₀(R) = (d/R)^γ → a₀`, not constant because
`d` is rounded. Convexity repairs this: `f_n` convex on `ℝ`, two-sided bounds at each fixed point, `t_n → 1`. -/
theorem ray {f : ℕ → ℝ → ℝ} (hc : ∀ n, ConvexOn ℝ Set.univ (f n)) {l L : ℝ}
    (low : ∀ e > 0, ∀ᶠ n in atTop, l - e ≤ f n 1) (up0 : ∀ᶠ n in atTop, f n 0 ≤ L) (up2 : ∀ᶠ n in atTop, f n 2 ≤ L)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 1)) : ∀ e > 0, ∀ᶠ n in atTop, l - e ≤ f n (t n) := by
  intro e he
  set A := |l| + |L| + 1
  have A0 : 0 < A := by positivity
  have hd : 0 < min (1 / 2) (e / (4 * A)) := by positivity
  filter_upwards [low (min (e / 4) 1) (by positivity), up0, up2, Metric.tendsto_nhds.1 ht _ hd] with n h1 h0 h2 h3
  rw [Real.dist_eq] at h3
  have d1 := h3.trans_le (min_le_left _ _); have d2 := h3.trans_le (min_le_right _ _)
  have m1 := min_le_left (e / 4) (1 : ℝ)
  rw [lt_div_iff₀ (by positivity)] at d2
  have la := neg_abs_le l; have la' := le_abs_self l; have La := le_abs_self L
  have dn := abs_nonneg (t n - 1)
  rcases le_total 1 (t n) with g | g
  · have t0 : 0 < t n := by linarith
    have := (hc n).2 (Set.mem_univ (t n)) (Set.mem_univ 0) (inv_nonneg.2 t0.le) (show 0 ≤ 1 - (t n)⁻¹ by
      rw [sub_nonneg]; exact inv_le_one_of_one_le₀ g) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, inv_mul_cancel₀ t0.ne'] at this
    have k : t n * f n 1 ≤ f n (t n) + (t n - 1) * f n 0 := by
      calc t n * f n 1 ≤ t n * ((t n)⁻¹ * f n (t n) + (1 - (t n)⁻¹) * f n 0) := mul_le_mul_of_nonneg_left this t0.le
        _ = _ := by field_simp
    rw [abs_of_nonneg (by linarith)] at d1 d2
    nlinarith [mul_le_mul_of_nonneg_left h1 t0.le, mul_le_mul_of_nonneg_left h0 (show 0 ≤ t n - 1 by linarith),
      mul_nonneg (show 0 ≤ t n - 1 by linarith) (abs_nonneg l), mul_nonneg (show 0 ≤ t n - 1 by linarith) (abs_nonneg L)]
  · rw [abs_of_nonpos (by linarith)] at d1 d2
    have s0 : 0 < 2 - t n := by linarith
    have := (hc n).2 (Set.mem_univ (t n)) (Set.mem_univ 2) (inv_nonneg.2 s0.le) (show 0 ≤ 1 - (2 - t n)⁻¹ by
      rw [sub_nonneg]; exact inv_le_one_of_one_le₀ (by linarith)) (by ring)
    simp only [smul_eq_mul] at this
    rw [show (2 - t n)⁻¹ * t n + (1 - (2 - t n)⁻¹) * 2 = 1 by field_simp; ring] at this
    have k : (2 - t n) * f n 1 ≤ f n (t n) + (1 - t n) * f n 2 := by
      calc (2 - t n) * f n 1 ≤ (2 - t n) * ((2 - t n)⁻¹ * f n (t n) + (1 - (2 - t n)⁻¹) * f n 2) := mul_le_mul_of_nonneg_left this s0.le
        _ = _ := by field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left h1 s0.le, mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - t n by linarith),
      mul_nonneg (show 0 ≤ 1 - t n by linarith) (abs_nonneg l), mul_nonneg (show 0 ≤ 1 - t n by linarith) (abs_nonneg L)]

/-! ## G.17: choice of `e`; G.20: last limit -/

/-- one `e ∈ (0,1/20]` for all `C₁ ≥ 0` and all `C₂ ≥ 1`: `(Ce)^ξ ≤ ½`, `C e C₁ ≤ C₁/8`, `C_σ(1+C₂)e^σ ≤ C₂/8` -/
theorem choose_e {C Cs σ ξ : ℝ} (hC : 0 < C) (hs : 0 < Cs) (hσ : 0 < σ) (hξ : 0 < ξ) : ∃ e, 0 < e ∧ e ≤ 1 / 20 ∧ (C * e) ^ ξ ≤ 1 / 2 ∧
    (∀ C1, 0 ≤ C1 → C * e * C1 ≤ C1 / 8) ∧ ∀ C2, 1 ≤ C2 → Cs * (1 + C2) * e ^ σ ≤ C2 / 8 := by
  have t1 : Tendsto (fun e : ℝ => (C * e) ^ ξ) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun e : ℝ => (C * e) ^ ξ) (𝓝 0) (𝓝 ((C * 0) ^ ξ)) :=
      Filter.Tendsto.rpow_const ((continuous_const.mul continuous_id).tendsto 0) (Or.inr hξ.le)
    rw [mul_zero, Real.zero_rpow hξ.ne'] at this; exact this.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun e : ℝ => e ^ σ) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun e : ℝ => e ^ σ) (𝓝 0) (𝓝 ((0 : ℝ) ^ σ)) := Filter.Tendsto.rpow_const (continuous_id.tendsto 0) (Or.inr hσ.le)
    rw [Real.zero_rpow hσ.ne'] at this; exact this.mono_left nhdsWithin_le_nhds
  have t3 : ∀ᶠ e : ℝ in 𝓝[>] 0, e < min (1 / 20) (1 / (8 * C)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (1 / 20) (1 / (8 * C)) by positivity)] with e he using he.2
  obtain ⟨e, h1, h2, h3, h0⟩ := ((t1.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
    ((t2.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / (16 * Cs) by positivity))).and (t3.and self_mem_nhdsWithin))).exists
  have h0 : 0 < e := h0
  refine ⟨e, h0, (h3.trans_le (min_le_left _ _)).le, h1, fun C1 h => ?_, fun C2 h => ?_⟩
  · have := (h3.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  · rw [le_div_iff₀ (by positivity)] at h2
    have : 0 ≤ e ^ σ := Real.rpow_nonneg h0.le _
    nlinarith [mul_nonneg hs.le this]

/-- the shell term is absorbed: `C_e D^{2+κ} log(2D) ≤ b D^{2+σ}` for large `D`, `κ < σ` -/
theorem shell {Ce κ σ b : ℝ} (hk : κ < σ) (hb : 0 < b) : ∀ᶠ D : ℝ in atTop, Ce * D ^ (2 + κ) * Real.log (2 * D) ≤ b * D ^ (2 + σ) := by
  have h : Tendsto (fun D : ℝ => Real.log (2 * D) / (2 * D) ^ (σ - κ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (sub_pos.2 hk)).tendsto_div_nhds_zero).comp (tendsto_id.const_mul_atTop two_pos)
  have c0 : 0 < b / ((|Ce| + 1) * 2 ^ (σ - κ)) := by positivity
  filter_upwards [h.eventually (ge_mem_nhds c0), eventually_ge_atTop 1] with D h1 h2
  have D0 : 0 < D := by linarith
  have l0 : 0 ≤ Real.log (2 * D) := Real.log_nonneg (by linarith)
  rw [div_le_iff₀ (by positivity), Real.mul_rpow two_pos.le D0.le] at h1
  have e1 : b / ((|Ce| + 1) * 2 ^ (σ - κ)) * (2 ^ (σ - κ) * D ^ (σ - κ)) = b * D ^ (σ - κ) / (|Ce| + 1) := by field_simp
  rw [e1, le_div_iff₀ (by positivity)] at h1
  have e2 : D ^ (2 + σ) = D ^ (2 + κ) * D ^ (σ - κ) := by rw [← Real.rpow_add D0]; ring_nf
  rw [e2]
  have p : 0 ≤ D ^ (2 + κ) := by positivity
  calc Ce * D ^ (2 + κ) * Real.log (2 * D) ≤ D ^ (2 + κ) * (Real.log (2 * D) * (|Ce| + 1)) := by
        nlinarith [mul_nonneg p l0, le_abs_self Ce, mul_nonneg (mul_nonneg p l0) (show 0 ≤ |Ce| + 1 - Ce by linarith [le_abs_self Ce])]
    _ ≤ D ^ (2 + κ) * (b * D ^ (σ - κ)) := mul_le_mul_of_nonneg_left h1 p
    _ = _ := by ring

/-- last step of G.20 for one cube: the left side does not depend on `e` -/
theorem last_e {X q C : ℝ} (hC : 0 ≤ C) (h : ∀ e, 0 < e → e ≤ 1 / 20 → X ≤ q + C * e) : X ≤ q := by
  refine le_of_forall_pos_le_add fun d hd => ?_
  have := h (min (1 / 20) (d / (C + 1))) (by positivity) (min_le_left _ _)
  have k := min_le_right (1 / 20) (d / (C + 1))
  have : C * min (1 / 20) (d / (C + 1)) ≤ C * (d / (C + 1)) := mul_le_mul_of_nonneg_left k hC
  have : C * (d / (C + 1)) ≤ d := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- two families of sides give the same density: each `q_j` of one is at most the limit of the other (note after D.16) -/
theorem same_q {X : Type*} {a b : ℕ → X → ℝ} {qa qb : X → ℝ} (ha : ∀ z, Tendsto (fun j => a j z) atTop (𝓝 (qa z)))
    (hb : ∀ z, Tendsto (fun j => b j z) atTop (𝓝 (qb z))) (h1 : ∀ j ≥ 1, ∀ z, a j z ≤ qb z) (h2 : ∀ j ≥ 1, ∀ z, b j z ≤ qa z) : qa = qb :=
  funext fun z => le_antisymm (le_of_tendsto (ha z) ((eventually_ge_atTop 1).mono fun j hj => h1 j hj z))
    (le_of_tendsto (hb z) ((eventually_ge_atTop 1).mono fun j hj => h2 j hj z))

end FHG.Fin
#print axioms FHG.Fin.drift
#print axioms FHG.Fin.core14
#print axioms FHG.Fin.mixed
#print axioms FHG.Fin.vertical
#print axioms FHG.Fin.charge
#print axioms FHG.Fin.G6sq
#print axioms FHG.Fin.reflect
#print axioms FHG.Fin.traceTM
#print axioms FHG.Fin.G21
#print axioms FHG.Fin.absorb
#print axioms FHG.Fin.ray
#print axioms FHG.Fin.choose_e
#print axioms FHG.Fin.shell
#print axioms FHG.Fin.last_e
#print axioms FHG.Fin.same_q
