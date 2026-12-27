/-
FH.Y_GCite: Theorems G.14, G.17 from corrected `Facts`, `F4b`. The proofs are those of FH.G_Cite2, G_Cite3, U_GCite, U_G17.
No axioms, no `sorry`.
-/
import FH.U_G17
import FH.U_G9
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR.U.Y
open FH FHG
set_option linter.unusedSectionVars false
variable [Item3]
variable {rk : FHG.RankRule} {M : Model} {F : Fix3} {q : Par}

/-- the facts of `FHG.Facts14`, with (G19) and the smoothness in the pin rate only for fields `0 < b ≤ C_y d^{-γ}`, where `Z_d > 0` is known (Theorem G.9).
The old form asks them for every `b`, also where `Z_d` may vanish and `log` has no derivative. -/
structure Facts14 (M : Model) (F : Fix3) (q : Par) (μ m : ℝ) (d J : ℕ) (Cy : ℝ) : Prop where
  g19 : ∀ e hor b g, UE e hor → 0 < b → b ≤ Cy * (d : ℝ) ^ (-F.γ) → G11 F d g → (4 * Real.sqrt 2 * M.τ)⁻¹ * b * deriv (fun g => Pd M q μ m d J (fe e hor b 0) g) g ^ 2 ≤
    deriv (fun s => Pd M q μ m d J (fe e hor b s) g) 0
  dif : ∀ e hor b g, UE e hor → 0 < b → b ≤ Cy * (d : ℝ) ^ (-F.γ) → G11 F d g → DifferentiableAt ℝ (fun g => Pd M q μ m d J (fe e hor b 0) g) g
  pin : ∀ v, Pd M q μ m d J { v := v } 0 ≤ Pd M q μ m d J { v := v } (wd F d)
  hor : ∀ (y : Fld) g, y.s = 0 → Pd M q μ m d J y g = Pd M q μ m d J { y with hor := true } g
  cvx : ConvexOn ℝ Set.univ (Pp M F q μ m d J)
  even : ∀ z, Pp M F q μ m d J ![-z 0, -z 1, z 2] = Pp M F q μ m d J z
/-- NAMED. What is left of `Facts`: the pin raises the pressure at `b = 0`; `log Z_d^+` is convex in `(b,v)` and even in `b`. The rest follows from (G19) (`Id19`) and `Z_d > 0` (G.9). -/
def Facts (rk : FHG.RankRule) (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ s₀ CK μ m (d J : ℕ), 0 < CK → 4 ≤ d →
  Hyp9 rk M F q s₀ CK μ m d J → PotOkM q.ε₀ (Pref M F q μ d) → (∀ v, Pd M q μ m d J { v := v } 0 ≤ Pd M q μ m d J { v := v } (wd F d)) ∧
    ConvexOn ℝ Set.univ (Pp M F q μ m d J) ∧ ∀ z, Pp M F q μ m d J ![-z 0, -z 1, z 2] = Pp M F q μ m d J z
/-- (G19) and smoothness from `Id19` where the trace is positive -/
theorem facts14 (h19 : Id19 M) (hM : 0 < M.τ) (hF : Adm3 F) (hτ : F.X.P₀.τ = M.τ) (hε : 0 < q.ε) {μ m Cy : ℝ} {d J : ℕ} (hd : 4 ≤ d) (hJ : TorOk F d J)
    (hZ : ∀ g y, G11 F d g → y.nm ≤ Cy * (d : ℝ) ^ (-F.γ) → 0 < M.Zex q.ε μ (2 * m) d J y g)
    (h : (∀ v, Pd M q μ m d J { v := v } 0 ≤ Pd M q μ m d J { v := v } (wd F d)) ∧
      ConvexOn ℝ Set.univ (Pp M F q μ m d J) ∧ ∀ z, Pp M F q μ m d J ![-z 0, -z 1, z 2] = Pp M F q μ m d J z) : Facts14 M F q μ m d J Cy := by
  obtain ⟨C, -, h19⟩ := h19
  obtain ⟨i1, i2, -⟩ := h19 F q hF hτ hε μ m d J hd hJ
  have gp : ∀ g, G11 F d g → 0 < g := fun g hg => (Real.exp_pos _).trans_le hg.1
  have nmb : ∀ (e : ℝ × ℝ) hor b, UE e hor → 0 < b → (fe e hor b 0).nm = b := fun e hor b hU hb => by
    unfold Fld.nm fe
    rw [show (b * e.1) ^ 2 + (b * e.2) ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = b ^ 2 * (e.1 ^ 2 + e.2 ^ 2) by ring, hU.1, mul_one, Real.sqrt_sq hb.le]
  refine ⟨fun e hor b g hU hb hb' hg => ?_, fun e hor b g hU hb hb' hg => ?_, h.1, fun y g hy => ?_, h.2.1, h.2.2⟩
  · have a := (i1 (b * e.1) (b * e.2) 0 hor g (gp g hg) (hZ g (fe e hor b 0) hg (by rw [nmb e hor b hU hb]; exact hb'))).2.2
    change _ ≤ deriv (fun s => Pd M q μ m d J ⟨b * e.1, b * e.2, 0, s, hor⟩ g) 0
    rw [a]
    change (4 * Real.sqrt 2 * M.τ)⁻¹ * b * deriv (fun g => Pd M q μ m d J ⟨b * e.1, b * e.2, 0, 0, hor⟩ g) g ^ 2 ≤ _
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have s2 : 0 < Real.sqrt 2 := by positivity
    have e0 : (Real.sqrt 2)⁻¹ ≤ (if hor then e.1 else e.2) := hU.2
    have e1 : (if hor then b * e.1 else b * e.2) = b * (if hor then e.1 else e.2) := by split <;> rfl
    have e2 : b * (Real.sqrt 2)⁻¹ ≤ Real.sinh (if hor then b * e.1 else b * e.2) := by
      rw [e1]
      have x1 := mul_le_mul_of_nonneg_left e0 hb.le
      exact x1.trans (Real.self_le_sinh_iff.2 (le_trans (by positivity) x1))
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) e2
    field_simp
  · exact (i1 (b * e.1) (b * e.2) 0 hor g (gp g hg) (hZ g (fe e hor b 0) hg (by rw [nmb e hor b hU hb]; exact hb'))).1
  · obtain ⟨b1, b2, v, s, hor⟩ := y
    simp only at hy; subst hy
    cases hor
    · exact (i2 b1 b2 v g).symm
    · rfl

set_option maxHeartbeats 1200000 in
/-- horizontal lower bound on one torus -/
theorem hor14 {μ m Cy : ℝ} {d J : ℕ} (hd : 1 ≤ d) (hf : Facts14 M F q μ m d J Cy) {p u e2 c0 c1 C12 C13 k T E c K r : ℝ} {e : ℝ × ℝ} {hor : Bool}
    (hU : UE e hor) (hu : 0 < u) (hc0 : 0 < c0) (h12 : 0 < C12) (h13 : 0 < C13) (dk : k = (4 * Real.sqrt 2 * M.τ)⁻¹) (hk : 0 < k)
    (dc : c = min c0 1) (dK : K = 1 + (3 * (C12 + C13) + 1) / k) (dr : r = c ^ 2 / (32 * K ^ 2)) (E0 : 0 ≤ E) (E1 : E ≤ 1) (Er : 80 * E ≤ c * r ^ 2)
    (w1 : wd F d < r ^ 2 * u ^ 2) (w2 : (C12 + C13) * wd F d ≤ E * u ^ 2) (T1 : T / d ≤ E / 2 * u ^ 2) (T2 : 1 ≤ T)
    (he2 : C13 * e2 ≤ E / 16) (s1 : 4 * u ≤ c1) (s2 : 3 * u ≤ Cy * (d : ℝ) ^ (-F.γ)) (s3 : r ^ 2 * u ^ 2 ≤ 1) (s4 : r ^ 2 * u ^ 2 ≤ 2 * (d : ℝ) ^ (-F.γ)) (r1 : r ≤ 1)
    (g6 : ∀ g, 0 ≤ g → g ≤ 1 → p + c0 * g - T / d ≤ Pd M q μ m d J Fld.zero g)
    (g12 : ∀ (y : Fld) g, wd F d ≤ g → g ≤ 1 → Real.sqrt (y.b1 ^ 2 + y.b2 ^ 2) ≤ c1 → |y.s| ≤ c1 → y.v = 0 →
      Pd M q μ m d J y g ≤ p + C12 * (y.b1 ^ 2 + y.b2 ^ 2 + y.v ^ 2 + y.s ^ 2 + g) + T / d)
    (g13 : ∀ b g s, Real.sqrt (b ^ 2 + s ^ 2) ≤ Cy * (d : ℝ) ^ (-F.γ) → G11 F d g →
      let P := fun b s => Pd M q μ m d J (fe e hor b s) g
      P 0 0 - C13 * e2 * b ^ 2 - (d : ℝ)⁻¹ ≤ P b 0 ∧
      P b 0 + s * deriv (P b) 0 ≤ (P (2 * b) 0 + P 0 (2 * s)) / 2 + C13 * s ^ 2 + C13 * e2 * (b ^ 2 + s ^ 2) + (d : ℝ)⁻¹) :
    p + c * r ^ 2 / 8 * u ^ 2 < Pd M q μ m d J (fe e hor (2 * u) 0) (wd F d) := by
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have w0 : 0 < wd F d := Real.exp_pos _
  have r0 : 0 < r := by
    have : 0 < c := by rw [dc]; positivity
    have : 0 < K := by rw [dK]; positivity
    rw [dr]; positivity
  have u2 : 0 < u ^ 2 := by positivity
  have T3 : (d : ℝ)⁻¹ ≤ E / 2 * u ^ 2 := by
    refine le_trans ?_ T1; rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right T2 d0.le
  have rng : ∀ g, wd F d ≤ g → g ≤ r ^ 2 * u ^ 2 → G11 F d g := fun g h1 h2 => ⟨h1, h2.trans s4⟩
  have rad : ∀ b s : ℝ, b ^ 2 + s ^ 2 ≤ (3 * u) ^ 2 → Real.sqrt (b ^ 2 + s ^ 2) ≤ Cy * (d : ℝ) ^ (-F.γ) := fun b s h =>
    ((Real.sqrt_le_sqrt h).trans (Real.sqrt_sq (by linarith)).le).trans s2
  have er2 : ∀ X, 0 ≤ X → X ≤ 5 * u ^ 2 → C13 * e2 * X ≤ E / 2 * u ^ 2 := by
    intro X h0 h1
    have a1 := mul_le_mul_of_nonneg_right he2 h0
    have a2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ E / 16 by linarith)
    have a3 := mul_nonneg E0 u2.le
    linarith
  have nb : ∀ b s : ℝ, (fe e hor b s).b1 ^ 2 + (fe e hor b s).b2 ^ 2 = b ^ 2 := by
    intro b s; simp only [fe]; have := hU.1; calc (b * e.1) ^ 2 + (b * e.2) ^ 2 = b ^ 2 * (e.1 ^ 2 + e.2 ^ 2) := by ring
      _ = _ := by rw [this, mul_one]
  have hz : ∀ g, Pd M q μ m d J (fe e hor 0 0) g = Pd M q μ m d J Fld.zero g := by
    intro g; rw [hf.hor _ g rfl]; simp [fe, Fld.zero]
  have mc : ∀ X, 0 ≤ X → C12 * X ≤ (C12 + C13) * X := fun X h => mul_le_mul_of_nonneg_right (by linarith) h
  refine Fin.core14 (P := fun b g s => Pd M q μ m d J (fe e hor b s) g) (Dg := fun b g => deriv (fun g => Pd M q μ m d J (fe e hor b 0) g) g)
    (Ds := fun b g => deriv (fun s => Pd M q μ m d J (fe e hor b s) g) 0) (C := C12 + C13) (k := k) (e := E) (K := K) (c0 := c0)
    hu w0 E0 E1 hc0 (by linarith) hk dc dK dr w1 w2 Er ?_ ?_ ?_ ?_ ?_ ?_
  · intro g h1 h2
    have := g6 g (w0.le.trans h1) (h2.trans s3)
    show _ ≤ Pd M q μ m d J (fe e hor 0 0) g
    rw [hz]; linarith [mul_nonneg E0 u2.le]
  · intro g h1 h2 b hb
    have hb2 : b ^ 2 ≤ 4 * u ^ 2 := by rcases hb with rfl | rfl <;> nlinarith
    have := (g13 b g 0 (rad _ _ (by nlinarith)) (rng g h1 h2)).1
    have := er2 (b ^ 2) (sq_nonneg _) (by linarith)
    show Pd M q μ m d J (fe e hor 0 0) g - _ ≤ Pd M q μ m d J (fe e hor b 0) g
    linarith
  · intro g h1 h2 b s hb
    have ru : (r * u) ^ 2 ≤ u ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_left u2.le (by nlinarith)
    have hb2 : b ^ 2 + s ^ 2 ≤ 5 * u ^ 2 := by rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith
    have a1 := (g13 b g s (rad _ _ (by nlinarith)) (rng g h1 h2)).2
    have a2 := er2 (b ^ 2 + s ^ 2) (by positivity) hb2
    have a3 : C13 * s ^ 2 ≤ (C12 + C13) * s ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)
    linarith
  · intro g h1 h2
    have g0 : 0 ≤ g := w0.le.trans h1
    have c10 : 0 < c1 := by linarith
    refine ⟨?_, fun s hs => ?_⟩
    · have a := g12 (fe e hor (4 * u) 0) g h1 (h2.trans s3) (by rw [nb, Real.sqrt_sq (by linarith)]; exact s1) (by simp [fe, c10.le]) rfl
      rw [nb] at a; simp only [fe] at a ⊢
      have := mc ((4 * u) ^ 2 + g) (by positivity)
      linarith [mul_nonneg E0 u2.le]
    · have hs' : |s| ≤ c1 := by
        have ruu : r * u ≤ u := mul_le_of_le_one_left hu.le r1
        have : 0 < r * u := by positivity
        rcases hs with rfl | rfl | rfl <;> rw [abs_of_nonneg (by linarith)] <;> linarith
      have a := g12 (fe e hor 0 s) g h1 (h2.trans s3) (by rw [nb]; simp [c10.le]) hs' rfl
      rw [nb] at a; simp only [fe] at a ⊢
      have := mc (s ^ 2 + g) (by positivity)
      linarith [mul_nonneg E0 u2.le]
  · intro g h1 h2 b hb
    rw [dk]
    exact hf.g19 e hor b g hU (by rcases hb with rfl | rfl <;> linarith) (by refine le_trans ?_ s2; rcases hb with rfl | rfl <;> linarith) (rng g h1 h2)
  · intro g h1 h2 b hb
    exact (hf.dif e hor b g hU (by rcases hb with rfl | rfl <;> linarith) (by refine le_trans ?_ s2; rcases hb with rfl | rfl <;> linarith) (rng g h1 h2)).hasDerivAt

set_option maxHeartbeats 1600000 in
/-- horizontal lower bound for `Z_d^+` on one torus, all smallness conditions shown -/
theorem horT {μ m Cy : ℝ} {d J : ℕ} (hd : 1 ≤ d) (ff : Facts14 M F q μ m d J Cy) {p a b x y e2 c0 c1 C12 C13 k T E c K r ch : ℝ}
    (ha : 0 < a) (hb : 0 < b) (b2 : b ^ 2 = x ^ 2 + y ^ 2) (hc0 : 0 < c0) (h12 : 0 < C12) (h13 : 0 < C13) (dk : k = (4 * Real.sqrt 2 * M.τ)⁻¹) (hk : 0 < k)
    (dc : c = min c0 1) (dK : K = 1 + (3 * (C12 + C13) + 1) / k) (dr : r = c ^ 2 / (32 * K ^ 2)) (E0 : 0 ≤ E) (E1 : E ≤ 1) (Er : 80 * E ≤ c * r ^ 2)
    (dch : ch = c * r ^ 2 / 32) (hr : 0 < r) (hrl : r ≤ 1) (hT : 1 ≤ T) (lw : wd F d ≤ (d : ℝ)⁻¹)
    (p2 : 32 * T * (d : ℝ)⁻¹ ≤ E * b ^ 2 * a ^ 2) (p4 : 16 * (C12 + C13) * (d : ℝ)⁻¹ ≤ E * b ^ 2 * a ^ 2) (p3 : (d : ℝ)⁻¹ ≤ r ^ 2 * b ^ 2 / 32 * a ^ 2)
    (q8 : a ^ 2 * b ^ 2 ≤ 1) (q9 : a ^ 2 * b ^ 2 ≤ (d : ℝ) ^ (-F.γ)) (qc : a * b ≤ c1) (qr : a * b ≤ Cy * (d : ℝ) ^ (-F.γ)) (he2 : C13 * e2 ≤ E / 16)
    (g6 : ∀ g, 0 ≤ g → g ≤ 1 → p + c0 * g - T / d ≤ Pd M q μ m d J Fld.zero g)
    (g12 : ∀ (y : Fld) g, wd F d ≤ g → g ≤ 1 → Real.sqrt (y.b1 ^ 2 + y.b2 ^ 2) ≤ c1 → |y.s| ≤ c1 → y.v = 0 →
      Pd M q μ m d J y g ≤ p + C12 * (y.b1 ^ 2 + y.b2 ^ 2 + y.v ^ 2 + y.s ^ 2 + g) + T / d)
    (g13 : ∀ e hor, UE e hor → ∀ b g s, Real.sqrt (b ^ 2 + s ^ 2) ≤ Cy * (d : ℝ) ^ (-F.γ) → G11 F d g →
      let P := fun b s => Pd M q μ m d J (fe e hor b s) g
      P 0 0 - C13 * e2 * b ^ 2 - (d : ℝ)⁻¹ ≤ P b 0 ∧
      P b 0 + s * deriv (P b) 0 ≤ (P (2 * b) 0 + P 0 (2 * s)) / 2 + C13 * s ^ 2 + C13 * e2 * (b ^ 2 + s ^ 2) + (d : ℝ)⁻¹)
    (near : ∀ w : Fin 3 → ℝ, sq3 w ≤ a ^ 2 * b ^ 2 → |Pd M q μ m d J (Fld.of w) (wd F d) - Pp M F q μ m d J w| ≤ (d : ℝ)⁻¹) :
    p + ch * (a ^ 2 * b ^ 2 / 4) - (d : ℝ)⁻¹ ≤ Pp M F q μ m d J ![a * x / 2, a * y / 2, 0] := by
  obtain ⟨e, hor, s, hs, hU, hx, hy⟩ := dir x y b hb b2
  obtain ⟨u, du⟩ : ∃ u, u = a * b / 4 := ⟨_, rfl⟩
  have hu : 0 < u := by rw [du]; positivity
  have hab : 0 < a * b := by positivity
  have u2 : u ^ 2 = a ^ 2 * b ^ 2 / 16 := by rw [du]; ring
  have ru : r ^ 2 * u ^ 2 ≤ u ^ 2 := mul_le_of_le_one_left (sq_nonneg u) (by nlinarith only [hr, hrl])
  have pab : 0 < a ^ 2 * b ^ 2 := by positivity
  have x1 : wd F d < r ^ 2 * u ^ 2 := by
    rw [u2]; have : 0 < r ^ 2 * b ^ 2 * a ^ 2 := by positivity
    linarith only [this, lw, p3]
  have x2 : (C12 + C13) * wd F d ≤ E * u ^ 2 := by
    rw [u2]; have := mul_le_mul_of_nonneg_left lw (show 0 ≤ C12 + C13 by linarith only [h12, h13]); linarith only [this, p4]
  have x3 : T / d ≤ E / 2 * u ^ 2 := by rw [u2, div_eq_mul_inv]; linarith only [p2]
  have key := hor14 (M := M) (F := F) (q := q) (μ := μ) (m := m) (J := J) hd ff (p := p) (u := u) (e2 := e2) (c0 := c0) (c1 := c1) (C12 := C12)
    (C13 := C13) (k := k) (T := T) (E := E) (c := c) (K := K) (r := r) (Cy := Cy) (e := e) (hor := hor) hU hu hc0 h12 h13 dk hk dc dK dr E0 E1 Er
    x1 x2 x3 hT he2 (by rw [du]; linarith only [qc]) (by rw [du]; linarith only [qr, hab])
    (by linarith only [u2, ru, q8, pab]) (by linarith only [u2, ru, q9, pab]) hrl g6 g12 (g13 e hor hU)
  have fx : Pd M q μ m d J (fe e hor (2 * u) 0) (wd F d) = Pd M q μ m d J (Fld.of ![2 * u * e.1, 2 * u * e.2, 0]) (wd F d) := by
    rw [ff.hor _ _ rfl]; simp [fe, Fld.of]
  have pt : Pp M F q μ m d J ![2 * u * e.1, 2 * u * e.2, 0] = Pp M F q μ m d J ![a * x / 2, a * y / 2, 0] := by
    rcases hs with rfl | rfl
    · congr 1; rw [hx, hy, du]; ext i; fin_cases i <;> simp <;> ring
    · rw [← ff.even]; congr 1; rw [hx, hy, du]; ext i; fin_cases i <;> simp <;> ring
  have x4 := near ![2 * u * e.1, 2 * u * e.2, 0] (by
    rw [sq3_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have e1 : (2 * u * e.1) ^ 2 + (2 * u * e.2) ^ 2 + 0 ^ 2 = 4 * u ^ 2 * (e.1 ^ 2 + e.2 ^ 2) := by ring
    rw [e1, hU.1, u2]; linarith only [pab])
  rw [← fx, pt] at x4
  have x5 := (abs_le.1 x4).2
  have x6 : c * r ^ 2 / 8 * u ^ 2 = ch * (a ^ 2 * b ^ 2 / 4) := by rw [u2, dch]; ring
  linarith only [x5, x6, key]
set_option maxHeartbeats 3000000 in
theorem G14_of (hM : M.Ok) (h5 : G_5 M) (h6 : G_6 M) (h9 : G_9 rk M) (h12 : G_12 M) (h13 : G_13 rk M) (h19 : Id19 M) (hf : Facts rk M) (hA : A1at rk M) : G_14 rk M := by
  intro h
  have τ0 := hM.pos.1
  obtain ⟨c5, hc5, C5, hC5, v0, hv0, g5⟩ := h5 h
  obtain ⟨c0, hc0, C6, hC6, g6⟩ := h6 h
  obtain ⟨C9, hC9, g9⟩ := h9
  obtain ⟨c1, hc1, C12, hC12, g12⟩ := h12 h
  obtain ⟨C13, hC13, g13⟩ := h13
  obtain ⟨k, dk⟩ : ∃ k, k = (4 * Real.sqrt 2 * M.τ)⁻¹ := ⟨_, rfl⟩
  have hk : 0 < k := by rw [dk]; positivity
  obtain ⟨c, dc⟩ : ∃ c, c = min c0 1 := ⟨_, rfl⟩
  have hc : 0 < c := by rw [dc]; positivity
  have hcl : c ≤ 1 := by rw [dc]; exact min_le_right _ _
  obtain ⟨K, dK⟩ : ∃ K, K = 1 + (3 * (C12 + C13) + 1) / k := ⟨_, rfl⟩
  have hK : 1 ≤ K := by rw [dK]; have : 0 < (3 * (C12 + C13) + 1) / k := by positivity
                        linarith
  obtain ⟨r, dr⟩ : ∃ r, r = c ^ 2 / (32 * K ^ 2) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [dr]; positivity
  have hrl : r ≤ 1 := by rw [dr, div_le_one (by positivity)]; nlinarith
  obtain ⟨E, dE⟩ : ∃ E, E = min 1 (c * r ^ 2 / 80) := ⟨_, rfl⟩
  have hE : 0 < E := by rw [dE]; positivity
  have hE1 : E ≤ 1 := by rw [dE]; exact min_le_left _ _
  have hE2 : 80 * E ≤ c * r ^ 2 := by have : E ≤ c * r ^ 2 / 80 := by rw [dE]; exact min_le_right _ _
                                      linarith
  obtain ⟨ch, dch⟩ : ∃ ch, ch = c * r ^ 2 / 32 := ⟨_, rfl⟩
  have hch : 0 < ch := by rw [dch]; positivity
  refine ⟨_, ellk hch hc5 hC12, C12, hC12, E / (16 * C13), by positivity, fun θ t0 t1 => ?_⟩
  obtain ⟨T5, hT5, g5⟩ := g5 θ t0 t1
  obtain ⟨T6, hT6, g6⟩ := g6 θ t0 t1
  obtain ⟨T12, hT12, g12⟩ := g12 θ t0 t1
  refine ⟨T12 + C12 + 1, by positivity, fun F hF hθ hτ s₀ => ?_⟩
  obtain ⟨t5, g5⟩ := g5 F hF hθ hτ
  obtain ⟨t6, g6⟩ := g6 F hF hθ hτ
  obtain ⟨CK9, hCK9, t9, g9⟩ := g9 F hF hτ s₀
  obtain ⟨t12, g12⟩ := g12 F hF hθ hτ
  obtain ⟨CK13, hCK13, t13, g13⟩ := g13 F hF hτ s₀
  obtain ⟨tf, hf⟩ := hf F hF hτ
  obtain ⟨tA, dA, hA⟩ := hA F hF hτ s₀ (max CK9 CK13) (lt_max_of_lt_left hCK9)
  have UP : ∀ Cy > 0, ∃ d0 : ℝ, ∀ q : Par, q.Ok F (((t5.sup t6).sup (t9.sup t12)).sup t13) → ∀ L₁ μ m (d J R : ℕ), d0 ≤ d →
      Set14 rk M F q h s₀ (max CK9 CK13) L₁ μ m d J R → ∀ z, n3 z ≤ Cy * (d : ℝ) ^ (-F.γ) →
      |Pd M q μ m d J (Fld.of z) (wd F d) - Pp M F q μ m d J z| ≤ (d : ℝ)⁻¹ ∧
      Pp M F q μ m d J z ≤ (prm M F q μ m).p + C12 * sq3 z + (T12 + C12 + 1) / d + C12 * brk F q L₁ d ∧
      Pd M q μ m d J (Fld.of z) (wd F d) ≤ (prm M F q μ m).p + C12 * sq3 z + (T12 + C12 + 1) / d + C12 * brk F q L₁ d := by
    intro Cy hCy
    obtain ⟨d12, g12⟩ := g12 Cy hCy
    obtain ⟨d9, g9⟩ := g9 Cy hCy 1
    obtain ⟨dl, dl1, hl⟩ := large hF.ok hCy hc1
    refine ⟨max (d12 : ℝ) (max (d9 : ℝ) dl), fun q hq L₁ μ m d J R hd hs z hz => ?_⟩
    obtain ⟨s4, s7, sy, sa⟩ := hs
    have hd1 := (le_max_left _ _).trans hd
    have hd2 := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
    have hd3 := (le_max_right _ _).trans ((le_max_right _ _).trans hd)
    obtain ⟨l1, l2⟩ := hl d hd3
    have a9 := (g9 q hq.left.right.left μ m d J (by exact_mod_cast hd2) (sy.mono (le_max_left _ _))).2.1 z hz
    rw [Nat.cast_one, Real.rpow_neg_one] at a9
    exact ⟨a9, up14 (by omega) l1 hC12 (hz.trans (l2 _ (Or.inl rfl)).2.1) hc1
      (g12 q hq.left.right.right L₁ s7 μ m d J R (by exact_mod_cast hd1) sy.1 sy.2.1 sy.2.2.1 sa) hz a9⟩
  refine ⟨max CK9 CK13, lt_max_of_lt_left hCK9, (((t5.sup t6).sup (t9.sup t12)).sup t13).sup (tf.sup tA), ?_, ?_⟩
  swap
  · intro Cy hCy
    obtain ⟨d0, h0⟩ := UP Cy hCy
    exact ⟨⌈d0⌉₊, fun q hq L₁ μ m d J R hd hs _ z hz => (h0 q hq.left L₁ μ m d J R ((Nat.le_ceil _).trans (by exact_mod_cast hd)) hs z hz).2⟩
  intro a0 ha0 z et het
  obtain ⟨b, db⟩ : ∃ b, b = Real.sqrt (z 0 ^ 2 + z 1 ^ 2) := ⟨_, rfl⟩
  have b2 : b ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by rw [db, Real.sq_sqrt (by positivity)]
  have b0 : 0 ≤ b := by rw [db]; positivity
  have N0 : 0 ≤ n3 z := Real.sqrt_nonneg _
  obtain ⟨ρ, dρ⟩ : ∃ ρ, ρ = if b = 0 then 1 else b := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [dρ]; split_ifs with g; exacts [one_pos, lt_of_le_of_ne b0 (Ne.symm g)]
  obtain ⟨Cy, dCy⟩ : ∃ Cy, Cy = a0 * (n3 z + b + |z 2| / M.τ + 1) := ⟨_, rfl⟩
  have hCy : 0 < Cy := by rw [dCy]; positivity
  obtain ⟨T, dT⟩ : ∃ T, T = T5 + C5 + T6 + C6 + (T12 + C12 + 1) + C12 + 1 := ⟨_, rfl⟩
  have hT : 1 ≤ T := by rw [dT]; linarith
  obtain ⟨κ, hκ, k1, k2, k3, k4, k5, k6, k7⟩ : ∃ κ > 0, κ ≤ et / (3 * (T + 1)) ∧ κ ≤ E * ρ ^ 2 / (32 * T) ∧ κ ≤ r ^ 2 * ρ ^ 2 / 32 ∧
      κ ≤ E * ρ ^ 2 / (16 * (C12 + C13)) ∧ κ ≤ c1 / (n3 z + b + 1) ∧ κ ≤ v0 * M.τ / (|z 2| + 1) ∧ κ ≤ 1 / ((b ^ 2 + 1) * (a0 + 1)) := by
    refine ⟨min (et / (3 * (T + 1))) (min (E * ρ ^ 2 / (32 * T)) (min (r ^ 2 * ρ ^ 2 / 32) (min (E * ρ ^ 2 / (16 * (C12 + C13)))
      (min (c1 / (n3 z + b + 1)) (min (v0 * M.τ / (|z 2| + 1)) (1 / ((b ^ 2 + 1) * (a0 + 1)))))))), by positivity, ?_⟩
    refine ⟨min_le_left _ _, ?_⟩
    refine ⟨(min_le_right _ _).trans (min_le_left _ _), ?_⟩
    refine ⟨(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
    refine ⟨(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))), ?_⟩
    refine ⟨(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))), ?_⟩
    exact ⟨(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))⟩
  obtain ⟨dU, UP⟩ := UP Cy hCy
  obtain ⟨d5, g5⟩ := g5 Cy hCy
  obtain ⟨d9, g9'⟩ := g9 Cy hCy 1
  obtain ⟨d13, g13⟩ := g13 Cy hCy 1
  obtain ⟨d12, g12⟩ := g12 Cy hCy
  obtain ⟨dl, dl1, hl⟩ := large hF.ok ha0 hκ
  refine ⟨max d9 (max dA ⌈max dU (max (d5 : ℝ) (max (d13 : ℝ) (max (d12 : ℝ) dl)))⌉₊), fun q hq0 L₁ μ m d J R hd0' hs he2 a ha => ?_⟩
  have hd0 := (le_max_right _ _).trans hd0'
  have hq := hq0.left
  have hd := (le_max_right _ _).trans hd0
  have hd := (Nat.le_ceil _).trans (show ((⌈max dU (max (d5 : ℝ) (max (d13 : ℝ) (max (d12 : ℝ) dl)))⌉₊ : ℕ) : ℝ) ≤ d by exact_mod_cast hd)
  have hdU := (le_max_left _ _).trans hd
  have hd5 := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hd13 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hd))
  have hd12 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hd)))
  have hdl := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hd)))
  obtain ⟨lw, la⟩ := hl d hdl
  obtain ⟨a1, a2, a3, a4⟩ := la a ha
  have UP := UP q hq L₁ μ m d J R hdU hs
  obtain ⟨s4, s7, sy, sa⟩ := hs
  obtain ⟨e2, he2, hE2'⟩ := he2
  have ff := facts14 (Cy := Cy) h19 τ0 hF hτ hq.left.left.left.e.1 s4 sy.1 (fun g y a b => ((g9' q hq.left.right.left μ m d J ((le_max_left _ _).trans hd0') (sy.mono (le_max_left _ _))).1 g y a b).2.1) <| hf q hq0.right.left s₀ _ μ m d J (lt_max_of_lt_left hCK9) s4 sy (hA q hq0.right.right μ m d J ((le_max_left _ _).trans hd0) sy)
  have d1n : 1 ≤ d := by omega
  have dp : (0 : ℝ) < d := by exact_mod_cast d1n
  have bk := brk_inv (F := F) (q := q) d1n s7
  have i0 : 0 < (d : ℝ)⁻¹ := by positivity
  have dγ : 0 < (d : ℝ) ^ (-F.γ) := by positivity
  have aa : 0 < a ^ 2 := by positivity
  -- consequences of the choice of `κ`
  have kk : ∀ X Y : ℝ, 0 < X → κ ≤ Y / X → X * (d : ℝ)⁻¹ ≤ Y * a ^ 2 := by
    intro X Y hX hY
    rw [le_div_iff₀ hX] at hY
    rw [one_div] at a4
    calc X * (d : ℝ)⁻¹ ≤ X * (κ * a ^ 2) := mul_le_mul_of_nonneg_left a4 hX.le
      _ = κ * X * a ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hY aa.le
  have ak : ∀ X Y : ℝ, 0 < X → κ ≤ Y / X → a * X ≤ Y := by
    intro X Y hX hY; rw [le_div_iff₀ hX] at hY; exact (mul_le_mul_of_nonneg_right a2 hX.le).trans hY
  have q1 := kk _ _ (by positivity) k1
  have q5 := ak _ _ (by positivity) k5
  have q6 := ak _ _ (by positivity) k6
  have q7 := ak _ _ (by positivity) k7
  -- radius
  have rad : ∀ X, 0 ≤ X → a0 * X ≤ Cy → a * X ≤ Cy * (d : ℝ) ^ (-F.γ) := by
    intro X h0 hX
    calc a * X ≤ a0 * (d : ℝ) ^ (-F.γ) * X := mul_le_mul_of_nonneg_right a3 h0
      _ = a0 * X * (d : ℝ) ^ (-F.γ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hX dγ.le
  have zt : 0 ≤ |z 2| / M.τ := by positivity
  have CyN : a0 * n3 z ≤ Cy := by rw [dCy]; exact mul_le_mul_of_nonneg_left (by linarith) ha0.le
  have Cyb : a0 * b ≤ Cy := by rw [dCy]; exact mul_le_mul_of_nonneg_left (by linarith) ha0.le
  have Cyt : a0 * (|z 2| / M.τ) ≤ Cy := by rw [dCy]; exact mul_le_mul_of_nonneg_left (by linarith) ha0.le
  have n3le : ∀ w : Fin 3 → ℝ, sq3 w ≤ (a * n3 z) ^ 2 → n3 w ≤ Cy * (d : ℝ) ^ (-F.γ) := fun w hw =>
    (le_of_sq_le_sq hw (by positivity)).trans (rad _ N0 CyN)
  have Nz : (a * n3 z) ^ 2 = a ^ 2 * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) := by rw [mul_pow]; congr 1; exact sq3_eq z
  have Uz := UP (fun i => a * z i) (n3le _ (by rw [Nz, sq3_eq]; apply le_of_eq; ring))
  have sqz : sq3 (fun i => a * z i) = a ^ 2 * sq3 z := by rw [sq3_eq, sq3_eq]; ring
  -- error: every error term is at most `(T+1)/d`
  have err : (T12 + C12 + 1) / d + C12 * brk F q L₁ d ≤ (T + 1) * (d : ℝ)⁻¹ := by
    have := mul_le_mul_of_nonneg_left bk hC12.le
    have x7 : (T12 + C12 + 1 + C12) * (d : ℝ)⁻¹ ≤ (T + 1) * (d : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (by linarith only [dT, hT5, hC5, hT6, hC6]) i0.le
    rw [div_eq_mul_inv]
    linarith only [this, x7]
  constructor
  swap
  · have := Uz.2.1
    rw [sqz] at this
    rw [inv_mul_le_iff₀ aa]
    have x8 : 0 ≤ et * a ^ 2 := by positivity
    have x9 : (T + 1) * (d : ℝ)⁻¹ ≤ et * a ^ 2 := by linarith only [q1, mul_nonneg (show 0 ≤ T + 1 by linarith only [hT]) i0.le]
    linarith only [this, err, x9]
  obtain ⟨p, dp'⟩ : ∃ p, p = (prm M F q μ m).p := ⟨_, rfl⟩
  rw [← dp'] at Uz UP ⊢
  have b2n : 0 ≤ z 0 ^ 2 + z 1 ^ 2 := by positivity
  have zz : a ^ 2 * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) = a ^ 2 * (z 0 ^ 2 + z 1 ^ 2) + (a * z 2) ^ 2 := by ring
  have sV : ∀ v : ℝ, sq3 ![0, 0, v] = v ^ 2 := fun v => by rw [sq3_eq]; simp
  have sB : sq3 ![0, 0, -(a * z 2)] = (a * z 2) ^ 2 := by rw [sV]; ring
  -- vertical
  have V : ∀ v, v ^ 2 ≤ (a * z 2) ^ 2 → p + c5 * v ^ 2 - (T + 1) * (d : ℝ)⁻¹ ≤ Pp M F q μ m d J ![0, 0, v] := by
    intro v hv
    have hv' : |v| ≤ a * |z 2| := by have := sq_le_sq.1 hv; rwa [abs_mul, abs_of_pos a1] at this
    have hvt : |v / M.τ| ≤ a * (|z 2| / M.τ) := by rw [abs_div, abs_of_pos τ0, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hv' τ0.le
    have ok : VOk F q L₁ v0 Cy d5 d (v / M.τ) := by
      unfold VOk; split_ifs
      · refine hvt.trans ?_
        rw [← mul_div_assoc, div_le_iff₀ τ0]; linarith
      · exact ⟨hvt.trans (rad _ zt Cyt), by exact_mod_cast hd5⟩
    have x1 := ((g5 q hq.left.left.left L₁ s7 μ m d J R s4 sy.1 sy.2.1 sy.2.2.1 sa).2 v ok).1
    have x2 := ff.pin v
    have x3 := (UP ![0, 0, v] (n3le _ (by rw [sV, Nz]; linarith only [hv, zz, mul_nonneg aa.le b2n]))).1
    have x4 : Fld.of ![0, 0, v] = { v := v } := by simp [Fld.of]
    rw [x4] at x3
    have x5 := (abs_le.1 x3).2
    have x6 := mul_le_mul_of_nonneg_left bk hC5.le
    rw [← dp', div_eq_mul_inv] at x1
    have x7 : (T5 + C5 + 1) * (d : ℝ)⁻¹ ≤ (T + 1) * (d : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (by linarith only [dT, hT6, hC6, hT12, hC12]) i0.le
    linarith only [x1, x2, x5, x6, x7]
  -- horizontal
  have H : p + ch * (a ^ 2 * b ^ 2 / 4) - (T + 1) * (d : ℝ)⁻¹ ≤ Pp M F q μ m d J ![a * z 0 / 2, a * z 1 / 2, 0] := by
    by_cases hb : b = 0
    · have z0 : z 0 = 0 := by rw [hb] at b2; nlinarith only [b2, sq_nonneg (z 0), sq_nonneg (z 1)]
      have z1 : z 1 = 0 := by rw [hb] at b2; nlinarith only [b2, sq_nonneg (z 0), sq_nonneg (z 1)]
      have := V 0 (by rw [zero_pow two_ne_zero]; positivity)
      rw [z0, z1, hb]; simpa using this
    have bp : 0 < b := lt_of_le_of_ne b0 (Ne.symm hb)
    have eρ : ρ = b := by rw [dρ, if_neg hb]
    rw [eρ] at k2 k3 k4
    have p2 := kk _ _ (by positivity) k2
    have p4 := kk _ _ (by positivity) k4
    have p3 : (d : ℝ)⁻¹ ≤ r ^ 2 * b ^ 2 / 32 * a ^ 2 := by rw [one_div] at a4; exact a4.trans (mul_le_mul_of_nonneg_right k3 aa.le)
    rw [one_div] at lw
    have sb : 0 ≤ b ^ 2 * a0 := by positivity
    have ab1 : a * b ^ 2 ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ a1.le) q7
      nlinarith only [sb, ha0, sq_nonneg b]
    have al : a ≤ 1 := by
      refine le_trans ?_ q7
      have : 1 ≤ (b ^ 2 + 1) * (a0 + 1) := by nlinarith only [sb, ha0, sq_nonneg b]
      exact le_mul_of_one_le_right a1.le this
    have q8 : a ^ 2 * b ^ 2 ≤ 1 := by
      calc a ^ 2 * b ^ 2 = a * (a * b ^ 2) := by ring
        _ ≤ 1 * 1 := mul_le_mul al ab1 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    have q9 : a ^ 2 * b ^ 2 ≤ (d : ℝ) ^ (-F.γ) := by
      have : a0 * (a * b ^ 2) ≤ 1 := by
        refine le_trans (le_of_eq_of_le (show a0 * (a * b ^ 2) = a * (a0 * b ^ 2) by ring) (mul_le_mul_of_nonneg_left ?_ a1.le)) q7
        nlinarith only [sb, ha0, sq_nonneg b]
      calc a ^ 2 * b ^ 2 = a * (a * b ^ 2) := by ring
        _ ≤ a0 * (d : ℝ) ^ (-F.γ) * (a * b ^ 2) := mul_le_mul_of_nonneg_right a3 (by positivity)
        _ = a0 * (a * b ^ 2) * (d : ℝ) ^ (-F.γ) := by ring
        _ ≤ 1 * (d : ℝ) ^ (-F.γ) := mul_le_mul_of_nonneg_right this dγ.le
        _ = _ := one_mul _
    have qc : a * b ≤ c1 := (mul_le_mul_of_nonneg_left (by linarith only [N0]) a1.le).trans q5
    have he : C13 * e2 ≤ E / 16 := by
      have := mul_le_mul_of_nonneg_left he2 hC13.le
      have e : C13 * (E / (16 * C13)) = E / 16 := by field_simp
      linarith only [this, e]
    have g6' : ∀ g, 0 ≤ g → g ≤ 1 → p + c0 * g - T / d ≤ Pd M q μ m d J Fld.zero g := fun g h1 h2 => by
      have x1 := g6 q hq.left.left.right L₁ s7 μ m d J R s4 sy.1 sy.2.1 sy.2.2.1 sa g h1 h2
      rw [← dp', div_eq_mul_inv] at x1
      have x6 := mul_le_mul_of_nonneg_left bk hC6.le
      have x7 : (T6 + C6) * (d : ℝ)⁻¹ ≤ T * (d : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (by linarith only [dT, hT5, hC5, hT12, hC12]) i0.le
      rw [div_eq_mul_inv]; linarith only [x1, x6, x7]
    have g12' : ∀ (y : Fld) g, wd F d ≤ g → g ≤ 1 → Real.sqrt (y.b1 ^ 2 + y.b2 ^ 2) ≤ c1 → |y.s| ≤ c1 → y.v = 0 →
        Pd M q μ m d J y g ≤ p + C12 * (y.b1 ^ 2 + y.b2 ^ 2 + y.v ^ 2 + y.s ^ 2 + g) + T / d := fun y g h1 h2 h3 h4 h5 => by
      have x1 := g12 q hq.left.right.right L₁ s7 μ m d J R (by exact_mod_cast hd12) sy.1 sy.2.1 sy.2.2.1 sa y g h1 h2 h3 h4
        (by rw [h5, abs_zero]; positivity)
      rw [← dp', div_eq_mul_inv] at x1
      have x6 := mul_le_mul_of_nonneg_left bk hC12.le
      have x7 : (T12 + C12) * (d : ℝ)⁻¹ ≤ T * (d : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (by linarith only [dT, hT5, hC5, hT6, hC6, hC12]) i0.le
      rw [div_eq_mul_inv]; linarith only [x1, x6, x7]
    have fin := horT (M := M) (F := F) (q := q) (μ := μ) (m := m) (J := J) d1n ff (p := p) (a := a) (b := b) (x := z 0) (y := z 1) (e2 := e2)
      (c0 := c0) (c1 := c1) (C12 := C12) (C13 := C13) (k := k) (T := T) (E := E) (c := c) (K := K) (r := r) (Cy := Cy) (ch := ch)
      a1 bp b2 hc0 hC12 hC13 dk hk dc dK dr hE.le hE1 hE2 dch hr hrl hT lw p2 p4 p3 q8 q9 qc (rad b b0 Cyb) he g6' g12'
      (fun e hor hU b g s h1 h2 => by
        have := g13 q hq.right μ m d J (by exact_mod_cast hd13) (sy.mono (le_max_right _ _)) e2 hE2' e hor b g s hU h1 h2
        rw [Nat.cast_one, Real.rpow_neg_one] at this
        exact this)
      (fun w hw => (UP w (n3le _ (hw.trans (by
        rw [Nz, b2]; exact mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg (z 2)]) aa.le)))).1)
    have x7 : (d : ℝ)⁻¹ ≤ (T + 1) * (d : ℝ)⁻¹ := le_mul_of_one_le_left i0.le (by linarith only [hT])
    linarith only [fin, x7]
  -- mixed
  have uB := (UP ![0, 0, -(a * z 2)] (n3le _ (by rw [sB, Nz]; linarith only [zz, mul_nonneg aa.le b2n]))).2.1
  rw [sB] at uB
  have mx := mixT ff.cvx ff.even (z := z) (p := p) (a := a) (b2 := b ^ 2) (ch := ch) (cv := c5) (Cv := C12) (w := (T + 1) * (d : ℝ)⁻¹)
    b2 hch hc5 hC12 (by positivity) (V _ le_rfl) H (by linarith only [uB, err])
  rw [← div_eq_inv_mul, le_div_iff₀ aa]
  calc _ = min (ch / 8) (min (c5 / 2) (c5 * ch / (8 * C12))) * (a ^ 2 * sq3 z) - et * a ^ 2 := by ring
    _ ≤ _ := by linarith only [mx, q1]
/-- NAMED. The proof of Lemma F.4 for one box `R` with all sides at least `w` and one constant field in the range (B10) at `w`, constants shown: cubes of width at
most `w`, graded towards the faces; P on widths `≥ 3D_f/2` (`C₁|b|²`, `C₂w^{2+σ}`), (F8) below (`C_bare|b|²`, area), seams (area). P at side `s` is for the
prefix at `s`, the kernel carries the prefix at `D` (tails, B.D5). CORRECTED: S-prior(`D`) is assumed; the old form has no hypothesis that compares the prefixes at `s` and at `D` (the text does this with (C21), from Theorem C.11,
and F.4 is used under S-prior(`D`) only). -/
def F4b (rk : RankRule) (M : Model) : Prop := ∃ Cf > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ Csf > 0, ∀ q : Par, q.Ok F t →
  ∀ μ m (D w : ℝ) (R : Box) (lam : Record) (ext : ExtM) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ), InI M F q D μ → Sub M q.ε μ m → SPrAll rk M F q t s₀ D → PotOkM q.ε₀ (Pref M F q μ D) →
  (∀ s, 3 / 2 * q.Df ≤ s → s ≤ w → AssertP rk F.X (prm M F q μ m) q.Λ q.r₀ (Pref M F q μ s) s) → 1 ≤ w → R.OnLattice →
  (w ≤ R.L1 ∧ w ≤ R.L2 ∧ w ≤ R.len) → ((R.L1 : ℝ) ≤ 2 * D ∧ (R.L2 : ℝ) ≤ 2 * D ∧ R.len ≤ 2 * D) →
  er (cstar F.X.P₀ * w ^ F.ξ) ≤ H → B9 (prm M F q μ m) w H Hact → B10 (prm M F q μ m) w H b → WallOk R lam ext →
  upper (Zu M F q μ m D (gOf Hact) b ext R lam fun _ => 1) ((prm M F q μ m).p * R.vol + Cf * (1 + F.X.C₁) * sq3 b * R.vol +
    Csf * (1 + F.X.C₂) * (R.vol * w ^ (-1 + F.σ)))
set_option maxHeartbeats 3000000 in
/-- **Theorem G.17, first half, as an application.** `C_per` is the constant of (G29). -/
theorem G17a_of (hM : M.Ok) {h : HC} {Cper e2s : ℝ} (hCper : 0 < Cper) (g29 : G29 rk M h Cper e2s) (h15 : G_15 M) (h16 : G_16 rk M) (cut : Cut27 M)
    (f4 : F4b rk M) (pb : Pbd M) (c11 : C11D rk M) :
    ∃ C > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ Cs > 0, G17a rk M h Cper e2s C Cs F s₀ t := by
  obtain ⟨Cq, hCq, h15⟩ := h15
  obtain ⟨Cc, hCc, cut⟩ := cut
  obtain ⟨Cf, hCf, f4⟩ := f4
  obtain ⟨Cp, hCp, pb⟩ := pb
  refine ⟨40 * (Cf + 1), by positivity, fun F hF hτ s₀ => ?_⟩
  obtain ⟨Cθ, hθ, g29⟩ := g29 F.θ hF.θ.1 hF.θ.2
  obtain ⟨CK1, hK1, t1, g29⟩ := g29 F hF rfl hτ s₀
  obtain ⟨t2, h15⟩ := h15 F hF hτ
  obtain ⟨CK2, hK2, t3, k0, h16⟩ := h16 Cq hCq F hF hτ s₀
  obtain ⟨t4, cut⟩ := cut F hF hτ
  obtain ⟨t5, Csf, hCsf, f4⟩ := f4 F hF hτ s₀
  obtain ⟨t6, pb⟩ := pb F hF hτ
  obtain ⟨t7, dc, c11⟩ := c11 F hF hτ s₀
  refine ⟨((t1.sup t2).sup (t3.sup t4)).sup ((t5.sup t6).sup t7), 40 * Csf, by positivity, fun e e0 e1 eξ => ?_⟩
  obtain ⟨Ce, hCe, D15, h15⟩ := h15 e e0 e1 (4 * Cp)
  obtain ⟨κ', hκ', Dg, g30⟩ := g30 hF.ok
  obtain ⟨Ce', hCe', D16, h16⟩ := h16 κ' hκ' 1 one_pos e e0 e1 Ce hCe
  obtain ⟨d29, g29⟩ := g29 1 one_pos
  obtain ⟨d9, h9⟩ := hyp9v (rk := rk) (t := ((t1.sup t2).sup (t3.sup t4)).sup ((t5.sup t6).sup t7)) (s₀ := s₀) hF hM (max CK1 CK2)
  obtain ⟨σ0, σ1, ξ0, κξ, κ0, κσ⟩ := exps hF.ok
  have γ0 := hF.gpos
  set k : ℝ := 2 * k0 * b₀ with dk
  have kk : 0 ≤ k := by positivity
  refine ⟨Cc + Cθ + Cper + 3 * k * Cp + 2 + |Ce'|, by positivity, max (max (max D15 Dg) (max D16 dc)) (max ((512 + k) / e) (max (2 * d29) (max (2 * d9) 8))),
    fun q L₁ μ m Q lam ext H Hact b hD hs hi hsub hd hQ hw hb hH hH' => ?_⟩
  simp only [max_le_iff] at hD
  obtain ⟨⟨⟨D1, D2⟩, D3, D4⟩, D5, D6, D7, D8⟩ := hD
  have s15 := hs.left.left.right; have s16 := hs.left.right.left; have s29 := hs.left.left.left
  have hP := c11 q Q.s D4 hs.right.right μ m hi hsub
  have hp := pb q hs.right.left.right.1 Q.s μ m (by linarith) hi
  have δ0 : 0 ≤ (prm M F q μ m).δ := by show 0 ≤ F.X.P₀.σ / 8; have : 0 < F.X.P₀.σ := σ0; linarith
  have γ0' : 0 ≤ (prm M F q μ m).γ := γ0.le
  have θ0' : 0 ≤ (prm M F q μ m).θ₁ := by have a := hF.x.g11; show 0 ≤ F.X.P₀.θ₁; linarith [a.1, a.2.2.2.2.1]
  obtain ⟨z00, z01⟩ := gOf_mem Hact
  set D := Q.s
  have Dp : 0 < D := by linarith
  have D1' : 1 ≤ D := by linarith
  have bγ : n3 b ≤ D ^ (-F.γ) := hb.trans (min_le_left _ _)
  have b1 : n3 b ≤ 1 := bγ.trans (Real.rpow_le_one_of_one_le_of_nonpos D1' (by linarith))
  have Vq : Q.vol = (Q.L1 : ℝ) ^ 2 * D := by unfold Box.vol; rw [← hQ.2.1, hQ.2.2.2]; ring
  have hL : |(Q.L1 : ℝ) - D| ≤ 128 := by have := hQ.2.2.1; norm_num [b₀] at this; exact this
  have B0 : 0 ≤ sq3 b := sq_nonneg _
  have C10 := hF.x.pos.2.2.2.1; have C21 := hF.x.pos.2.2.2.2.1
  have W2 : D ^ 2 ≤ D ^ (2 + F.κs) * Real.log (2 * D) := by
    have a : 1 ≤ Real.log (2 * D) := by
      have a1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
      have a2 := Real.log_le_log (show (0 : ℝ) < 2 ^ 2 by norm_num) (show (2 : ℝ) ^ 2 ≤ 2 * D by linarith)
      rw [Real.log_pow] at a2; push_cast at a2; norm_num at a1 a2 ⊢; linarith
    have c : D ^ 2 ≤ D ^ (2 + F.κs) := by rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le D1' (by linarith)
    calc D ^ 2 = D ^ 2 * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul c a zero_le_one (by positivity)
  by_cases triv : er (Real.exp (-(4 * Cp * D ^ 3))) ≤ Zu M F q μ m D (gOf Hact) b ext Q lam (fun _ => 1)
  swap
  · -- the trivial case
    have vv : Q.vol ≤ 4 * D ^ 3 ∧ 0 ≤ Q.vol := by
      rw [Vq]
      have a := (abs_le.1 hL).2
      have b : (128 : ℝ) ≤ D := by have := (div_le_iff₀ e0).1 D5; nlinarith
      have c : (Q.L1 : ℝ) ^ 2 ≤ (2 * D) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
      exact ⟨by nlinarith, by positivity⟩
    refine upper.mono (upper_of_le (not_le.1 triv).le) ?_
    have a1 : -(4 * Cp * D ^ 3) ≤ (prm M F q μ m).p * Q.vol := by
      have := mul_le_mul hp vv.1 vv.2 hCp.le
      have := neg_abs_le ((prm M F q μ m).p * Q.vol)
      rw [abs_mul, abs_of_nonneg vv.2] at this
      linarith
    have a2 : 0 ≤ (Cper + 40 * (Cf + 1) * e * (1 + F.X.C₁)) * sq3 b * Q.vol := mul_nonneg (by positivity) vv.2
    have a3 : 0 ≤ 40 * Csf * (1 + F.X.C₂) * e ^ F.σ * D ^ (2 + F.σ) := by positivity
    have a4 : 0 ≤ (Cc + Cθ + Cper + 3 * k * Cp + 2 + |Ce'|) * D ^ (2 + F.κs) * Real.log (2 * D) := by
      rw [mul_assoc]; exact mul_nonneg (by positivity) (by nlinarith [sq_nonneg D])
    linarith
  -- the good cut
  obtain ⟨Q', hin, hz⟩ := h15 q s15.1 μ m Q lam ext b (gOf Hact) D1 hQ hw b1 z00 z01 hi hsub hP triv
  have inb := hin.inB e0 e1 Dp
  obtain ⟨c', l1, l2, l3, tz, -, -, -, c1, c2⟩ := id hin
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, -, D128⟩ := vols e0 e1 kk hL l2 l3 D5
  have Vq' : Q'.vol = Q'.s ^ 3 := by unfold Box.vol; rw [← c'.2.1, c'.2.2.2, l1]; ring
  -- the torus
  set d : ℕ := Q'.L1 + 2 * k0 * b₀ with dd
  have dr : (d : ℝ) = Q'.s + k := by rw [dd, dk, ← l1]; push_cast; ring
  have ev : Even d := by
    obtain ⟨r, hr⟩ := c'.1.2.2.1
    exact ⟨128 * r + k0 * 256, by rw [dd, hr]; simp only [b₀]; ring⟩
  have d2 : D / 2 ≤ d := by rw [dr]; linarith
  have dD : (d : ℝ) ≤ D := by rw [dr]; nlinarith
  have tor : TorOk F d d := ⟨ev, ev, le_rfl, le_mul_of_one_le_left (Nat.cast_nonneg _) hF.cp⟩
  have H9 := h9 q hs.1 D hs d d (by linarith) dD tor μ m (InI.mono hF hM hs.1.e0.1 (by linarith) dD hi) hsub
  obtain ⟨g7, ⟨R, hR⟩, hE⟩ := hd d ev (by rw [dr]; nlinarith) (by rw [dr]; exact v6)
  have d4 : 4 ≤ d := by have : (4 : ℝ) ≤ d := by linarith
                        exact_mod_cast this
  have bd : n3 b ≤ 1 * (d : ℝ) ^ (-F.γ) := by
    rw [one_mul]; exact bγ.trans (Real.rpow_le_rpow_of_nonpos (by linarith) dD (by linarith))
  have P1 := g29 q s29.1 L₁ μ m d d R (by exact_mod_cast (show (d29 : ℝ) ≤ d by linarith)) ⟨d4, g7, H9.mono (le_max_left _ _), hR⟩ hE b bd
  have P2 := (h16 q s16.1 μ m Q' D (gOf Hact) b d D3 c' l1 l2 l3 tz rfl (by rw [one_mul]; exact bγ) (g30 D D2 (prm M F q μ m) rfl H Hact hH hH')
    (H9.mono (le_max_right _ _))).2
  -- the frame
  set w := e * D / 4 with hwd
  have Ds : (512 + k) ≤ e * D := by have := (div_le_iff₀ e0).1 D5; linarith
  have w1 : 1 ≤ w := by rw [hwd]; linarith
  have wD : w ≤ D := by rw [hwd]; nlinarith
  have w2 : w ≤ e * D / 2 := by rw [hwd]; linarith
  have hHw : er (cstar F.X.P₀ * w ^ F.ξ) ≤ H := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hH
    have cs : 0 < cstar F.X.P₀ := by unfold cstar; positivity
    have a : w ^ F.ξ ≤ (40 * (Cf + 1) * e) ^ F.ξ * D ^ F.ξ := by
      rw [← Real.mul_rpow (by positivity) Dp.le]
      exact Real.rpow_le_rpow (by linarith) (by rw [hwd]; nlinarith [mul_pos e0 Dp, mul_pos hCf (mul_pos e0 Dp)]) ξ0.le
    have c := mul_le_mul_of_nonneg_right eξ (show 0 ≤ D ^ F.ξ by positivity)
    calc cstar F.X.P₀ * w ^ F.ξ ≤ cstar F.X.P₀ * (1 / 2 * D ^ F.ξ) := mul_le_mul_of_nonneg_left (a.trans c) cs.le
      _ = _ := by ring
  have gp := hF.x.gap.2.trans (min_le_right _ _)
  have fr : ∀ i ∈ frI, (⨆ (lam' : Record) (_ : Unrestr (fbox Q Q' w i) lam'), Zu M F q μ m D (gOf Hact) b .open_ (fbox Q Q' w i) lam' (fun _ => 1)) ≤
      er (Real.exp ((prm M F q μ m).p * (fbox Q Q' w i).vol + Cf * (1 + F.X.C₁) * sq3 b * (fbox Q Q' w i).vol +
        Csf * (1 + F.X.C₂) * ((fbox Q Q' w i).vol * w ^ (-1 + F.σ)))) := by
    intro i _
    refine iSup₂_le fun lam' hl => le_of_upper ?_
    obtain ⟨⟨x1, x2, x3⟩, x4, x5, x6⟩ := fbox_sides (w := w) inb i
    have lq := (abs_le.1 hL).2
    refine f4 q hs.right.left.left.1 μ m D w _ lam' .open_ H Hact b hi hsub hs.right.left.left hP (fun s s1 s2 => (hs.2.1 s μ m s1 ?_ ?_ hsub).asP) w1
      (fbox_lat inb hQ.1 c'.1 c1 c2 i) ⟨w2.trans x1, w2.trans x2, w2.trans x3⟩ ⟨by linarith, by rw [← hQ.2.1] at x5; linarith, by rw [hQ.2.2.2] at x6; linarith⟩ hHw
      (B9.anti δ0 (by linarith) wD hH') (B10.anti γ0' θ0' δ0 (by linarith) wD hb) ⟨hl, trivial⟩
    · refine s2.trans ?_; rw [hwd]; nlinarith
    · exact InI.mono hF hM hs.1.e0.1 (by have := hs.1.Df.2; linarith) (s2.trans wD) hi
  -- assembling
  have cu := cut q hs.left.right.right.1 μ m Q Q' e w Cq Ce lam ext b (gOf Hact) e0 e1 (by linarith) hQ hin hw b1 z00 z01 hi hP
  have tot := hz.trans (mul_le_mul_left' (cu.trans (mul_le_mul' (mul_le_mul_left' (le_of_upper P2) _) (Finset.prod_le_prod' fr))) 2)
  have two : (2 : ℝ≥0∞) = er (Real.exp (Real.log 2)) := by rw [Real.exp_log two_pos]; simp [er]
  rw [er_exp_sum, er_exp_add, er_exp_add, two, er_exp_add] at tot
  refine upper.mono (upper_of_le tot) ?_
  -- the sum over the frame as a sum over `Fin 26`
  have nV : ∑ i ∈ frI, (fbox Q Q' w i).vol = Q.vol - Q'.s ^ 3 := by rw [fbox_vol inb, Vq']
  set eq := frI.equivFin
  have re : ∀ f : Fin 3 × Fin 3 × Fin 3 → ℝ, ∑ i ∈ frI, f i = ∑ j : Fin frI.card, f (eq.symm j).1 := by
    intro f; rw [← Finset.sum_coe_sort frI f]; exact (Equiv.sum_comp eq.symm fun x : frI => f x.1).symm
  rw [re] at nV ⊢
  have l00 : 0 ≤ Q'.s := by linarith
  have brk1 : brk F q L₁ d ≤ (d : ℝ)⁻¹ := brk_inv (by omega) g7
  have tv : tvol d d = (d : ℝ) ^ 3 := by unfold tvol; ring
  have P1' : tvol d d * Pp M F q μ m d d b ≤ (d : ℝ) ^ 3 * ((prm M F q μ m).p + Cper * sq3 b + Cθ / d + Cper * brk F q L₁ d) := by
    rw [tv]; exact mul_le_mul_of_nonneg_left P1 (by positivity)
  have fin := sum17 (p := (prm M F q μ m).p) (B := sq3 b) (D := D) (V := Q.vol) (l := Q'.s) (k := k) (d := d) (br := brk F q L₁ d) (e := e) (σ := F.σ)
    (W := D ^ (2 + F.κs) * Real.log (2 * D)) (w := w) (Ce' := Ce') (v := fun j => (fbox Q Q' w (eq.symm j).1).vol) hp hCper hθ hCf hCsf hCc C10 C21 B0 e0 kk D1' dr
    (by linarith) dD (by rw [Vq]; exact v1) (by rw [Vq]; exact v3)
    (by rw [Vq]; have : Q'.s ^ 3 ≤ (Q'.s + k) ^ 3 := pow_le_pow_left₀ l00 (by linarith) 3
        linarith) (by rw [Vq, dr]; exact v4) (by rw [dr]; exact v5)
    (by rw [dr]; have : Q'.s ^ 3 ≤ (Q'.s + k) ^ 3 := pow_le_pow_left₀ l00 (by linarith) 3
        linarith) brk1 W2 σ0 hwd nV
  refine le_trans ?_ (fin.trans (le_of_eq (by ring)))
  linarith
/-- **Theorem G.17** with the constants of G.14 -/
theorem G17_full (hM : M.Ok) (h14 : G_14 rk M) (h15 : G_15 M) (h16 : G_16 rk M) (cut : Cut27 M) (f4 : F4b rk M) (pb : Pbd M) (c11 : C11D rk M) (h : HC) :
    ∃ cper > 0, ∃ Cper > 0, ∃ e2s > 0, G28 rk M h cper Cper e2s ∧ G29 rk M h Cper e2s ∧ G_17 rk M h Cper e2s := by
  obtain ⟨cp, h1, Cp, h2, e2, h3, h4, h5⟩ := G14_split h14 h
  exact ⟨cp, h1, Cp, h2, e2, h3, h4, h5, G17_of h2 (G17a_of hM h2 h5 h15 h16 cut f4 pb c11)⟩


#print axioms facts14
#print axioms G14_of
#print axioms G17_full
end FHGR.U.Y
