/-
FH.G_Cite3: `G_14` from `G_5`, `G_6`, `G_9`, `G_12`, `G_13` and the named facts `Facts`. No axioms, no `sorry`.
-/
import FH.G_Cite2
open Filter Topology
noncomputable section
namespace FHG
open FH
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}

theorem dir (x y b : ℝ) (hb : 0 < b) (h : b ^ 2 = x ^ 2 + y ^ 2) :
    ∃ (e : ℝ × ℝ) (hor : Bool) (s : ℝ), (s = 1 ∨ s = -1) ∧ UE e hor ∧ x = s * (b * e.1) ∧ y = s * (b * e.2) := by
  have key : ∀ w : ℝ, 0 ≤ w → b ^ 2 ≤ 2 * w ^ 2 → (Real.sqrt 2)⁻¹ ≤ w / b := by
    intro w hw h1
    rw [le_div_iff₀ hb, inv_mul_le_iff₀ (by positivity)]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact h1
  have un : ∀ s : ℝ, (s = 1 ∨ s = -1) → (s * x / b) ^ 2 + (s * y / b) ^ 2 = 1 := by
    rintro s (rfl | rfl) <;> field_simp <;> linarith
  have mk : ∀ (hor : Bool) (s : ℝ), (s = 1 ∨ s = -1) → 0 ≤ s * (if hor then x else y) → b ^ 2 ≤ 2 * (s * (if hor then x else y)) ^ 2 →
      ∃ (e : ℝ × ℝ) (hor : Bool) (s : ℝ), (s = 1 ∨ s = -1) ∧ UE e hor ∧ x = s * (b * e.1) ∧ y = s * (b * e.2) := by
    intro hor s hs h1 h2
    refine ⟨(s * x / b, s * y / b), hor, s, hs, ⟨un s hs, ?_⟩, ?_, ?_⟩
    · have := key _ h1 h2
      cases hor <;> simpa using this
    · rcases hs with rfl | rfl <;> field_simp
    · rcases hs with rfl | rfl <;> field_simp
  have ss : ∀ w : ℝ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 ≤ s * w ∧ (s * w) ^ 2 = w ^ 2 := by
    intro w; rcases le_total 0 w with g | g
    · exact ⟨1, Or.inl rfl, by linarith, by ring⟩
    · exact ⟨-1, Or.inr rfl, by linarith, by ring⟩
  rcases le_total (y ^ 2) (x ^ 2) with g | g
  · obtain ⟨s, s1, s2, s3⟩ := ss x; exact mk true s s1 (by simpa using s2) (by simp only [if_true]; rw [s3]; linarith)
  · obtain ⟨s, s1, s2, s3⟩ := ss y; exact mk false s s1 (by simpa using s2) (by simp only [Bool.false_eq_true, if_false]; rw [s3]; linarith)

theorem brk_inv {L₁ : ℝ} {d : ℕ} (hd : 1 ≤ d) (g7 : G7 F q L₁) : brk F q L₁ d ≤ (d : ℝ)⁻¹ := by
  refine (brk_le hd g7).trans ?_
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by norm_num)

/-- (G29) in the form used for all upper bounds; `g9c` is Theorem G.9(c) with `n = 1` -/
theorem up14 {μ m c1 C12 Cθ L₁ x : ℝ} {d J : ℕ} {z : Fin 3 → ℝ} (hd : 1 ≤ d) (hw : wd F d ≤ 1 / d) (h12 : 0 < C12)
    (hz : n3 z ≤ c1) (hc : 0 < c1)
    (g12 : ∀ (y : Fld) g, wd F d ≤ g → g ≤ 1 → Real.sqrt (y.b1 ^ 2 + y.b2 ^ 2) ≤ c1 → |y.s| ≤ c1 → |y.v| ≤ x →
      Pd M q μ m d J y g ≤ (prm M F q μ m).p + C12 * (y.b1 ^ 2 + y.b2 ^ 2 + y.v ^ 2 + y.s ^ 2 + g) + Cθ / d + C12 * brk F q L₁ d)
    (hx : n3 z ≤ x) (g9c : |Pd M q μ m d J (Fld.of z) (wd F d) - Pp M F q μ m d J z| ≤ (d : ℝ)⁻¹) :
    Pp M F q μ m d J z ≤ (prm M F q μ m).p + C12 * sq3 z + (Cθ + C12 + 1) / d + C12 * brk F q L₁ d ∧
    Pd M q μ m d J (Fld.of z) (wd F d) ≤ (prm M F q μ m).p + C12 * sq3 z + (Cθ + C12 + 1) / d + C12 * brk F q L₁ d := by
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have dp : (0 : ℝ) < d := by linarith
  have w1 : wd F d ≤ 1 := hw.trans (by rw [div_le_one dp]; exact d1)
  have a1 : Real.sqrt (z 0 ^ 2 + z 1 ^ 2) ≤ n3 z := Real.sqrt_le_sqrt (by rw [Fin.sum_univ_three]; linarith [sq_nonneg (z 2)])
  have a2 : |z 2| ≤ n3 z := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by rw [Fin.sum_univ_three]; linarith [sq_nonneg (z 0), sq_nonneg (z 1)])
  have := g12 (Fld.of z) (wd F d) le_rfl w1 (a1.trans hz) (by simpa [Fld.of] using hc.le) (a2.trans hx)
  simp only [Fld.of] at this ⊢
  have e : (Cθ + C12 + 1) / d = Cθ / d + C12 * (1 / d) + (d : ℝ)⁻¹ := by field_simp
  have w2 := mul_le_mul_of_nonneg_left hw h12.le
  have i0 : 0 < (d : ℝ)⁻¹ := by positivity
  have g := abs_le.1 g9c
  simp only [Fld.of] at g
  rw [sq3_eq, e]
  constructor <;> linarith [g.1, g.2]

theorem ellk {ch cv Cv : ℝ} (h1 : 0 < ch) (h2 : 0 < cv) (h3 : 0 < Cv) : 0 < min (ch / 8) (min (cv / 2) (cv * ch / (8 * Cv))) := by positivity

set_option maxHeartbeats 1600000 in
/-- horizontal lower bound for `Z_d^+` on one torus, all smallness conditions shown -/
theorem horT {μ m : ℝ} {d J : ℕ} (hd : 1 ≤ d) (ff : Facts14 M F q μ m d J) {p a b x y e2 c0 c1 C12 C13 k T E c K r Cy ch : ℝ}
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

/-- mixed lower bound for a convex function that is even in the first two variables -/
theorem mixT {P : (Fin 3 → ℝ) → ℝ} (cvx : ConvexOn ℝ Set.univ P) (even : ∀ z, P ![-z 0, -z 1, z 2] = P z) {z : Fin 3 → ℝ} {p a b2 ch cv Cv w : ℝ}
    (hb : b2 = z 0 ^ 2 + z 1 ^ 2) (h1 : 0 < ch) (h2 : 0 < cv) (h3 : 0 < Cv) (hw : 0 ≤ w)
    (V : p + cv * (a * z 2) ^ 2 - w ≤ P ![0, 0, a * z 2]) (H : p + ch * (a ^ 2 * b2 / 4) - w ≤ P ![a * z 0 / 2, a * z 1 / 2, 0])
    (U : P ![0, 0, -(a * z 2)] ≤ p + Cv * (a * z 2) ^ 2 + w) :
    min (ch / 8) (min (cv / 2) (cv * ch / (8 * Cv))) * (a ^ 2 * sq3 z) - 3 * w ≤ P (fun i => a * z i) - p := by
  have e1 : P ![0, 0, a * z 2] ≤ P (fun i => a * z i) := by
    have := cvx.2 (Set.mem_univ (fun i => a * z i)) (Set.mem_univ ![-(a * z 0), -(a * z 1), a * z 2]) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have ev := even (fun i => a * z i)
    simp only at ev
    rw [ev] at this
    have pt : (1 / 2 : ℝ) • (fun i => a * z i) + (1 / 2 : ℝ) • ![-(a * z 0), -(a * z 1), a * z 2] = ![0, 0, a * z 2] := by
      ext i; fin_cases i <;> simp <;> ring
    rw [pt] at this; simp only [smul_eq_mul] at this; linarith only [this]
  have e2 : P ![a * z 0 / 2, a * z 1 / 2, 0] ≤ (P (fun i => a * z i) + P ![0, 0, -(a * z 2)]) / 2 := by
    have := cvx.2 (Set.mem_univ (fun i => a * z i)) (Set.mem_univ ![0, 0, -(a * z 2)]) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have pt : (1 / 2 : ℝ) • (fun i => a * z i) + (1 / 2 : ℝ) • ![0, 0, -(a * z 2)] = ![a * z 0 / 2, a * z 1 / 2, 0] := by
      ext i; fin_cases i <;> simp <;> ring
    rw [pt] at this; simp only [smul_eq_mul] at this; linarith only [this]
  have hb0 : 0 ≤ b2 := by rw [hb]; positivity
  have mx := Fin.mixed (A := P (fun i => a * z i) - p) (B := P ![0, 0, a * z 2] - p) (B' := P ![0, 0, -(a * z 2)] - p)
    (D := P ![a * z 0 / 2, a * z 1 / 2, 0] - p) (x := a ^ 2 * b2) (y := (a * z 2) ^ 2) (ch := ch) (cv := cv) (Cv := Cv) (et := w)
    (by positivity) (by positivity) h1 h2 h3 (by linarith only [e1]) (by linarith only [e2]) (by linarith only [V]) (by linarith only [H]) (by linarith only [U]) hw
  have sz : a ^ 2 * b2 + (a * z 2) ^ 2 = a ^ 2 * sq3 z := by rw [sq3_eq, hb]; ring
  rwa [sz] at mx

set_option maxHeartbeats 3000000 in
/-- **Theorem G.14 as an application.** -/
theorem G14_of (hM : M.Ok) (h5 : G_5 M) (h6 : G_6 M) (h9 : G_9 rk M) (h12 : G_12 M) (h13 : G_13 rk M) (hf : Facts rk M) : G_14 rk M := by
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
  have UP : ∀ Cy > 0, ∃ d0 : ℝ, ∀ q : Par, q.Ok F (((t5.sup t6).sup (t9.sup t12)).sup t13) → ∀ L₁ μ m (d J R : ℕ), d0 ≤ d →
      Set14 rk M F q h s₀ (max CK9 CK13) L₁ μ m d J R → ∀ z, n3 z ≤ Cy * (d : ℝ) ^ (-F.γ) →
      |Pd M q μ m d J (Fld.of z) (wd F d) - Pp M F q μ m d J z| ≤ (d : ℝ)⁻¹ ∧
      Pp M F q μ m d J z ≤ (prm M F q μ m).p + C12 * sq3 z + (T12 + C12 + 1) / d + C12 * brk F q L₁ d ∧
      Pd M q μ m d J (Fld.of z) (wd F d) ≤ (prm M F q μ m).p + C12 * sq3 z + (T12 + C12 + 1) / d + C12 * brk F q L₁ d := by
    intro Cy hCy
    obtain ⟨d12, g12⟩ := g12 Cy hCy
    obtain ⟨d9, g9⟩ := g9 Cy hCy 1
    obtain ⟨dl, dl1, hl⟩ := large hF hCy hc1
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
  refine ⟨max CK9 CK13, lt_max_of_lt_left hCK9, ((t5.sup t6).sup (t9.sup t12)).sup t13, ?_, ?_⟩
  swap
  · intro Cy hCy
    obtain ⟨d0, h0⟩ := UP Cy hCy
    exact ⟨⌈d0⌉₊, fun q hq L₁ μ m d J R hd hs _ z hz => (h0 q hq L₁ μ m d J R ((Nat.le_ceil _).trans (by exact_mod_cast hd)) hs z hz).2⟩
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
  obtain ⟨d13, g13⟩ := g13 Cy hCy 1
  obtain ⟨d12, g12⟩ := g12 Cy hCy
  obtain ⟨dl, dl1, hl⟩ := large hF ha0 hκ
  refine ⟨⌈max dU (max (d5 : ℝ) (max (d13 : ℝ) (max (d12 : ℝ) dl)))⌉₊, fun q hq L₁ μ m d J R hd hs he2 a ha => ?_⟩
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
  have ff := hf F hF hτ q s₀ _ μ m d J (lt_max_of_lt_left hCK9) s4 sy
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

end FHG
#print axioms FHG.G14_of
