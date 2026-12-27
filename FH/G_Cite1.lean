/-
FH.G_Cite1: the setting of G.3 as proved statements. (1) slopes near `I_d` lie in `I_R`, with a threshold that does not see `ε₀`;
(2) existence of `L₁` from F.19, G.10 and Part H (no circle); (3) S-prior and (G7) give the hypotheses of G.9, G.5, G.6 at every torus
that is used. No axioms, no `sorry`; named assumptions are the hypotheses shown.
-/
import FH.G_Stmt3
import FH.G_Fin
open Filter Topology
noncomputable section
namespace FHG
open FH
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}

theorem Fix3.Ok.gpos (h : F.Ok) : 0 < F.γ := by
  have a := h.x.g11; have b := h.x.g12; unfold Fix3.γ; linarith [a.1, a.2.2.2.2.1, b.2.2]
theorem Fix3.Ok.glt (h : F.Ok) : F.γ < 1 / 2 := h.x.g2

/-! ## (1) slope windows -/

theorem InI.mono {D D' μ : ℝ} (hF : F.Ok) (hM : M.Ok) (he : 0 < q.ε₀) (h0 : 0 < D) (h : D ≤ D') (hi : InI M F q D' μ) : InI M F q D μ := by
  refine hi.trans ?_
  have : D' ^ (-F.δμ) ≤ D ^ (-F.δμ) := Real.rpow_le_rpow_of_nonpos h0 h (by have := hF.gpos; unfold Fix3.δμ; linarith)
  have := mul_le_mul_of_nonneg_left this (mul_pos hM.pos.2.2.2.2 he).le
  linarith

/-- G.3: "on large sides all slopes within `C d^{-γ} + C R^{-1/2}` of `I_d` lie in `I_R`". `d₀` is chosen before `q`: it depends on `C`, `θ`,
`γ` and `c_μ`, not on `ε₀`. This uses `d ≥ ε₀^{-A}`, `A = 5/γ`, `δ_μ = γ/2`. -/
theorem window (hF : F.Ok) (hM : M.Ok) (C : ℝ) (hC : 0 < C) : ∃ d0 : ℝ, ∀ q : Par, 0 < q.ε₀ → ∀ d R : ℝ, d0 ≤ d → q.ε₀ ^ (-F.A) ≤ d →
    F.θ * d / 2 ≤ R → R ≤ F.θ * d → ∀ μ w, InI M F q d μ → |w| ≤ C * d ^ (-F.γ) + C * R ^ (-(1 / 2) : ℝ) → InI M F q R (μ + w) := by
  have g0 := hF.gpos; have g1 := hF.glt; have cm := hM.pos.2.2.2.2; obtain ⟨t0, t1⟩ := hF.θ
  set k := (8 : ℝ) ^ F.δμ - 1
  have dp : 0 < F.δμ := by unfold Fix3.δμ; linarith
  have k0 : 0 < k := by have := Real.one_lt_rpow (show (1 : ℝ) < 8 by norm_num) dp; simp only [k]; linarith
  set C1 := C + C * (F.θ / 2) ^ (-(1 / 2) : ℝ)
  have C10 : 0 < C1 := by positivity
  obtain ⟨d0, h0⟩ := eventually_atTop.1 ((tendsto_rpow_atTop (show 0 < 3 * F.γ / 10 by linarith)).eventually_ge_atTop (C1 / (M.cμ * k)))
  refine ⟨max d0 1, fun q he d R hd hA hR1 hR2 μ w hi hw => ?_⟩
  have d1 : 1 ≤ d := (le_max_right _ _).trans hd
  have dpos : 0 < d := by linarith
  have big := h0 d ((le_max_left _ _).trans hd)
  rw [div_le_iff₀ (by positivity)] at big
  have Rp : 0 < R := lt_of_lt_of_le (by positivity) hR1
  -- `ε₀ ≥ d^{-γ/5}`
  have e1 : d ^ (-(F.γ / 5)) ≤ q.ε₀ := by
    have : q.ε₀ = (q.ε₀ ^ (-F.A)) ^ (-(F.γ / 5)) := by
      rw [← Real.rpow_mul he.le, show -F.A * -(F.γ / 5) = 1 by unfold Fix3.A; field_simp, Real.rpow_one]
    rw [this]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hA (by linarith)
  -- `R^{-δ} ≥ (1+k) d^{-δ}`
  have e2 : (1 + k) * d ^ (-F.δμ) ≤ R ^ (-F.δμ) := by
    have a : (F.θ * d) ^ (-F.δμ) ≤ R ^ (-F.δμ) := Real.rpow_le_rpow_of_nonpos Rp hR2 (by linarith)
    rw [Real.mul_rpow t0.le dpos.le] at a
    have b : 1 + k ≤ F.θ ^ (-F.δμ) := by
      have := Real.rpow_le_rpow_of_nonpos t0 t1 (show -F.δμ ≤ 0 by linarith)
      rw [show (1 / 8 : ℝ) = 8⁻¹ by norm_num, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv] at this
      simp only [k]; linarith
    exact (mul_le_mul_of_nonneg_right b (by positivity)).trans a
  have e3 : R ^ (-(1 / 2) : ℝ) ≤ (F.θ / 2) ^ (-(1 / 2) : ℝ) * d ^ (-F.γ) := by
    have a : R ^ (-(1 / 2) : ℝ) ≤ (F.θ / 2 * d) ^ (-(1 / 2) : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    rw [Real.mul_rpow (by positivity) dpos.le] at a
    exact a.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le d1 (by linarith)) (by positivity))
  have e4 : |w| ≤ C1 * d ^ (-F.γ) := by
    have := mul_le_mul_of_nonneg_left e3 hC.le
    calc |w| ≤ _ := hw
      _ ≤ C * d ^ (-F.γ) + C * ((F.θ / 2) ^ (-(1 / 2) : ℝ) * d ^ (-F.γ)) := by linarith
      _ = _ := by simp only [C1]; ring
  have e5 : C1 * d ^ (-F.γ) ≤ M.cμ * q.ε₀ * (k * d ^ (-F.δμ)) := by
    have s : d ^ (3 * F.γ / 10) * d ^ (-F.γ) = d ^ (-(F.γ / 5)) * d ^ (-F.δμ) := by
      rw [← Real.rpow_add dpos, ← Real.rpow_add dpos]; congr 1; unfold Fix3.δμ; ring
    calc C1 * d ^ (-F.γ) ≤ d ^ (3 * F.γ / 10) * (M.cμ * k) * d ^ (-F.γ) := mul_le_mul_of_nonneg_right big (by positivity)
      _ = M.cμ * k * d ^ (-F.δμ) * d ^ (-(F.γ / 5)) := by rw [mul_right_comm, s]; ring
      _ ≤ M.cμ * k * d ^ (-F.δμ) * q.ε₀ := mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = _ := by ring
  have e6 := mul_le_mul_of_nonneg_left e2 (mul_pos cm he).le
  unfold InI at hi ⊢
  calc |μ + w| ≤ |μ| + |w| := abs_add_le _ _
    _ ≤ _ := by nlinarith

/-! ## thresholds -/

/-- common strengthening of two sets of largeness conditions -/
def Thr.sup (t t' : Thr) : Thr := ⟨max t.Df0 t'.Df0, fun a b c d => max (t.Rmin a b c d) (t'.Rmin a b c d), min t.em t'.em, lt_min t.pos t'.pos⟩
theorem Par.Ok.left {t t' : Thr} (h : q.Ok F (t.sup t')) : q.Ok F t :=
  ⟨⟨(le_max_left _ _).trans h.Df.1, h.Df.2⟩, h.Λ, h.r, h.e0, ⟨h.R.1, (le_max_left _ _).trans h.R.2⟩, h.e.1, h.e.2.1, h.e.2.2.1, h.e.2.2.2.trans (min_le_left _ _)⟩
theorem Par.Ok.right {t t' : Thr} (h : q.Ok F (t.sup t')) : q.Ok F t' :=
  ⟨⟨(le_max_right _ _).trans h.Df.1, h.Df.2⟩, h.Λ, h.r, h.e0, ⟨h.R.1, (le_max_right _ _).trans h.R.2⟩, h.e.1, h.e.2.1, h.e.2.2.1, h.e.2.2.2.trans (min_le_right _ _)⟩
/-- the conditions can be satisfied: item 4 and item 5 can be chosen in their order -/
theorem Par.exists_ok (t : Thr) : ∃ q : Par, q.Ok F t := by
  set D := max t.Df0 1
  have D1 : 1 ≤ D := le_max_right _ _
  set L := D ^ 4; set r := Real.exp (2 * L ^ 2); set e := Real.exp (-(4 * L ^ 2)) / D; set R := max r (t.Rmin D L r e)
  have e0 : 0 < e := by positivity
  have ee : e ≤ Real.exp (-(4 * L ^ 2)) := div_le_self (Real.exp_pos _).le D1
  have e1 : e * D ≤ 1 := by simp only [e]; rw [div_mul_cancel₀ _ (by positivity)]; exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg L])
  exact ⟨⟨D, L, r, e, R, min (e ^ (4 * F.A)) (min (Real.exp (-R)) t.em)⟩, ⟨le_max_left _ _, D1⟩, le_rfl, le_rfl, ⟨e0, ee, e1⟩,
    ⟨le_max_left _ _, le_max_right _ _⟩, lt_min (by positivity) (lt_min (Real.exp_pos _) t.pos), min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

/-! ## (2) existence of `L₁` -/

theorem Inp.mono {s₀ μ m S S' : ℝ} (h : S ≤ S') (H : Inp rk M F q s₀ μ m S') : Inp rk M F q s₀ μ m S :=
  ⟨fun s h1 h2 => H.1 s h1 (h2.trans h), H.2⟩

/-- NAMED: Theorem C.11 at circumference `R`: the prefix `Φ^{[J(R)]}` obeys (A1), given the local inputs at sides `≤ R/2` (they contain
`2(log(2+R))^M` for large `R`), threshold on the constants up to `R₀` -/
def C11at (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ q : Par, ∃ L0 : ℝ, ∀ ε,
  Par.Ok F t { q with ε := ε } → ∀ R : ℕ, L0 ≤ R → ∀ μ m, InI M F q R μ → Sub M ε μ m → Inp rk M F { q with ε := ε } s₀ μ m (R / 2) →
    PotOkM q.ε₀ (Pref M F { q with ε := ε } μ R)

/-- `L₁` of G.3 exists. Order: items 1–3, thresholds, items 4–5 without `ε`, `L₁`, then `ε`. Proposition F.19 is applied at `ℓ ≤ R/2`; its
S-prior(`ℓ`) contains neither (G7) nor `L₁`. -/
theorem exists_L1 (hM : M.Ok) (f19 : F_19 rk M) (g10 : G_10 rk M) (c11 : C11at rk M) (pH : PartH_all rk M) :
    ∃ h : HC, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ q : Par, ∃ L₁ : ℝ, 1 ≤ L₁ ∧ IsL1 rk M F q t h s₀ L₁ := by
  obtain ⟨h, pH⟩ := pH
  refine ⟨h, fun F hF hτ s₀ => ?_⟩
  obtain ⟨t1, f19⟩ := f19 F hF hτ s₀
  obtain ⟨t2, g10⟩ := g10 F hF hτ s₀
  obtain ⟨t3, c11⟩ := c11 F hF hτ s₀
  obtain ⟨t4, pH⟩ := pH F hF hτ
  refine ⟨(t1.sup t2).sup (t3.sup t4), fun q => ?_⟩
  obtain ⟨c, hc, s1, f19⟩ := f19 q
  obtain ⟨L2, g10⟩ := g10 (2 * b₀) dvd_rfl (by norm_num [b₀]) q c hc
  obtain ⟨L3, c11⟩ := c11 q
  obtain ⟨L4, pH⟩ := pH q
  refine ⟨max 1 (max (2 * |s1| + 2048) (max L2 (max L3 L4))), le_max_left _ _, fun ε he R hR hL hin => ?_⟩
  have l1 : 2 * |s1| + 2048 ≤ (R : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have l2 : (L2 : ℝ) ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have l3 : L3 ≤ (R : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL)))
  have l4 : L4 ≤ (R : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL)))
  have Rp : (0 : ℝ) < R := by linarith [abs_nonneg s1]
  have e0 : 0 < q.ε₀ := he.e0.1
  -- `ℓ`
  have el1 : (ellOf (2 * b₀) R : ℝ) ≤ R / 2 := by
    have : ellOf (2 * b₀) R ≤ R / 2 := Nat.mul_div_le _ _
    calc (ellOf (2 * b₀) R : ℝ) ≤ ((R / 2 : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ R / 2 := Nat.cast_div_le
  have el2 : (R : ℝ) / 2 - 1024 ≤ ellOf (2 * b₀) R := by
    have : R ≤ 2 * ellOf (2 * b₀) R + 2048 := by simp only [ellOf, b₀]; omega
    have : (R : ℝ) ≤ 2 * ellOf (2 * b₀) R + 2048 := by exact_mod_cast this
    linarith
  have elp : (0 : ℝ) < ellOf (2 * b₀) R := by
    have : (512 : ℕ) ≤ ellOf (2 * b₀) R := by
      have : (2048 : ℝ) ≤ R := by linarith [abs_nonneg s1]
      have : 2048 ≤ R := by exact_mod_cast this
      simp only [ellOf, b₀]; omega
    have : (512 : ℝ) ≤ ellOf (2 * b₀) R := by exact_mod_cast this
    linarith
  have top : ∀ μ m, InI M F q R μ → Sub M ε μ m → Top10 rk M F { q with ε := ε } μ m R := by
    intro μ m hμ hs J hJ hJ0
    have I := hin μ m hμ hs
    refine g10 ε he.left.right μ m R J (by exact_mod_cast l2) hR hJ hJ0 (InI.mono hF hM e0 (by linarith) (by linarith) hμ) hs I ?_
    refine f19 _ (by linarith [le_abs_self s1]) ε μ m (InI.mono (q := { q with ε := ε }) hF hM e0 elp (by linarith) hμ) hs ⟨he.left.left, I.mono ?_⟩
    have g := hF.x.gap.1
    nlinarith
  refine ⟨top, pH ε he.right.right R l4 hR fun μ m hμ hs => ⟨top μ m hμ hs, c11 ε he.right.left R l3 μ m hμ hs (hin μ m hμ hs)⟩⟩

/-! ## (3) the hypotheses of G.14 from S-prior and (G7) -/

/-- `ε₀^{-A} ≤ D_*` and `D_* > 0` -/
theorem Dst_pos (L₁ : ℝ) (he : 0 < q.ε₀) : 0 < Dst F q L₁ := lt_of_lt_of_le (Real.rpow_pos_of_pos he _) (le_max_left _ _)

/-- (G7) can be met by `ε` after `L₁`: `ε` is the last constant -/
theorem G7_last (L₁ : ℝ) (he : 0 < q.ε₀) : 0 < Dst F q L₁ ^ (-4 : ℝ) := Real.rpow_pos_of_pos (Dst_pos L₁ he) _

/-- `[ε] ≤ d^{-4}` for every `d`, by (G7): small sides `d ≤ D_*`, `ε ≤ D_*^{-4}` -/
theorem brk_le {L₁ : ℝ} {d : ℕ} (hd : 1 ≤ d) (g7 : G7 F q L₁) : brk F q L₁ d ≤ (d : ℝ) ^ (-4 : ℝ) := by
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold brk; split_ifs with h
  · exact g7.trans (Real.rpow_le_rpow_of_nonpos d0 h (by norm_num))
  · positivity

/-- For every torus side `d ≤ D` and every even `R ∈ [θd/2, θd]`: `AnchorHyp` holds. `L₁` as in G.3, (G7) not needed here; local inputs at
sides `≤ R/2 ≤ θD/2`, for **every** slope of `I_R` (also those outside `I_D`). `d₀` depends on `θ, τ`. -/
theorem anchor (hF : F.Ok) (hM : M.Ok) {t : Thr} {h : HC} {s₀ : ℝ} : ∃ d0 : ℝ, ∀ q : Par, q.Ok F t → ∀ L₁, 1 ≤ L₁ → IsL1 rk M F q t h s₀ L₁ →
    ∀ D, SPrAll rk M F q t s₀ D → ∀ d R : ℕ, d0 ≤ d → (d : ℝ) ≤ D → Even R → F.θ * d / 2 ≤ R → (R : ℝ) ≤ F.θ * d →
      AnchorHyp M F q h L₁ d R := by
  obtain ⟨t0, t1⟩ := hF.θ
  have τ0 := hM.pos.1
  refine ⟨4 * M.τ / F.θ + 1, fun q hq L₁ hL1 hL D hD d R hd hdD hev h1 h2 => ⟨⟨hev, h1, h2⟩, fun hlarge => ?_⟩⟩
  have d1 : (0 : ℝ) < d := by have : 0 < 4 * M.τ / F.θ := by positivity
                              linarith
  have Rp : (0 : ℝ) < R := lt_of_lt_of_le (by positivity) h1
  have R2 : 2 * M.τ ≤ R := by
    have : 4 * M.τ ≤ d * F.θ := by rw [← div_le_iff₀ t0]; linarith
    linarith
  have RL : L₁ ≤ (R : ℝ) := by
    have a : 4 * L₁ / F.θ < d := (le_max_right _ _).trans_lt hlarge
    rw [div_lt_iff₀ t0] at a; linarith
  set k := ⌈(R : ℝ) / (2 * M.τ)⌉₊
  have k1 : (R : ℝ) / (2 * M.τ) ≤ k := Nat.le_ceil _
  have k2 : (k : ℝ) < R / (2 * M.τ) + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [div_le_iff₀ (by positivity)] at k1
  have k3 : (k : ℝ) * (2 * M.τ) < R + 2 * M.τ := by
    have := mul_lt_mul_of_pos_right k2 (show 0 < 2 * M.τ by positivity)
    rwa [add_mul, div_mul_cancel₀ _ (by positivity), one_mul] at this
  have b1 : (R : ℝ) ^ 2 ≤ 2 * R * k * M.τ := by nlinarith
  have b2 : 2 * R * k * M.τ ≤ 2 * (R : ℝ) ^ 2 := by nlinarith
  have b3 : ∃ j : ℕ, 2 * R * k * M.τ / M.τ = 2 * (R : ℝ) * j := ⟨k, by field_simp⟩
  refine ⟨2 * R * k * M.τ, ⟨hev, h1, h2, ⟨b1, b2⟩, b3⟩, ?_⟩
  have := (hL q.ε hq R hev RL fun μ m hμ hs => ⟨fun s s1 s2 => hD.2.1 s μ m s1 ?_ ?_ hs, hD.2.2 R μ m Rp hμ hs⟩).2 _ b1 b2 b3
  · exact this
  · have g := (hF.x.gap.2.trans (min_le_right _ _))
    nlinarith
  · have s0 : 0 < s := by have := hq.Df.2; linarith
    exact InI.mono hF hM hq.e0.1 s0 (by linarith) hμ

/-- even anchors exist once `θd ≥ 4` -/
theorem exists_R {d : ℕ} (h : 4 ≤ F.θ * d) : ∃ R : ℕ, Even R ∧ F.θ * d / 2 ≤ R ∧ (R : ℝ) ≤ F.θ * d := by
  refine ⟨2 * ⌊F.θ * d / 2⌋₊, even_two_mul _, ?_, ?_⟩ <;> push_cast
  · have := Nat.lt_floor_add_one (F.θ * d / 2); linarith
  · have := Nat.floor_le (show 0 ≤ F.θ * d / 2 by linarith); linarith

/-- The local inputs of Theorem G.9 at a torus of side `d ≤ (1-c_gap)D` come from S-prior(`D`). `d₀` depends on `C_K` and exponents; it uses `κ_s < ξ₁`,
which follows from (G2). -/
theorem hyp9 (hF : F.Ok) (hM : M.Ok) {t : Thr} {s₀ : ℝ} (CK : ℝ) : ∃ d0 : ℝ, ∀ q : Par, q.Ok F t → ∀ D, SPrAll rk M F q t s₀ D →
    ∀ (d J : ℕ), d0 ≤ d → (d : ℝ) ≤ (1 - F.X.cgap) * D → TorOk F d J → ∀ μ m, InI M F q d μ → Sub M q.ε μ m → Hyp9 rk M F q s₀ CK μ m d J := by
  have g1 := hF.glt; have g0 := hF.gpos
  have ks : 0 < F.κs := by have := hF.x.g11.1; unfold Fix3.κs Fix3.σ; linarith
  have xi : 0 < F.ξ := by have a := hF.x.g11; unfold Fix3.ξ; linarith [a.1, a.2.2.2.2.2.1]
  have ex : F.κs / F.ξ < 1 := by have := hF.g2; rw [mul_div_assoc] at this; linarith [div_pos ks xi]
  have T : ∀ᶠ d : ℝ in atTop, CK * d ^ (F.κs / F.ξ) ≤ d := by
    filter_upwards [(tendsto_rpow_atTop (show 0 < 1 - F.κs / F.ξ by linarith)).eventually_ge_atTop CK, eventually_gt_atTop 0] with d h1 h2
    calc CK * d ^ (F.κs / F.ξ) ≤ d ^ (1 - F.κs / F.ξ) * d ^ (F.κs / F.ξ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = d := by rw [← Real.rpow_add h2]; simp
  obtain ⟨d0, h0⟩ := eventually_atTop.1 T
  refine ⟨max d0 1, fun q hq D hD d J hd hdD hT μ m hμ hs => ⟨hT, hμ, hs, fun s s1 s2 => ?_, hD.2.2 d μ m ?_ hμ hs⟩⟩
  · have a := h0 d ((le_max_left _ _).trans hd)
    have s0 : 0 < s := by have := hq.Df.2; linarith
    exact hD.2.1 s μ m s1 (by linarith) (InI.mono hF hM hq.e0.1 s0 (by linarith) hμ) hs
  · have := (le_max_right _ _).trans hd; linarith

end FHG
#print axioms FHG.window
#print axioms FHG.Par.exists_ok
#print axioms FHG.exists_L1
#print axioms FHG.anchor
#print axioms FHG.hyp9
