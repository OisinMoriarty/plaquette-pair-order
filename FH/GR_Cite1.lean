/-
FH.GR_Cite1: the derivations of G_Cite1 to G_Cite4 (L_1, anchors, G.9's local inputs, G.14, density) repeated for the corrected statements of
GR_Stmt. Text copied, namespace changed: it checks that the corrections break nothing. No axioms, no `sorry`.
-/
import FH.GR_Stmt
import FH.G_Cite4
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR
open FH FHG
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}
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

def Facts (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ (q : Par) s₀ CK μ m (d J : ℕ), 0 < CK → 4 ≤ d →
  Hyp9 rk M F q s₀ CK μ m d J → Facts14 M F q μ m d J

theorem Hyp9.mono {s₀ C C' μ m : ℝ} {d J : ℕ} (h : C ≤ C') (H : Hyp9 rk M F q s₀ C' μ m d J) : Hyp9 rk M F q s₀ C μ m d J :=
  ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.mono (mul_le_mul_of_nonneg_right h (by positivity))⟩

set_option maxHeartbeats 3000000 in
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


/-- the first half of `G_17` alone -/
def G17a (rk : RankRule) (M : Model) (h : HC) (Cper e2s C Cs : ℝ) (F : Fix3) (s₀ : ℝ) (t : Thr) : Prop :=
  ∀ e, 0 < e → e ≤ 1 / 20 → (C * e) ^ F.ξ ≤ 1 / 2 → ∃ Ce > 0, ∃ D0, ∀ q : Par, ∀ L₁ μ m (Q : Box) (lam : Record) (ext : ExtM) (H Hact : ℝ≥0∞)
    (b : Fin 3 → ℝ), D0 ≤ Q.s → SPrAll rk M F q t s₀ Q.s → InI M F q Q.s μ → Sub M q.ε μ m →
    (∀ d : ℕ, Even d → (1 - 4 * e) * Q.s ≤ d → (d : ℝ) ≤ (1 - e) * Q.s → Hyp14 M F q h e2s L₁ μ d d) →
    Q.IsCube → WallOk Q lam ext → B10 (prm M F q μ m) Q.s H b → er (1 / 2 * cstar F.X.P₀ * Q.s ^ F.ξ) ≤ H → B9 (prm M F q μ m) Q.s H Hact →
    upper (Zu M F q μ m Q.s (gOf Hact) b ext Q lam fun _ => 1) ((prm M F q μ m).p * Q.vol + (Cper + C * e * (1 + F.X.C₁)) * sq3 b * Q.vol +
      Cs * (1 + F.X.C₂) * e ^ F.σ * Q.s ^ (2 + F.σ) + Ce * Q.s ^ (2 + F.κs) * Real.log (2 * Q.s))

/-- one `e ≤ e₁`, before `C₂`, with `(Ce)^ξ ≤ ½`, `C e (1+C₁) ≤ C₁/8` for every `C₁ ≥ 8 C_per`, `C_σ(1+C₂)e^σ ≤ C₂/8` for every `C₂ ≥ 1` -/
theorem choose_ev {C Cs Cper σ ξ : ℝ} (hC : 0 < C) (hs : 0 < Cs) (hp : 0 < Cper) (hσ : 0 < σ) (hξ : 0 < ξ) : ∃ e, 0 < e ∧ e ≤ 1 / 20 ∧ (C * e) ^ ξ ≤ 1 / 2 ∧
    (∀ C1, 8 * Cper ≤ C1 → C * e * (1 + C1) ≤ C1 / 8) ∧ ∀ C2, 1 ≤ C2 → Cs * (1 + C2) * e ^ σ ≤ C2 / 8 := by
  have k : 0 < 1 + 1 / (8 * Cper) := by positivity
  obtain ⟨e, e0, e1, e2, e3, e4⟩ := Fin.choose_e (C := C * (1 + 1 / (8 * Cper))) (mul_pos hC k) hs hσ hξ
  refine ⟨e, e0, e1, le_trans (Real.rpow_le_rpow (by positivity) ?_ hξ.le) e2, fun C1 h => ?_, e4⟩
  · have : 0 ≤ C * (1 / (8 * Cper)) * e := by positivity
    linarith
  · have c0 : 0 < C1 := by linarith
    refine le_trans ?_ (e3 C1 c0.le)
    have : 1 ≤ 1 / (8 * Cper) * C1 := by rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
    have := mul_le_mul_of_nonneg_left this (mul_pos hC e0).le
    linarith

/-- (G35) follows from (G34) with one `e` for all `C₁, C₂` with `C₁ ≥ 8 C_per`, `C₂ ≥ 1` -/
theorem G17_of {h : HC} {Cper e2s : ℝ} (hp : 0 < Cper) (H : ∃ C > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ Cs > 0, G17a rk M h Cper e2s C Cs F s₀ t) :
    G_17 rk M h Cper e2s := by
  obtain ⟨C, hC, H⟩ := H
  refine ⟨C, hC, fun F hF hτ s₀ => ?_⟩
  obtain ⟨t, Cs, hCs, H⟩ := H F hF hτ s₀
  have s0 : 0 < F.σ := by have := hF.x.g11.1; unfold Fix3.σ; linarith
  have xi : 0 < F.ξ := by have a := hF.x.g11; unfold Fix3.ξ; linarith [a.1, a.2.2.2.2.2.1]
  have C10 := hF.x.pos.2.2.2.1; have C21 := hF.x.pos.2.2.2.2.1
  refine ⟨t, Cs, hCs, H, fun h8 => ?_⟩
  obtain ⟨e, e0, e1, e2, e3, e4⟩ := choose_ev hC hCs hp s0 xi
  obtain ⟨Ce, hCe, D0, H⟩ := H e e0 e1 e2
  obtain ⟨D1, h1⟩ := eventually_atTop.1 (Fin.shell (Ce := Ce) (show F.κs < F.σ by unfold Fix3.κs; linarith) (show 0 < F.X.C₂ / 8 by linarith))
  refine ⟨e, e0, e1, max (max D0 D1) 1, fun q L₁ μ m Q lam ext HH Hact b hD hs hi hsub hd hQ hw hb hH hH' => ?_⟩
  have a1 := H q L₁ μ m Q lam ext HH Hact b ((le_max_left _ _).trans ((le_max_left _ _).trans hD)) hs hi hsub hd hQ hw hb hH hH'
  have a2 := h1 Q.s ((le_max_right _ _).trans ((le_max_left _ _).trans hD))
  have s1 : 1 ≤ Q.s := (le_max_right _ _).trans hD
  have v0 : 0 ≤ Q.vol := by have := Q.hlen; unfold Box.vol; positivity
  refine le_trans a1 (EReal.coe_le_coe_iff.2 ?_)
  have b1 : (Cper + C * e * (1 + F.X.C₁)) * (sq3 b * Q.vol) ≤ F.X.C₁ / 4 * (sq3 b * Q.vol) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sq_nonneg _) v0)
    linarith [e3 _ h8]
  have b2 := mul_le_mul_of_nonneg_right (e4 _ C21) (show 0 ≤ Q.s ^ (2 + F.σ) by positivity)
  linarith

/-! ## the density -/

/-- "(G36) is unchanged" on a further subsequence -/
theorem QLim.sub {c : ℕ → Mem} {qj qq} (h : QLim M F c qj qq) {φ : ℕ → ℕ} (hφ : StrictMono φ) : QLim M F (c ∘ φ) qj qq :=
  ⟨fun j hj z => (h.1 j hj z).comp hφ.tendsto_atTop, h.2⟩

theorem QLim.uniq {c : ℕ → Mem} {qj qj' qq qq'} (h : QLim M F c qj qq) (h' : QLim M F c qj' qq') : (∀ j ≥ 1, qj j = qj' j) ∧ qq = qq' := by
  have a : ∀ j ≥ 1, qj j = qj' j := fun j hj => funext fun z => EReal.coe_injective (tendsto_nhds_unique (h.1 j hj z) (h'.1 j hj z))
  refine ⟨a, funext fun z => tendsto_nhds_unique (h.2 z) ((h'.2 z).congr' ?_)⟩
  filter_upwards [eventually_ge_atTop 1] with j hj; rw [a j hj]

/-- D.16/D.17 and F.21: two subsequences of one sequence with a common refinement carry the same `q` -/
theorem QLim.common {c : ℕ → Mem} {φ ψ α β : ℕ → ℕ} {qj qj' qq qq'} (h : QLim M F (c ∘ φ) qj qq) (h' : QLim M F (c ∘ ψ) qj' qq')
    (hα : StrictMono α) (hβ : StrictMono β) (e : φ ∘ α = ψ ∘ β) : qq = qq' := by
  have a := h.sub hα; have b := h'.sub hβ
  rw [Function.comp_assoc] at a b; rw [e] at a
  exact (a.uniq b).2

theorem cvx_lim {f : ℕ → (Fin 3 → ℝ) → ℝ} {g : (Fin 3 → ℝ) → ℝ} (hf : ∀ᶠ n in atTop, Cvx (f n)) (h : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) : Cvx g := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  refine le_of_tendsto_of_tendsto (h _) (((h x).const_mul a).add ((h y).const_mul b)) ?_
  filter_upwards [hf] with n hn
  exact hn.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- G.18: the statements about `q` follow from those about the `q_j`; the limit in `j` exists because the `q_j` increase and are bounded -/
theorem q_of_qj {qj : ℕ → (Fin 3 → ℝ) → ℝ} {C3 : ℝ} (b : ∀ j ≥ 1, ∀ z, 0 ≤ qj j z ∧ qj j z ≤ C3 * sq3 z ∧ qj j z ≤ qj (j + 1) z)
    (cv : ∀ j ≥ 1, Cvx (qj j)) : ∃ qq, (∀ z, Tendsto (fun j => qj j z) atTop (𝓝 (qq z))) ∧ Cvx qq ∧ (∀ z, 0 ≤ qq z ∧ qq z ≤ C3 * sq3 z) ∧ ∀ j ≥ 1, ∀ z, qj j z ≤ qq z := by
  have mono : ∀ z, Monotone fun j => qj (j + 1) z := fun z => monotone_nat_of_le_succ fun j => (b (j + 1) (by omega) z).2.2
  have bdd : ∀ z, BddAbove (Set.range fun j => qj (j + 1) z) := fun z => ⟨C3 * sq3 z, by rintro _ ⟨j, rfl⟩; exact (b (j + 1) (by omega) z).2.1⟩
  have L : ∀ z, Tendsto (fun j => qj j z) atTop (𝓝 (⨆ j, qj (j + 1) z)) := fun z => (tendsto_add_atTop_iff_nat 1).1 (tendsto_atTop_ciSup (mono z) (bdd z))
  refine ⟨fun z => ⨆ j, qj (j + 1) z, L, cvx_lim ((eventually_ge_atTop 1).mono cv) L, fun z => ⟨?_, ?_⟩, fun j hj z => ?_⟩
  · exact ge_of_tendsto (L z) ((eventually_ge_atTop 1).mono fun j hj => (b j hj z).1)
  · exact le_of_tendsto (L z) ((eventually_ge_atTop 1).mono fun j hj => (b j hj z).2.1)
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact le_ciSup (bdd z) i

/-- G.19 and the box in G.20, last limit: `x_n ≤ (1-ϑ_j) q_j + C ϑ_j + o_j(1)` for every `j`, `ϑ_j → 0` -/
theorem last_j {x : ℕ → ℝ} {qj th : ℕ → ℝ} {qq C : ℝ} (hq : Tendsto qj atTop (𝓝 qq)) (ht : Tendsto th atTop (𝓝 0))
    (h : ∀ᶠ j in atTop, ∀ et > 0, ∀ᶠ n in atTop, x n ≤ (1 - th j) * qj j + C * th j + et) : ∀ et > 0, ∀ᶠ n in atTop, x n ≤ qq + et := by
  intro et het
  have l : Tendsto (fun j => (1 - th j) * qj j + C * th j) atTop (𝓝 ((1 - 0) * qq + C * 0)) :=
    ((tendsto_const_nhds.sub ht).mul hq).add (tendsto_const_nhds.mul ht)
  obtain ⟨j, h1, h2⟩ := (h.and (l.eventually (ge_mem_nhds (show (1 - 0) * qq + C * 0 < qq + et / 2 by linarith)))).exists
  filter_upwards [h1 (et / 2) (by linarith)] with n hn
  linarith


end FHGR
#print axioms FHGR.exists_L1
#print axioms FHGR.hyp9
#print axioms FHGR.G14_of
#print axioms FHGR.G17_of
#print axioms FHGR.q_of_qj
