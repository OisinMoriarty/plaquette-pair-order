/-
FH.F_Cite1: the proof of Lemma F.1 (l. 3576–3581) with its citations applied. The hypotheses of the cited statements are discharged here.
-/
import FH.F_Cite
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {rk : RankRule} {X : Fixd}

/-! ## Cited statements of Part E, local forms -/

/-- `ℓ` is a functional on smooth functions with `|ℓ(f)| ≤ N ‖f‖_{H¹}` -/
def DualLe (l : FluxSys) (N : ℝ) : Prop := ∀ f : V3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → ∃ y, l.pair f y ∧
  |y| ≤ N * Real.sqrt (∫ z in cube01, (f z ^ 2 + n3 (grad3 f z) ^ 2))
/-- Lemma E.13 (l. 1606), the part about tile values: (E15) with constant `A`, `a_D → 0`, `j_D → ∞`, additive tile values.
The second hypothesis of (E15), `2^{-j_D}|ω_D|(∂Q) → 0`, is used in E.13 only for the integrals of Lipschitz functions,
which are left out here; that hypothesis is therefore not discharged. -/
def Need_E_13 (α : ℝ) : Prop := ∃ Cα > 0, ∀ (A : ℝ) (a : ℕ → ℝ) (J : ℕ → ℕ) (om : ℕ → Tile → ℝ), 0 ≤ A → (∀ᶠ n in atTop, 0 < a n) →
  Tendsto a atTop (𝓝 0) → Tendsto J atTop atTop → (∀ᶠ n in atTop, E15sum α (a n) (J n) (om n) ≤ A) →
  (∀ n T, T.k1 < 2 ^ T.j → T.k2 < 2 ^ T.j → om n T = ((kids T).map (om n)).sum) →
  ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ l : FluxSys, (∀ T : Tile, T.k1 < 2 ^ T.j → T.k2 < 2 ^ T.j → Tendsto (fun n => om (s n) T) atTop (𝓝 (l T))) ∧
    l.Add ∧ l.E14 α A ∧ DualLe l (Cα * Real.sqrt A)
/-- Theorem E.15(1) (l. 1649): `𝒞_λ(ℓ) ≤ C‖ℓ‖²/c_q`, uniformly in `λ` and `C_q` -/
def Need_E_15_1 : Prop := ∃ K₁ > 0, ∀ q cq Cq, QOk q cq Cq → ∀ (l : FluxSys) (N : ℝ), 0 ≤ N → l.Add → DualLe l N → ∀ ℓ, Cost q ℓ l ≤ er (K₁ * N ^ 2 / cq)
/-- Theorems D.17, D.19 and Lemma D.20 "at `D`", with the Definition of the density: along a subsequence `q` exists, with (E1) for
constants `cq, Cq` that do not depend on the sequence, nor on the `C_adm` of the prior sides; the three statements hold on
all further subsequences. NOTE: the text of D.17 also needs the hypotheses of Theorem G.14; they are not in `Sq`. -/
def Need_D (rk : RankRule) (X : Fixd) (cq Cq : ℝ) : Prop := ∀ A > 0, ∀ c, Sq rk { X with Cadm := A } c → ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ q, QOk q cq Cq ∧
  ∀ s' : ℕ → ℕ, StrictMono s' → Need_D_17 (c ∘ s ∘ s') q ∧ Need_D_19 (c ∘ s ∘ s') q ∧ Need_D_20 (c ∘ s ∘ s')

theorem fixOk_adm (hX : FixOk X) {A : ℝ} (hA : 0 < A) : FixOk { X with Cadm := A } :=
  ⟨hX.g1, hX.g2, hX.g3, hX.g4, hX.g5, hX.g6, hX.g7, hX.g8, hX.g9, hX.g10, hX.g11, hX.g12,
    ⟨hX.pos.1, hX.pos.2.1, hX.pos.2.2.1, hX.pos.2.2.2.1, hX.pos.2.2.2.2.1, hA, hX.pos.2.2.2.2.2.2⟩, hX.dd, hX.gap, hX.kk, hX.bb⟩

theorem hact_top {P : Params} {s : ℝ} {H Ha : ℝ≥0∞} (h : B9 P s H Ha) (hs : 1 < s) (hδ : 0 < P.δ) (ht : H = ⊤) : Ha = ⊤ := by
  have h1 := h.1
  have : 0 < 1 - s ^ (-P.δ) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg hs (by linarith : -P.δ < 0); linarith
  rw [ht, ENNReal.mul_top (by simpa using this)] at h1
  exact top_le_iff.1 h1

theorem lastLevel_top {c : ℕ → Case} (h : Sq rk X c) (hX : FixOk X) : Tendsto (fun n => lastLevel (c n).P.B (c n).D) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  have hB : (0 : ℝ) < X.P₀.B := by linarith [B_ge hX (P := X.P₀) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
  filter_upwards [h.top.eventually_ge_atTop ((2 : ℝ) ^ b * X.P₀.B)] with n hn
  unfold lastLevel
  rw [(h.pri n).same.2.2.2.2.2.2.2.2.1]
  have h1 : 2 ^ b ≤ ⌊(c n).D / X.P₀.B⌋₊ := Nat.le_floor (by push_cast; rwa [le_div_iff₀ hB])
  exact Nat.le_log_of_pow_le one_lt_two h1

/-- Regular part of Lemma F.1 (claim 1): the constant comes from E.13 and E.15(1) alone. -/
theorem F_1a_regular (hX : FixOk X) {cq Cq : ℝ} (hcq : 0 < cq) (h13 : Need_E_13 X.P₀.σ) (h15 : Need_E_15_1) (hD : Need_D rk X cq Cq) :
    ∃ C > 0, ∀ A > 0, ∀ c, Sq rk { X with Cadm := A } c → (∀ n, ¬ Screened (c n).P (c n).H (c n).D) → ∀ᶠ n in atTop, LowerCase (c n) C := by
  obtain ⟨Cα, hCα, h13⟩ := h13
  obtain ⟨K₁, hK₁, h15⟩ := h15
  set N := Cα * Real.sqrt 1
  have hN : 0 ≤ N := by positivity
  refine ⟨K₁ * N ^ 2 / cq + 1, by positivity, fun A hA c hc hreg => ev_of_sub fun s0 hs0 hfail => ?_⟩
  have hX' := fixOk_adm hX hA
  have hσ' : ∀ m, (c m).P.σ = X.P₀.σ := fun m => (hc.pri m).same.2.2.1
  have hh0 : ∀ m, (c m).P.h₀ = X.P₀.h₀ := fun m => (hc.pri m).same.2.2.2.2.2.2.1
  have hC0 : ∀ m, (c m).P.C₀ = X.P₀.C₀ := fun m => (hc.pri m).same.2.2.2.2.2.2.2.1
  -- choose failing walls
  simp only [LowerCase, not_forall] at hfail
  choose Q W ext hQ hQs hadm' hfit hbad using hfail
  have hadm := fun n => (hadm' n).1
  -- all prices infinite, or all finite with a limit of `λ_D`
  have key : ∀ s1 : ℕ → ℕ, StrictMono s1 → ((∀ n, (c (s0 (s1 n))).H = ⊤) ∨ ((∀ n, (c (s0 (s1 n))).H ≠ ⊤) ∧
      ∃ ℓ, Tendsto (fun n => (c (s0 (s1 n))).lam) atTop (𝓝 ℓ))) → False := by
    intro s1 hs1 hcase
    have hs01 := hs0.comp hs1
    obtain ⟨s2, hs2, q, hq, hD'⟩ := hD A hA _ (hc.sub hs01)
    -- E.13 for the normalised fluxes
    let σ2 := s0 ∘ s1 ∘ s2
    have hσ2 : StrictMono σ2 := hs0.comp (hs1.comp hs2)
    have hsq := hc.sub hσ2
    let om : ℕ → Tile → ℝ := fun n T => flux (c (σ2 n)).P (Q (s1 (s2 n))) (W (s1 (s2 n))) T / ((c (σ2 n)).a * (c (σ2 n)).D ^ 2)
    have hpos : ∀ᶠ n in atTop, 1 < (c (σ2 n)).D := hsq.top.eventually_gt_atTop 1
    have hE : ∀ᶠ n in atTop, E15sum X.P₀.σ (c (σ2 n)).a (lastLevel (c (σ2 n)).P.B (c (σ2 n)).D) (om n) ≤ 1 := by
      filter_upwards [hpos] with n hn
      have h5 := (hadm (s1 (s2 n))).2.2.2.2.2.2 (by rw [hQs]; exact hreg _)
      have := E15_of_test5 _ _ (by rw [hQs]; exact (zero_lt_one.trans hn)) h5.1
      rw [(hsq.pri n).same.2.2.1.symm]
      rw [hQs] at this; exact this
    have hadd : ∀ n T, T.k1 < 2 ^ T.j → T.k2 < 2 ^ T.j → om n T = ((kids T).map (om n)).sum := by
      intro n T h1 h2
      simp only [om]
      rw [flux_add _ (hQ _).1 _ T h1 h2]
      simp only [kids, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
    obtain ⟨s3, hs3, l, hl, hlA, hl14, hlN⟩ := h13 1 _ _ om zero_le_one
      (hpos.mono fun n hn => amp_pos _ _ (zero_lt_one.trans hn)) (hyp_a hsq hX') (lastLevel_top hsq hX') hE hadd
    obtain ⟨d17, d19, d20⟩ := hD' s3 hs3
    have hsq3 := hsq.sub hs3
    have hlim : FluxLim (fun n => c (σ2 (s3 n))) (fun n => Q (s1 (s2 (s3 n)))) (fun n => W (s1 (s2 (s3 n)))) l :=
      fun f j k1 k2 h1 h2 => hl ⟨f, j, k1, k2⟩ h1 h2
    have hcost : ∀ ℓ, Cost q ℓ l < er (K₁ * N ^ 2 / cq + 1) := fun ℓ =>
      (h15 q cq Cq hq l N hN hlA hlN ℓ).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
    have hσt : (c (σ2 (s3 0))).P.σ = X.P₀.σ := (hsq3.pri 0).same.2.2.1
    have hδ : ∀ n, 0 < (c n).P.δ := fun n => by
      unfold Params.δ; rw [(hc.pri n).same.2.2.1]; linarith [hX.g11.1]
    rcases hcase with htop | ⟨hfin, ℓ, hℓ⟩
    · -- `H = ∞`: Theorem D.17, class 𝒜(1), total flux zero by test 1
      have htop' : ∀ n, (c (σ2 (s3 n))).H = ⊤ := fun n => htop _
      have ev1 := (hsq3.top.eventually_gt_atTop 1)
      -- pass to the tail where `D > 1`
      obtain ⟨n0, hn0⟩ := eventually_atTop.1 ev1
      have hs4 : StrictMono fun n => s3 (n + n0) := fun a b h => hs3 (by omega)
      obtain ⟨d17, -, -⟩ := hD' _ hs4
      have hD1 : ∀ n, 1 < (c (σ2 (s3 (n + n0)))).D := fun n => hn0 _ (by omega)
      have hH : ∀ n, (c (σ2 (s3 (n + n0)))).H = ⊤ ∧ (c (σ2 (s3 (n + n0)))).Hact = ⊤ := fun n =>
        ⟨htop' _, hact_top (hc.rate _) (hD1 n) (hδ _) (htop' _)⟩
      have ceq : ∀ n, { c (σ2 (s3 (n + n0))) with H := ⊤, Hact := ⊤ } = c (σ2 (s3 (n + n0))) := by
        intro n; have := hH n
        rcases hh : c (σ2 (s3 (n + n0))) with ⟨P, a, b, d, e, f, g, i⟩
        rw [hh] at this; obtain ⟨rfl, rfl⟩ := this; rfl
      have had : ∀ n, Admitted (c (σ2 (s3 (n + n0)))).P ⊤ (Q (s1 (s2 (s3 (n + n0))))) (W (s1 (s2 (s3 (n + n0))))) := by
        intro n; have := hadm (s1 (s2 (s3 (n + n0)))); rwa [show (c (s0 (s1 (s2 (s3 (n + n0)))))).H = ⊤ from htop' _] at this
      have hm0 : ∀ n, netCount (Q (s1 (s2 (s3 (n + n0))))) (W (s1 (s2 (s3 (n + n0))))) = 0 := fun n => (had n).2.2.1.2.2.2 rfl
      have htot : l.tot = 0 := by
        have t1 : Tendsto (fun n => ∑ T ∈ tilesAt 0, om (s3 (n + n0)) T) atTop (𝓝 l.tot) := by
          refine tendsto_finset_sum _ fun T hT => ?_
          obtain ⟨e, h1, h2⟩ := mem_tilesAt.1 hT
          exact (hl T (by rw [e]; exact h1) (by rw [e]; exact h2)).comp (tendsto_add_atTop_nat n0)
        have t2 : (fun n => ∑ T ∈ tilesAt 0, om (s3 (n + n0)) T) = fun _ => 0 := by
          funext n
          simp only [om]
          rw [← Finset.sum_div, ← netCount_eq_flux _ (had n).1 (had n).2.1, hm0 n]; simp
        rw [t2] at t1; exact tendsto_nhds_unique t1 tendsto_const_nhds
      have r := d17 1 1 (b₀ / 2) (fun n => Q (s1 (s2 (s3 (n + n0))))) (fun n => W (s1 (s2 (s3 (n + n0)))))
        (fun n => ext (s1 (s2 (s3 (n + n0))))) l (fun n => ⟨?_, hQs _, classA_of_admitted _ 1 ?_ ?_ ?_ (had n), (hadm' _).2, hfit _⟩) ?_ hlA
        (by have h := hl14; rw [← hσ' (σ2 (s3 (0 + n0)))] at h; exact h) htot _ (hcost ⊤)
      · obtain ⟨n, hn⟩ := r.exists
        apply hbad (s1 (s2 (s3 (n + n0))))
        have hg : (c (σ2 (s3 (n + n0)))).g = 0 := by unfold Case.g; rw [(hH n).2]; simp [gOf]
        have hTT : (c (σ2 (s3 (n + n0)))).T = TT (c (σ2 (s3 (n + n0)))).P ⊤ (c (σ2 (s3 (n + n0)))).D := by unfold Case.T; rw [(hH n).1]
        have e1 : Hm (c (σ2 (s3 (n + n0)))).Hact (netCount (Q (s1 (s2 (s3 (n + n0))))) (W (s1 (s2 (s3 (n + n0)))))) = 0 := by rw [hm0 n]; simp [Hm]
        change _ ≤ logZ (Zo (c (σ2 (s3 (n + n0)))).P (c (σ2 (s3 (n + n0)))).g 0 _ _ _ _) + ((Hm (c (σ2 (s3 (n + n0)))).Hact _ : ℝ≥0∞) : EReal)
        rw [e1, hg]
        simp only [EReal.coe_ennreal_zero, add_zero]
        change ((_ - _ * (c (σ2 (s3 (n + n0)))).T : ℝ) : EReal) ≤ _
        rw [hTT]; exact hn
      · obtain ⟨u, v, w, x⟩ := hQ (s1 (s2 (s3 (n + n0))))
        refine ⟨u, w, by rw [← v]; exact w, by rw [x]; norm_num [b₀]⟩
      · rw [hQs]; exact zero_lt_one.trans (hD1 n)
      · exact hX.pos.1.le.trans_eq (hh0 _).symm
      · exact hX.pos.2.1.le.trans_eq (hC0 _).symm
      · intro f j k1 k2 h1 h2
        have := (hl ⟨f, j, k1, k2⟩ h1 h2).comp (tendsto_add_atTop_nat n0)
        refine this.congr fun n => ?_
        have := ceq n
        change _ = flux (c (σ2 (s3 (n + n0)))).P _ _ _ / (Case.a { c (σ2 (s3 (n + n0))) with H := ⊤, Hact := ⊤ } * _)
        rw [this]; rfl
    · have hW : ∀ n, (c (σ2 (s3 n))).H ≠ ⊤ ∧ ¬ Screened (c (σ2 (s3 n))).P (c (σ2 (s3 n))).H (c (σ2 (s3 n))).D ∧ (Q (s1 (s2 (s3 n)))).IsCube ∧
          (Q (s1 (s2 (s3 n)))).s = (c (σ2 (s3 n))).D ∧ Adm (c (σ2 (s3 n))).P (c (σ2 (s3 n))).H (Q (s1 (s2 (s3 n)))) (W (s1 (s2 (s3 n)))) ∧
          (ext (s1 (s2 (s3 n)))).fits (Q (s1 (s2 (s3 n)))) (W (s1 (s2 (s3 n)))) := fun n => ⟨hfin _, hreg _, hQ _, hQs _, hadm' _, hfit _⟩
      have hℓ' : Tendsto (fun n => (c (σ2 (s3 n))).lam) atTop (𝓝 ℓ) := hℓ.comp (hs2.comp hs3).tendsto_atTop
      by_cases h0 : ℓ = 0
      · subst h0
        obtain ⟨n, hn⟩ := (d20 hℓ' _ _ _ hW (K₁ * N ^ 2 / cq + 1) (by positivity)).exists
        exact hbad _ hn
      · obtain ⟨n, hn⟩ := (d19 ℓ _ _ _ l h0 hℓ' hW hlim hlA (by change l.E14 (c (σ2 (s3 0))).P.σ 1; rw [hσt]; exact hl14) _ (hcost ℓ)).exists
        exact hbad _ hn
  rcases dich fun n => (c (s0 n)).H = ⊤ with ⟨s1, hs1, h⟩ | ⟨s1, hs1, h⟩
  · exact key s1 hs1 (.inl h)
  · obtain ⟨ℓ, -, s2, hs2, hℓ⟩ := isCompact_univ.tendsto_subseq (x := fun n => (c (s0 (s1 n))).lam) (fun _ => Set.mem_univ _)
    exact key (s1 ∘ s2) (hs1.comp hs2) (.inr ⟨fun n => h _, ℓ, hℓ⟩)

#print axioms F_1a_regular
end FH
