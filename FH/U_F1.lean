/-
FH.U_F1: Lemma F.1 from its citations (proofs of FH.F_Cite1, F_Cite2) with Theorems D.17, D.19, D.20 as hypotheses on the sequence, as in Proposition J.3.
The constant of the first claim does not depend on `d, K, C₀, C_adm`.
No axioms, no `sorry`.
-/
import FH.U_FMeas
import FH.F_Cite2
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.U
open FH
variable {rk : RankRule} {X : Fixd}
theorem lastLevel_top {c : ℕ → Case} (h : Sq rk X c) (hX : FixOk X) : Tendsto (fun n => lastLevel (c n).P.B (c n).D) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  have hB : (0 : ℝ) < X.P₀.B := by linarith [B_ge hX (P := X.P₀) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
  filter_upwards [h.top.eventually_ge_atTop ((2 : ℝ) ^ b * X.P₀.B)] with n hn
  unfold lastLevel
  rw [(h.pri n).same.2.2.2.2.2.2.2.2.1]
  have h1 : 2 ^ b ≤ ⌊(c n).D / X.P₀.B⌋₊ := Nat.le_floor (by push_cast; rwa [le_div_iff₀ hB])
  exact Nat.le_log_of_pow_le one_lt_two h1
theorem AtDs.sub {kmax cq Cq : ℝ} {c : ℕ → Case} (h : AtDs kmax cq Cq c) {t : ℕ → ℕ} (ht : StrictMono t) : AtDs kmax cq Cq (c ∘ t) :=
  fun φ hφ => h (t ∘ φ) (ht.comp hφ)
theorem AtDs.self {kmax cq Cq : ℝ} {c : ℕ → Case} (h : AtDs kmax cq Cq c) (hc : Sq rk X c) {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ q, QOk q cq Cq ∧
    ∀ s' : ℕ → ℕ, StrictMono s' → Need_D_17 kmax ((c ∘ φ) ∘ s ∘ s') q ∧ Need_D_19 ((c ∘ φ) ∘ s ∘ s') q ∧ Need_D_20 ((c ∘ φ) ∘ s ∘ s') := by
  obtain ⟨s, a, q, b, d⟩ := h φ hφ
  exact ⟨s, a, q, b, fun s' hs' => d s' hs' _ fun n => ⟨_, _, rfl, hc.pos _, hc.rate _⟩⟩
theorem AtDs.top {kmax cq Cq : ℝ} {c : ℕ → Case} (h : AtDs kmax cq Cq c) {φ : ℕ → ℕ} (hφ : StrictMono φ) : ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ q, QOk q cq Cq ∧
    ∀ s' : ℕ → ℕ, StrictMono s' → let c' := fun n => { (c ∘ φ) n with H := ⊤, Hact := ⊤ }
      Need_D_17 kmax (c' ∘ s ∘ s') q ∧ Need_D_19 (c' ∘ s ∘ s') q ∧ Need_D_20 (c' ∘ s ∘ s') := by
  obtain ⟨s, a, q, b, d⟩ := h φ hφ
  exact ⟨s, a, q, b, fun s' hs' => d s' hs' _ fun n => ⟨⊤, ⊤, rfl, ENNReal.top_ne_zero, le_top, le_rfl⟩⟩
/-- Regular part of Lemma F.1 (claim 1): the constant comes from E.13 and E.15(1) alone. -/
theorem F_1a_regular {σ₀ cq Cq : ℝ} (hcq : 0 < cq) (h13 : Need_E_13 σ₀) (h15 : Need_E_15_1) :
    ∃ C > 0, ∀ kmax : ℝ, (b₀ / 2 : ℝ) ≤ kmax → ∀ X : Fixd, FixOk X → X.P₀.σ = σ₀ → ∀ c, Sq rk X c → AtDs kmax cq Cq c → (∀ n, ¬ Screened (c n).P (c n).H (c n).D) → ∀ᶠ n in atTop, LowerCase (c n) C := by
  obtain ⟨Cα, hCα, h13⟩ := h13
  obtain ⟨K₁, hK₁, h15⟩ := h15
  set N := Cα * Real.sqrt 1
  have hN : 0 ≤ N := by positivity
  refine ⟨K₁ * N ^ 2 / cq + 1, by positivity, fun kmax hk X hX hXσ c hc hD hreg => ev_of_sub fun s0 hs0 hfail => ?_⟩
  subst hXσ
  have hX' := hX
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
    obtain ⟨s2, hs2, q, hq, hD'⟩ := hD.self hc hs01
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
        (fun n => ext (s1 (s2 (s3 (n + n0))))) l hk (fun n => ⟨?_, hQs _, classA_of_admitted _ 1 ?_ ?_ ?_ (had n), (hadm' _).2, hfit _⟩) ?_ hlA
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
          ExtOk (ext (s1 (s2 (s3 n)))) (Q (s1 (s2 (s3 n)))) (W (s1 (s2 (s3 n)))) := fun n => ⟨hfin _, hreg _, hQ _, hQs _, hadm' _, hfit _⟩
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
/-- Lemma B.12 (l. 859), "More generally": tests 1–4 at `(s,H)`, `H ≤ s^{ξ₁}`, `H_act ≤ H`, `b = 0`, any end words of `Q'`, even on each tile -/
def Need_B_12 (X : Fixd) : Prop := ∃ C > 0, ∃ s₀ : ℝ, ∀ (P : Params) (Φ : MPot) (Q : Box) (H Hact : ℝ≥0∞) (lam : Record) (ext : ExtM) (w w' : Word),
  SameP X.P₀ P → 0 ≤ P.ε₀ → |P.μ| ≤ X.Cst * P.ε₀ → PotOkM P.ε₀ Φ → Q.IsCube → s₀ ≤ Q.s → H ≠ 0 → Screened P H Q.s → Hact ≤ H →
  (WellFormed Q lam ∧ lam.added = [] ∧ CapsNear Q lam) → (test1 H Q lam ∧ test2 P (tol₀ P) Q lam ∧ test3 P Q lam ∧ test4 P (tol₀ P) H Q lam) →
  ExtOk ext Q lam → EvenT P Q w → EvenT P Q w' → ∀ x : ℝ, lower x (Zo P (gOf Hact) 0 Φ .open_ (inner P Q) (bare w w')) →
    lower (x - C * br12 P Hact Q.s) (Zo P (gOf Hact) 0 Φ ext Q lam)
/-- Core for l. 3582, "Take at both ends one word `w` … So it is admitted at `H = ∞`": there are one word `w`, even on the elementary
tiles, and a near-cube `Q''` (`Q'` with its time faces moved by at most `2η`) on which the record without incidences is in the class
𝒜(1) at `H = ∞` and has normalised fluxes tending to `0`; the move costs at most `C D²`, and so does the volume. It assumes no bound
on a kernel except the comparison of `Q'` and `Q''` ("a history of weight at least `e^{-Cε₀D²}`"). -/
def Core_F1_frame (k₀ : ℝ) (rk : RankRule) (X : Fixd) : Prop := ∃ C > 0, ∀ c, Sq rk X c → ∀ Q : ℕ → Box,
  (∀ n, (Q n).IsCube ∧ (Q n).s = (c n).D) → ∃ (R : ℕ → Box) (w : ℕ → Word) (n₀ : ℕ), (∀ n ≥ n₀, (R n).IsNearCube k₀ ∧ (R n).s = (c n).D ∧
    ClassA (c n).P 1 1 (R n) (bare (w n) (w n)) ∧ EvenT (c n).P (Q n) (w n) ∧ |(R n).vol - (Q n).vol| ≤ C * (c n).D ^ 2 ∧
    ∀ x : ℝ, lower x (Zo (c n).P 0 0 (c n).Φ .open_ (R n) (bare (w n) (w n))) →
      lower (x - C * (c n).D ^ 2) (Zo (c n).P 0 0 (c n).Φ .open_ (inner (c n).P (Q n)) (bare (w n) (w n)))) ∧
  FluxLim (fun n => { c n with H := ⊤, Hact := ⊤ }) R (fun n => bare (w n) (w n)) fun _ => 0
/-- The band: loss `o(T)` (l. 3582). -/
theorem F_1_band (hX : FixOk X) {cq Cq kmax kf : ℝ} (hkf : kf ≤ kmax) (h15 : Need_E_15_1) (h12 : Need_B_12 X) (hfr : Core_F1_frame kf rk X) :
    ∀ c, Sq rk X c → AtDs kmax cq Cq c → (∀ n, Screened (c n).P (c n).H (c n).D) → ∀ e > 0, ∀ᶠ n in atTop, LowerCase (c n) e := by
  obtain ⟨K₁, hK₁, h15⟩ := h15
  obtain ⟨Cb, hCb, sb, h12⟩ := h12
  obtain ⟨Cf, hCf, hfr⟩ := hfr
  intro c hc hD hscr e he
  refine ev_of_sub fun s0 hs0 hfail => ?_
  simp only [LowerCase, not_forall] at hfail
  choose Q W ext hQ hQs hadm hfit hbad using hfail
  obtain ⟨s2, hs2, q, hq, hD'⟩ := hD.top hs0
  have hsq := hc.sub (hs0.comp hs2)
  obtain ⟨R, w, n₀, hR, hfl⟩ := hfr _ hsq (fun n => Q (s2 n)) fun n => ⟨hQ _, hQs _⟩
  have hs4 : StrictMono fun n : ℕ => n + n₀ := fun a b h => Nat.add_lt_add_right h n₀
  obtain ⟨d17, -, -⟩ := hD' _ hs4
  have hz : Cost q ⊤ (fun _ => 0) < er (e / 7) :=
    (h15 q cq Cq hq (fun _ => 0) 0 le_rfl (fun _ _ _ _ _ _ => by simp) (fun f _ => ⟨0, zero_pair f, by simp⟩) ⊤).trans_lt (by simp; positivity)
  have r := d17 1 1 kf (fun n => R (n + n₀)) (fun n => bare (w (n + n₀)) (w (n + n₀))) (fun _ => .open_) (fun _ => 0) hkf
    (fun n => ⟨(hR _ (Nat.le_add_left _ _)).1, (hR _ (Nat.le_add_left _ _)).2.1, (hR _ (Nat.le_add_left _ _)).2.2.1, fun a h => by simp [bare] at h, trivial⟩)
    (fun f j k1 k2 h1 h2 => (hfl f j k1 k2 h1 h2).comp (tendsto_add_atTop_nat n₀)) (fun _ _ _ _ _ _ => by simp) (fun J => by simp)
    (by simp [FluxSys.tot]) _ hz
  have hpD := (hsq.sub hs4).top
  obtain ⟨n, hn, hDb, herr, hD1⟩ := (r.and ((hpD.eventually_ge_atTop sb).and ((hpD.eventually
    (band_err hX Cb (Cf + (X.pst + X.Cst) * Cf) (show 0 < e / 7 by positivity))).and (hpD.eventually_ge_atTop 1)))).exists
  let m := s0 (s2 (n + n₀))
  obtain ⟨-, r2, r3, r4, r5, r6⟩ := hR (n + n₀) (by omega)
  have hpr := hc.pri m
  have hP : SameP X.P₀ (c m).P := hpr.same
  have hD0 : (0 : ℝ) < (c m).D := zero_lt_one.trans_le hD1
  have hsc : (c m).H ≤ er ((c m).D ^ (c m).P.ξ₁) := hscr m
  have hHa : (c m).Hact.toReal ≤ (c m).D ^ (c m).P.ξ₁ := ENNReal.toReal_le_of_le_ofReal (by positivity) ((hc.rate m).2.trans hsc)
  have herr := herr (c m).P (c m).Hact hP hHa
  have hp1 : 0 < (c m).P.p₁ := by rw [hP.2.2.2.2.2.1]; exact hX.g12.1
  have hTge := T_screened hp1 (hc.pos m) hD0 (hscr m)
  have hq2 := hQs (s2 (n + n₀))
  have had := hadm (s2 (n + n₀))
  have hpb : |(c m).P.p| ≤ X.pst + X.Cst := by
    have h1 : |(c m).P.p - X.pst| ≤ X.Cst * (c m).P.ε₀ := hpr.std.2.2
    have h2 : (c m).P.ε₀ ≤ 1 := hpr.c11.small
    have h3 : 0 < X.Cst := hX.pos.2.2.2.2.2.2.2.1
    have h4 : 0 < X.pst := hX.pos.2.2.2.2.2.2.2.2
    have h5 := abs_le.1 (h1.trans (by nlinarith : _ ≤ X.Cst))
    rw [abs_le]; constructor <;> linarith
  apply hbad (s2 (n + n₀))
  have st1 := r6 _ hn
  have st2 : lower _ (Zo (c m).P (gOf (c m).Hact) 0 (c m).Φ .open_ (inner (c m).P (Q (s2 (n + n₀)))) (bare (w (n + n₀)) (w (n + n₀)))) :=
    le_trans st1 (logZ_mono (Zo_mono _ (gOf_nonneg _) _ _ _ _ _))
  have st3 := h12 (c m).P (c m).Φ (Q (s2 (n + n₀))) (c m).H (c m).Hact (W (s2 (n + n₀))) (ext (s2 (n + n₀))) _ _ hP hpr.par.2.2.2.1 hpr.std.1 hpr.c11
    (hQ _) (by rw [hq2]; exact hDb) (hc.pos m) (by rw [hq2]; exact hscr m) (hc.rate m).2 ⟨had.1.1, had.1.2.1, had.2⟩
    ⟨had.1.2.2.1, had.1.2.2.2.1, had.1.2.2.2.2.1, had.1.2.2.2.2.2.1⟩ (hfit _) r4 r4 _ st2
  refine le_trans ?_ (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))
  refine lower_mono ?_ st3
  rw [hq2]
  change (c m).P.p * (Q (s2 (n + n₀))).vol - e * (c m).T ≤ (c m).P.p * (R (n + n₀)).vol - e / 7 * TT (c m).P ⊤ (c m).D - Cf * (c m).D ^ 2 - Cb * br12 (c m).P (c m).Hact (c m).D
  rw [(TT_mono_top (c m).P hp1 ⊤ hD0).2]
  have hv : (c m).P.p * (Q (s2 (n + n₀))).vol - (c m).P.p * (R (n + n₀)).vol ≤ (X.pst + X.Cst) * Cf * (c m).D ^ 2 := by
    calc _ = -((c m).P.p * ((R (n + n₀)).vol - (Q (s2 (n + n₀))).vol)) := by ring
      _ ≤ |(c m).P.p * ((R (n + n₀)).vol - (Q (s2 (n + n₀))).vol)| := neg_le_abs _
      _ = |(c m).P.p| * |(R (n + n₀)).vol - (Q (s2 (n + n₀))).vol| := abs_mul _ _
      _ ≤ (X.pst + X.Cst) * (Cf * (c m).D ^ 2) := mul_le_mul hpb r5 (abs_nonneg _) ((abs_nonneg _).trans hpb)
      _ = _ := by ring
  have hT' : e * (c m).D ^ (3 - 2 * (c m).P.θ₁) ≤ e * (c m).T := mul_le_mul_of_nonneg_left hTge he.le
  have h7 : 0 ≤ e * (c m).D ^ (3 - 2 * (c m).P.θ₁) := by positivity
  have herr' : Cb * br12 (c m).P (c m).Hact (c m).D + (Cf + (X.pst + X.Cst) * Cf) * (c m).D ^ 2 + e / 7 * (c m).D ^ (3 - 2 * (c m).P.γ) ≤
    6 * (e / 7) * (c m).D ^ (3 - 2 * (c m).P.θ₁) := herr
  linarith
/-- **Lemma F.1, first claim**: one constant for all `X` with the same `σ`, whatever `d, K, C₀, C_adm` -/
theorem F_1a_cite {σ₀ cq Cq : ℝ} (hcq : 0 < cq) (h13 : Need_E_13 σ₀) (h15 : Need_E_15_1) :
    ∃ C > 0, ∀ kmax kf : ℝ, (b₀ / 2 : ℝ) ≤ kmax → kf ≤ kmax → ∀ X : Fixd, FixOk X → X.P₀.σ = σ₀ → Need_B_12 X → Core_F1_frame kf rk X → F_1a rk X kmax cq Cq C := by
  obtain ⟨C, hC, h⟩ := F_1a_regular (rk := rk) (Cq := Cq) hcq h13 h15
  refine ⟨C, hC, fun kmax kf hk hkf X hX hσ h12 hfr c hc _ hD => ev_of_sub fun s hs hf => ?_⟩
  rcases dich fun n => Screened (c (s n)).P (c (s n)).H (c (s n)).D with ⟨t, ht, h'⟩ | ⟨t, ht, h'⟩
  · obtain ⟨n, hn⟩ := (F_1_band hX hkf h15 h12 hfr _ (hc.sub (hs.comp ht)) (hD.sub (hs.comp ht)) h' C hC).exists
    exact hf _ hn
  · obtain ⟨n, hn⟩ := (h kmax hk X hX hσ _ (hc.sub (hs.comp ht)) (hD.sub (hs.comp ht)) h').exists
    exact hf _ hn
/-- Second claim: `λ_D → 0`. Only D.20 is used on regular sides. -/
theorem F_1b_cite (hX : FixOk X) {cq Cq kmax kf : ℝ} (hkf : kf ≤ kmax) (h15 : Need_E_15_1) (h12 : Need_B_12 X) (hfr : Core_F1_frame kf rk X) : F_1b rk X kmax cq Cq := by
  intro c hc _ hD hl e he
  have hcA := hc
  refine ev_of_sub fun s hs hf => ?_
  rcases dich fun n => Screened (c (s n)).P (c (s n)).H (c (s n)).D with ⟨t, ht, h'⟩ | ⟨t, ht, h'⟩
  · obtain ⟨n, hn⟩ := (F_1_band hX hkf h15 h12 hfr _ (hcA.sub (hs.comp ht)) (hD.sub (hs.comp ht)) h' e he).exists
    exact hf _ hn
  · simp only [LowerCase, not_forall] at hf
    choose Q W ext hQ hQs hadm hfit hbad using hf
    obtain ⟨s2, hs2, q, hq, hD'⟩ := hD.self hcA (hs.comp ht)
    have hl2 := hl.comp (hs.comp (ht.comp hs2)).tendsto_atTop
    have hfin : ∀ᶠ n in atTop, (c (s (t (s2 n)))).H ≠ ⊤ := by
      have hT := (hc.top.comp (hs.comp (ht.comp hs2)).tendsto_atTop).eventually_gt_atTop 1
      filter_upwards [hl2.eventually_lt_const ENNReal.zero_lt_top, hT] with n hn h1 htop
      have hδ : 0 < (c (s (t (s2 n)))).P.δ := by rw [same_δ (hc.pri _).same]; unfold Params.δ; linarith [hX.g11.1]
      have : (c (s (t (s2 n)))).Hact = ⊤ := hact_top (hc.rate _) h1 hδ htop
      have e : (c (s (t (s2 n)))).lam = ⊤ := by unfold Case.lam; rw [this]; exact ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top
      have hn' : (c (s (t (s2 n)))).lam < ⊤ := hn
      rw [e] at hn'; exact (lt_irrefl (⊤ : ℝ≥0∞)) hn'
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hfin
    have hs4 : StrictMono fun n : ℕ => n + n₀ := fun a b h => Nat.add_lt_add_right h n₀
    obtain ⟨-, -, d20⟩ := hD' _ hs4
    obtain ⟨n, hn⟩ := (d20 (hl2.comp hs4.tendsto_atTop) (fun n => Q (t (s2 (n + n₀)))) (fun n => W (t (s2 (n + n₀)))) (fun n => ext (t (s2 (n + n₀))))
      (fun n => ⟨hn₀ _ (Nat.le_add_left _ _), h' _, hQ _, hQs _, hadm _, hfit _⟩) e he).exists
    exact hbad _ hn

end FH.U
#print axioms FH.U.lastLevel_top
#print axioms FH.U.F_1a_regular
#print axioms FH.U.F_1_band
#print axioms FH.U.F_1a_cite
#print axioms FH.U.F_1b_cite
