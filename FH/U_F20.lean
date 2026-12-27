/-
FH.U_F20: Theorem F.20 at fixed constants from F.17 (last claim), G.17 at the side `(1-Ad)D` and the core (proof of FH.F_Cite4) for the repaired S-prior.
G.17 enters for the potential of `D` at the smaller side, with the loss `1/100` of the change of prefix.
No axioms, no `sorry`.
-/
import FH.U_FMeas
import FH.F_Cite4
import FH.FR_Cite2
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.U
open FH
variable {rk : RankRule} {X : Fixd}
open Classical in
/-- NAMED CORE for l. 3868-3872 (F.20), "By F.17 and Fubini … In total", without the bound on the core cube, at fixed constants `X` (with `d` = `X.d`) and `A`:
if a random candidate of side `(1-8d)D` is admitted with probability at least `3/4` under a free witness without restriction, then there is a cube `Q''` of
side `(1-Ad)D` in `Q` such that any bound `U` for the unmarked kernels of `Q''` over all walls gives `U` + the price of the frame for the mass. It stands for
Fubini, Lemma B.6, (B18) at `s < D`, Lemma B.9(2), the common cube, and P at prior sides on the frame. It contains no bound on `Q''`. -/
def Core_F20_cut (rk : RankRule) (X : Fixd) (A : ℝ) : Prop := ∃ Df0,
  ∀ (c : ℕ → Case) (w : ℕ → Wit), Sqv rk X Df0 c → LargeH c → (∀ n, WitOk rk (w n) (c n) 1 ∧ (w n).adm = false ∧ (∀ fl, (w n).ev fl = 1) ∧ B10 (c n).P (c n).D (c n).H (w n).b) →
  ∀ e > 0, ∀ᶠ n in atTop, ∀ r : RCand, r.u = (1 - 8 * X.d) * (c n).D → r.Ok (c n).P (c n).D X.d X.d (w n).Q →
    er (3 / 4) ≤ (w n).EE rk (c n) r (fun h Q' => if Admitted (c n).P (c n).H Q' (candRec rk h Q') then 1 else 0) →
    ∃ Q'' : Box, Q''.IsCube ∧ Q''.s = (1 - A * X.d) * (c n).D ∧ ∀ U : ℝ,
      (∀ lam ext, Unrestr Q'' lam → ExtOk ext Q'' lam → upper (Zo (c n).P (c n).g (w n).b (c n).Φ ext Q'' lam) U) →
      upper ((w n).mass rk (c n) fun _ => 1) (U + (c n).P.p * ((w n).Q.vol - Q''.vol) + X.C₁ * (A * X.d) * n3 (w n).b ^ 2 * (c n).D ^ 3 +
        (A * (1 + X.C₂) * X.d ^ X.P₀.σ + e) * (c n).D ^ (2 + X.P₀.σ))
/-- conclusion (G35) of Theorem G.17 at the side `s ≤ c.D` for the potential of `D`, second clause -/
def UAt (X : Fixd) (c : Case) (s : ℝ) : Prop := ∀ (Q : Box) (lam : Record) (ext : ExtM) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ), Q.s = s → Q.IsCube → Unrestr Q lam →
  ExtOk ext Q lam → B10 c.P s H b → er (1 / 2 * cstar X.P₀ * s ^ X.P₀.ξ₁) ≤ H → B9 c.P s H Hact →
    upper (Zo c.P (gOf Hact) b c.Φ ext Q lam) (c.P.p * Q.vol + X.C₁ / 4 * n3 b ^ 2 * Q.vol + X.C₂ / 4 * s ^ (2 + X.P₀.σ) + 1 / 100)
theorem _root_.FH.RCand.Ok.cnd {P : Params} {D c₀ κ₀ : ℝ} {Q : Box} {r : RCand} (h : r.Ok P D c₀ κ₀ Q) : r.cnd.Ok P D c₀ κ₀ Q := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  have hs : r.cnd.sides = {r.u} := by simp [Cnd.sides, RCand.cnd]
  refine ⟨a, fun u hu => ?_, c, d, e, fun u hu => ?_⟩ <;> rw [hs, Set.mem_singleton_iff] at hu <;> subst hu
  · exact b
  · exact f
theorem Sq.at {c : ℕ → Case} (hX : FixOk X) (h : Sq rk X c) {H Ha : ℕ → ℝ≥0∞} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hr : ∀ n, B9 (c n).P (t * (c n).D) (H n) (Ha n)) (hp : ∀ n, H n ≠ 0) (hD : ∀ n, 0 ≤ (c n).D) : Sq rk X fun n => (c n).at (H n) (Ha n) (t * (c n).D) := by
  have hg : 0 ≤ 1 - X.cgap := by linarith [hX.gap.2.trans (min_le_right _ _)]
  have hle : ∀ n s, s ≤ (1 - X.cgap) * (t * (c n).D) → s ≤ (1 - X.cgap) * (c n).D := fun n s hs =>
    hs.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hD n) ht1) hg)
  exact ⟨h.top.const_mul_atTop ht, fun n => ⟨(h.pri n).same, (h.pri n).std, (h.pri n).par, (h.pri n).c11, fun s a b => (h.pri n).F s a (hle n s b),
    fun s a b => (h.pri n).P s a (hle n s b), fun s a b => (h.pri n).L s a (hle n s b), fun s a b => (h.pri n).d4 s a (hle n s b)⟩, hr, hp⟩
set_option maxHeartbeats 1600000 in
/-- **Theorem F.20** at fixed constants; `d` is small against `A` of the core (l. 3868 ff.) -/
theorem F_20_cite (hX : FixOk X) {A : ℝ} (hA : 0 < A) (hd1 : X.d ≤ 1 / 20) (hd2 : A * X.d ≤ 1 / 4) (hd3 : A * X.d ^ X.P₀.σ ≤ 1 / 8) (h17 : F_17cv rk X)
    (hcut : Core_F20_cut rk X A) : ∃ Df0, ∀ c, Sqv rk X Df0 c → (∀ᶠ n in atTop, UAt X (c n) ((1 - A * X.d) * (c n).D)) →
      ∀ᶠ n in atTop, AssertP rk X (c n).P (c n).Λ (c n).r₀ (c n).Φ (c n).D := by
  have hd : 0 < X.d := hX.dd.1
  have g := hX.g11
  obtain ⟨Da, h17⟩ := h17 1 2 X.d X.d hd hd
  obtain ⟨Db, hcut⟩ := hcut
  refine ⟨max Da Db, fun c hcv hG => ev_of_sub fun s hs hf => ?_⟩
  have hγ : 0 ≤ X.P₀.γ := by linarith [hX.g12.2.2, θ_pos hX]
  have hθ := θ_pos hX
  have hδ : 0 < X.P₀.δ := by unfold Params.δ; linarith [g.1]
  have hσ0 : 0 < X.P₀.σ := g.1
  -- a sequence of failures
  simp only [AssertP, not_forall] at hf
  choose Q H Ha b lam ext G Fl hQ hQs hH hB9 hB10 hun hfit hgr hch hfl hbad using hf
  have hcs := hcv.old.sub hs
  have hDpos : ∀ᶠ n in atTop, (0 : ℝ) < (c (s n)).D := hcs.top.eventually_gt_atTop 0
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hDpos
  have hH0 : ∀ n ≥ n₀, H n ≠ 0 := fun n hn e => by
    have := hH n; rw [e, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    exact absurd this (not_le.2 (mul_pos (cstar_pos _) (Real.rpow_pos_of_pos (hn₀ n hn) _)))
  -- limit of `λ`
  obtain ⟨ℓ, -, s2, hs2, hℓ⟩ := isCompact_univ.tendsto_subseq (x := fun n => ((c (s (n + n₀))).at (H (n + n₀)) (Ha (n + n₀)) (c (s (n + n₀))).D).lam) (fun _ => Set.mem_univ _)
  let i : ℕ → ℕ := fun n => s2 n + n₀
  have hi : StrictMono i := fun a b h => Nat.add_lt_add_right (hs2 h) n₀
  have hin : ∀ n, n₀ ≤ i n := fun n => Nat.le_add_left _ _
  have hcb := hcv.old.sub (hs.comp hi)
  let c' : ℕ → Case := fun n => (c (s (i n))).at (H (i n)) (Ha (i n)) (1 * (c (s (i n))).D)
  have hc'0 : ∀ n, c' n = (c (s (i n))).at (H (i n)) (Ha (i n)) (c (s (i n))).D := fun n => by simp only [c', one_mul]
  have hD0 : ∀ n, 0 < (c (s (i n))).D := fun n => hn₀ _ (hin n)
  have hc' : Sq rk X c' := Sq.at hX hcb one_pos le_rfl (fun n => by rw [one_mul]; exact hB9 _) (fun n => hH0 _ (hin n)) fun n => (hD0 n).le
  have hR : LargeH c' := fun n => by rw [hc'0]; exact hH _
  let w : ℕ → Wit := fun n => ⟨Q (i n), lam (i n), ext (i n), G (i n), Fl (i n), b (i n), fun _ => 1, 0, false⟩
  have hD' : ∀ n, (c' n).D = (c (s (i n))).D := fun n => by rw [hc'0]; rfl
  have hP : ∀ n, SameP X.P₀ (c (s (i n))).P := fun n => (hcb.pri n).same
  -- failure: the mass is large
  have hbad' : ∀ n, ¬ upper ((w n).mass rk (c' n) fun _ => 1) ((c' n).P.p * (Q (i n)).vol + X.C₁ * n3 (b (i n)) ^ 2 * (Q (i n)).vol + X.C₂ * (c' n).D ^ (2 + (c' n).P.σ)) := by
    intro n h; apply hbad (i n)
    rw [hc'0] at h
    simpa [Wit.mass, w, Case.at, Case.g] using h
  have ha1 : ∀ᶠ n in atTop, (1 : ℝ) ≤ (c' n).D := hc'.top.eventually_ge_atTop 1
  -- restrict to `D ≥ 1`
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ha1
  have hb : ∀ n ≥ n₁, n3 (b (i n)) ^ 2 * (c' n).D ^ 3 ≤ (c' n).D ^ (-(2 * X.P₀.δ)) * (c' n).T ∧ n3 (b (i n)) ≤ 1 * (c' n).a := by
    intro n hn
    have h1 := hn₁ n hn
    have h0 : 0 < (c' n).D := by linarith
    have hB : n3 (b (i n)) ≤ (c' n).D ^ (-X.P₀.δ) * (c' n).a := by
      have := (hB10 (i n)).trans (min_le_right _ _)
      rw [same_δ (hP n)] at this; rw [hc'0]; exact this
    have hn0 : 0 ≤ n3 (b (i n)) := Real.sqrt_nonneg _
    have ha0 : 0 < (c' n).a := amp_pos _ _ h0
    refine ⟨?_, hB.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)) ha0.le)⟩
    have := pow_le_pow_left₀ hn0 hB 2
    calc _ ≤ ((c' n).D ^ (-X.P₀.δ) * (c' n).a) ^ 2 * (c' n).D ^ 3 := by gcongr
      _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast ((c' n).D ^ (-X.P₀.δ)) 2, ← Real.rpow_mul h0.le]
        unfold Case.T TT Case.a
        rw [show -X.P₀.δ * ((2 : ℕ) : ℝ) = -(2 * X.P₀.δ) by push_cast; ring]; ring
  have hTge : ∀ n ≥ n₁, (c' n).D ^ (3 - 2 * X.P₀.γ) ≤ (c' n).T := by
    intro n hn
    obtain ⟨a, b⟩ := TT_mono_top (c' n).P (by rw [(hc'.pri n).same.2.2.2.2.2.1]; exact hX.g12.1) (c' n).H (by linarith [hn₁ n hn] : 0 < (c' n).D)
    rw [b, (hc'.pri n).same.2.1] at a; exact a
  have hAle : ∀ n ≥ n₁, (w n).A (c' n) 0 ≤ (c' n).D ^ (-(2 * X.P₀.δ)) * (c' n).T + (c' n).D ^ (2 + X.P₀.σ) := by
    intro n hn
    have := (hb n hn).1
    unfold Wit.A
    rw [(hc'.pri n).same.2.2.1]
    simp only [w, max_self]; linarith
  have hshift : StrictMono fun n : ℕ => n + n₁ := fun a b h => Nat.add_lt_add_right h n₁
  have hOk : ∀ n ≥ n₁, WitOk rk (w n) (c' n) 1 := by
    intro n hn
    refine ⟨⟨hQ _, by rw [hD']; exact hQs _⟩, (hb n hn).2, hgr _, ?_, ?_, hfit _, fun _ => le_rfl, hun _, ?_⟩
    · rw [hc'0]; exact hch _
    · rw [hc'0]; exact hfl _
    · have h1 := not_le.1 (hbad' n)
      simp only [w, Bool.false_eq_true, if_false, add_zero]
      refine le_trans ?_ h1.le
      apply EReal.coe_le_coe_iff.2
      have h2 : 0 ≤ X.C₁ * n3 (b (i n)) ^ 2 * (Q (i n)).vol := by
        have := hX.pos.2.2.2.1; have := (Q (i n)).hlen; unfold Box.vol; positivity
      have h3 : 0 ≤ X.C₂ * (c' n).D ^ (2 + (c' n).P.σ) := mul_nonneg (by linarith [hX.pos.2.2.2.2.1]) (Real.rpow_nonneg (by linarith [hn₁ n hn]) _)
      simp only [sub_zero]; linarith
  have hSv : ∀ {D' : ℝ}, D' ≤ max Da Db → Sqv rk X D' (c' ∘ fun n => n + n₁) := fun h =>
    ⟨hc'.sub hshift, fun n => ⟨(hc'.sub hshift).pri n, by
      have := (hcv.pri (s (i (n + n₁)))).F
      intro s' a b
      rw [show ((c' ∘ fun n => n + n₁) n).D = (c (s (i (n + n₁)))).D from hD' _] at b
      exact this s' a b, h.trans (hcv.pri (s (i (n + n₁)))).df⟩⟩
  have hW : WSqv rk X Da 1 2 1 ℓ .free (c' ∘ fun n => n + n₁) (w ∘ fun n => n + n₁) fun _ => 0 := by
    refine ⟨hSv (le_max_left _ _), fun n => hR _, fun n => hOk _ (Nat.le_add_left _ _), fun n => (hgr _).base, fun n k ev => measurable_const, ?_, fun n => ⟨rfl, rfl⟩, fun n => ?_⟩
    · have := hℓ.comp hshift.tendsto_atTop
      refine this.congr fun n => ?_
      simp only [Function.comp, hc'0]; rfl
    · have hn := Nat.le_add_left n₁ n
      have h1 := hn₁ _ hn
      have hT := hTge _ hn
      have h2 : (c' (n + n₁)).D ^ (2 + X.P₀.σ) ≤ (c' (n + n₁)).T :=
        le_trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [g.1, g.2.1])) hT
      have hT0 : 0 ≤ (c' (n + n₁)).T := le_trans (Real.rpow_nonneg (by linarith) _) hT
      have h3 := mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith : -(2 * X.P₀.δ) ≤ 0)) hT0
      have := hAle _ hn
      simp only [Function.comp]; linarith
  -- `A = o(T)`
  have hAo : Tendsto (fun n => ((w ∘ fun n => n + n₁) n).A ((c' ∘ fun n => n + n₁) n) 0 / ((c' ∘ fun n => n + n₁) n).T) atTop (𝓝 0) := by
    have hu : Tendsto (fun n => (c' (n + n₁)).D ^ (-(2 * X.P₀.δ)) + (c' (n + n₁)).D ^ (-(1 - 2 * X.P₀.γ - X.P₀.σ))) atTop (𝓝 0) := by
      have hd' := (hc'.sub hshift).top
      have := ((tendsto_rpow_neg_atTop (show 0 < 2 * X.P₀.δ by linarith)).comp hd').add ((tendsto_rpow_neg_atTop (show 0 < 1 - 2 * X.P₀.γ - X.P₀.σ by linarith [g.1, g.2.1])).comp hd')
      simpa using this
    refine squeeze_zero (fun n => ?_) (fun n => ?_) hu
    · have h1 := hn₁ _ (Nat.le_add_left n₁ n)
      have h0 : 0 ≤ (c' (n + n₁)).D := by linarith
      have hT0 : 0 ≤ (c' (n + n₁)).T := by unfold Case.T TT; positivity
      simp only [Function.comp, Wit.A]; positivity
    · have hn := Nat.le_add_left n₁ n
      have h0 : 0 < (c' (n + n₁)).D := by linarith [hn₁ _ hn]
      have hT := hTge _ hn
      have hT0 : 0 < (c' (n + n₁)).T := lt_of_lt_of_le (Real.rpow_pos_of_pos h0 _) hT
      simp only [Function.comp]
      rw [div_le_iff₀ hT0, add_mul]
      refine (hAle _ hn).trans (add_le_add le_rfl ?_)
      calc _ = (c' (n + n₁)).D ^ (-(1 - 2 * X.P₀.γ - X.P₀.σ)) * (c' (n + n₁)).D ^ (3 - 2 * X.P₀.γ) := by rw [← Real.rpow_add h0]; congr 1; ring
        _ ≤ _ := by gcongr
  have k17 := h17 1 one_pos ℓ _ _ _ _ hW hAo (1 / 10) (by norm_num)
  have kcut := hcut _ _ (hSv (le_max_right _ _)) (fun n => hR _) (fun n => ⟨hOk _ (Nat.le_add_left _ _), rfl, fun _ => rfl, by
    have := hB10 (i (n + n₁)); simp only [Function.comp, hc'0]; exact this⟩) (1 / 4) (by norm_num)
  -- Theorem G.17 at the side `(1-Ad)D`
  have ht0 : 0 < 1 - A * X.d := by linarith
  have ht1 : 1 - A * X.d ≤ 1 := by have := mul_pos hA hd; linarith
  have hlow : ∀ n, 0 < (1 - A * X.d) * (c' n).D ∧ (1 - A * X.d) * (c' n).D ≤ (c' n).D := fun n => by
    have : 0 < (c' n).D := by rw [hD']; exact hD0 n
    exact ⟨mul_pos ht0 this, mul_le_of_le_one_left this.le ht1⟩
  have hδ' : ∀ n, 0 ≤ (c' n).P.δ := fun n => by rw [same_δ (hc'.pri n).same]; exact hδ.le
  have k := (hs.comp hi).tendsto_atTop.eventually hG
  obtain ⟨n, h1, h2, h3, h4⟩ := (k17.and (kcut.and ((hshift.tendsto_atTop.eventually k).and
    ((hc'.sub hshift).top.eventually_ge_atTop (max (2000 / (1 - A * X.d)) (200 / X.d)))))).exists
  set m := n + n₁
  have h4 : max (2000 / (1 - A * X.d)) (200 / X.d) ≤ (c' m).D := h4
  have hQm : (Q (i m)).s = (c' m).D := by rw [hD']; exact hQs _
  have hK256 : 256 ≤ (c' m).P.K := by rw [(hc'.pri m).same.2.2.2.2.2.2.2.2.2]; exact hX.kk.2.1
  have hro := midCand_ok (P := (c' m).P) (hQ (i m)) hd hd1 hK256 (by rw [hQm]; exact (le_max_right _ _).trans h4)
  rw [hQm] at hro
  have hadm := h1 (midCand (Q (i m)) X.d).cnd hro.cnd
  rw [RCand.EC_cnd] at hadm
  obtain ⟨Q'', hq1, hq2, hU⟩ := h2 (midCand (Q (i m)) X.d) (by simp only [midCand, hQm]; rfl) hro (le_trans (ENNReal.ofReal_le_ofReal (by norm_num)) hadm)
  have hPm := (hc'.pri m).same
  have hD2000 : 2000 ≤ (1 - A * X.d) * (c' m).D := by
    have := (le_max_left _ _).trans h4; rwa [div_le_iff₀ ht0, mul_comm] at this
  obtain ⟨hl1, hl2⟩ := hlow m
  have fin := hU _ fun lam ext hl he => by
    have hsP : (c (s (i m))).P = (c' m).P := by rw [hc'0]; rfl
    have hsD : (c (s (i m))).D = (c' m).D := (hD' m).symm
    have hbb : B10 (c' m).P (c' m).D (H (i m)) (b (i m)) := by have := hB10 (i m); rw [hsP, hsD] at this; exact this
    have k3 := h3 Q'' lam ext (H (i m)) (Ha (i m)) (b (i m)) (by simp only [Function.comp]; rw [hsD]; exact hq2) hq1 hl he
      (by simp only [Function.comp]; rw [hsP, hsD]
          exact B10_mono (by rw [hPm.2.1]; exact hγ) (by rw [hPm.2.2.2.2.1]; exact hθ.le) (hδ' m) hl1 hl2 hbb)
      (by
        simp only [Function.comp]; rw [hsD]
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hH (i m))
        rw [hsP, hsD, same_ξ hPm, same_cstar hPm]
        have hξ : 0 ≤ X.P₀.ξ₁ := (ξ_pos hX).le
        have := Real.rpow_le_rpow hl1.le hl2 hξ
        have c0 := cstar_pos X.P₀
        have : 1 / 2 * cstar X.P₀ * ((1 - A * X.d) * (c' m).D) ^ X.P₀.ξ₁ ≤ 1 / 2 * cstar X.P₀ * (c' m).D ^ X.P₀.ξ₁ := by gcongr
        have := mul_pos c0 (Real.rpow_pos_of_pos (hl1.trans_le hl2) X.P₀.ξ₁)
        linarith)
      (by simp only [Function.comp]; rw [hsP, hsD]; refine B9_mono (hδ' m) hl1 hl2 ?_; have := hB9 (i m); rw [hsP, hsD] at this; exact this)
    simp only [Function.comp] at k3
    rw [hsD] at k3
    have e : c (s (i m)) = { c (s (i m)) with } := rfl
    have hz : Zo (c' m).P (c' m).g (b (i m)) (c' m).Φ ext Q'' lam = Zo (c (s (i m))).P (gOf (Ha (i m))) (b (i m)) (c (s (i m))).Φ ext Q'' lam := by
      rw [hc'0]; rfl
    have hp' : (c' m).P.p = (c (s (i m))).P.p := by rw [hsP]
    simp only [w, Function.comp]
    have hp'' : (c (s (i m))).P.p * Q''.vol + X.C₁ / 4 * n3 (b (i m)) ^ 2 * Q''.vol + X.C₂ / 4 * ((1 - A * X.d) * (c' m).D) ^ (2 + X.P₀.σ) + 1 / 100 = (c' m).P.p * Q''.vol + X.C₁ / 4 * n3 (b (i m)) ^ 2 * Q''.vol + X.C₂ / 4 * ((1 - A * X.d) * (c' m).D) ^ (2 + X.P₀.σ) + 1 / 100 := by rw [hp']
    change upper (Zo (c' m).P (c' m).g (b (i m)) (c' m).Φ ext Q'' lam) _
    rw [hz]
    rw [hp''] at k3
    exact k3
  apply hbad' m
  refine le_trans fin (EReal.coe_le_coe_iff.2 ?_)
  change ((c' m).P.p * Q''.vol + X.C₁ / 4 * n3 (b (i m)) ^ 2 * Q''.vol + X.C₂ / 4 * ((1 - A * X.d) * (c' m).D) ^ (2 + X.P₀.σ) + 1 / 100) +
    (c' m).P.p * ((Q (i m)).vol - Q''.vol) + X.C₁ * (A * X.d) * n3 (b (i m)) ^ 2 * (c' m).D ^ 3 +
    (A * (1 + X.C₂) * X.d ^ X.P₀.σ + 1 / 4) * (c' m).D ^ (2 + X.P₀.σ) ≤ _
  rw [hPm.2.2.1]
  set D := (c' m).D
  have hDp : 0 < D := hl1.trans_le hl2
  have hD2 : 2000 ≤ D := hD2000.trans hl2
  set y := D ^ (2 + X.P₀.σ)
  have hy : 0 < y := Real.rpow_pos_of_pos hDp _
  have hy1 : 1 ≤ y := Real.one_le_rpow (by linarith) (by linarith)
  have p1 : ((1 - A * X.d) * D) ^ (2 + X.P₀.σ) ≤ y := Real.rpow_le_rpow hl1.le hl2 (by linarith)
  set β := n3 (b (i m)) ^ 2
  have hβ : 0 ≤ β := sq_nonneg _
  -- volumes
  obtain ⟨v1, v2⟩ := vol_two (hQ (i m)) hq1 hQm hq2 hl1 hl2 hD2
  have hC1 : 0 < X.C₁ := hX.pos.2.2.2.1
  have hC2 : 1 ≤ X.C₂ := hX.pos.2.2.2.2.1
  have q1 : X.C₁ / 4 * β * Q''.vol + X.C₁ * (A * X.d) * β * D ^ 3 ≤ X.C₁ * β * (Q (i m)).vol := by
    have hcb0 : 0 ≤ X.C₁ * β := by positivity
    have : 1 / 4 * Q''.vol + A * X.d * D ^ 3 ≤ (Q (i m)).vol := by
      have := mul_le_mul_of_nonneg_right hd2 (pow_pos hDp 3).le; have := pow_pos hDp 3; linarith
    calc _ = X.C₁ * β * (1 / 4 * Q''.vol + A * X.d * D ^ 3) := by ring
      _ ≤ _ := by gcongr
  have q2 : X.C₂ / 4 * ((1 - A * X.d) * D) ^ (2 + X.P₀.σ) + 1 / 100 + (A * (1 + X.C₂) * X.d ^ X.P₀.σ + 1 / 4) * y ≤ X.C₂ * y := by
    have t1 : X.C₂ / 4 * ((1 - A * X.d) * D) ^ (2 + X.P₀.σ) ≤ X.C₂ / 4 * y := by gcongr
    have t2 : A * (1 + X.C₂) * X.d ^ X.P₀.σ ≤ 1 / 8 * (1 + X.C₂) := by
      calc _ = A * X.d ^ X.P₀.σ * (1 + X.C₂) := by ring
        _ ≤ _ := by gcongr
    have t3 : (A * (1 + X.C₂) * X.d ^ X.P₀.σ + 1 / 4) * y ≤ (1 / 8 * (1 + X.C₂) + 1 / 4) * y := by gcongr
    nlinarith
  linarith

end FH.U
#print axioms FH.U.Sq.at
#print axioms FH.U.F_20_cite
