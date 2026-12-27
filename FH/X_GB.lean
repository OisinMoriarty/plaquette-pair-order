/-
FH.X_GB: Theorems G.10, G.16 to G.20 with (A1) for the prefix (`PotOkM`) as an explicit hypothesis of `Rules10`, `Shell16`, `HolZ`; Theorem G.16 for `D` in the situation of
Lemma G.15 ((A1) for the prefix at `D`). The proofs are those of FH.U_G10, U_G16, Y_GCite, U_G18b, U_G19, U_G20, U_Dens. No axioms, no `sorry`.
-/
import FH.Y_GCite
import FH.U_G20
import FH.U_Dens
import FH.U_G10
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
noncomputable section
namespace FHGR.U.X
open FH FHG FHG.Fin FHGR.U.Y
set_option linter.unusedSectionVars false
variable [Item3]
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}
/-- "For a fixed wall the log is convex in `z`" (Hölder); NEW: for a potential with (A1), which includes measurability -/
def HolZ (M : Model) : Prop := ∀ (F : Fix3) (q : Par) (μ m D z0 : ℝ) (Q : Box) (lam : Record) (x y : Fin 3 → ℝ) (α β : ℝ), PotOkM q.ε₀ (Pref M F q μ D) → 0 < α → 0 < β → α + β = 1 →
  Zu M F q μ m D z0 (fun i => α * x i + β * y i) .open_ Q lam (fun _ => 1) ≤
    Zu M F q μ m D z0 x .open_ Q lam (fun _ => 1) ^ α * Zu M F q μ m D z0 y .open_ Q lam (fun _ => 1) ^ β
/-- NEW: (A1) for the prefix at `D`, as in the situation of Lemma G.15. Theorem G.16 (l. 2957), (G32). `d = l + 2k₀b₀` even, torus of side and period `d`, hypotheses of Theorem G.9 at `d`. -/
def G_16 (rk : RankRule) (M : Model) : Prop := ∀ Cq > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ CK > 0, ∃ t : Thr, ∃ k0 : ℕ, ∀ κ', F.κs < κ' → ∀ Cy > 0, ∀ e, 0 < e → e ≤ 1 / 20 →
  ∀ Ce > 0, ∃ Ce' > 0, ∃ D0, ∀ q : Par, q.Ok F t → ∀ μ m (Q' : Box) (D z0 : ℝ) (b : Fin 3 → ℝ) (d : ℕ), D0 ≤ D →
  Q'.IsCube → (Q'.L1 : ℝ) = Q'.s → (1 - 3 * e) * D ≤ Q'.s → Q'.s ≤ (1 - 2 * e) * D → (∃ k : ℤ, Q'.t0 = k + 1 / 2) → d = Q'.L1 + 2 * k0 * b₀ →
  n3 b ≤ Cy * D ^ (-F.γ) → G30 D κ' z0 → Hyp9 rk M F q s₀ CK μ m d d → PotOkM q.ε₀ (Pref M F q μ D) →
  upper (coreInt M F q μ m D z0 b Q' (EvE Q' D Cq Ce))
    (tvol d d * Pd M q μ m d d (Fld.of b) (wd F d) + Ce' * D ^ (2 + F.κs) * Real.log (2 * D)) ∧
  upper (coreInt M F q μ m D z0 b Q' (EvE Q' D Cq Ce)) (tvol d d * Pp M F q μ m d d b + Ce' * D ^ (2 + F.κs) * Real.log (2 * D) + 1)
/-- NAMED. Step 1 (cutting, gluing, the reversed slab) for the actual slab function `F(u)`, and Steps 2, 3 with this same `F(u)` for every graph and flag
family; `W` the weighted integral. (One assumption: Steps 2, 3 for an arbitrary function with the properties of `Slab` would be false for large `𝖩`.) Constants before `ε` and `L`; they may depend on `q` and on `c` of F.19 -/
def Rules10 (rk : RankRule) (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ b1 : ℕ, 2 * b₀ ∣ b1 → 0 < b1 → ∀ q : Par, ∀ c > 0, ∃ C > 0, ∃ c0 > 0, ∃ L0 : ℕ,
  ∀ ε, Par.Ok F t { q with ε := ε } → ∀ μ m (L J : ℕ), L0 ≤ L → Even L → 2 * L ∣ J → 0 < J → InI M F q L μ → Sub M ε μ m →
  Inp rk M F { q with ε := ε } s₀ μ m (L / 2) → F19At rk M F { q with ε := ε } μ m c (ellOf b1 L) →
  PotOkM q.ε₀ (Pref M F { q with ε := ε } μ L) →
  let P := prm M F { q with ε := ε } μ m
  let Φ := Pref M F { q with ε := ε } μ L
  ∃ Fu, Slab (fun J => Zper P 0 Fld.zero Φ L J) L C Fu ∧ ∀ (G : Graph) (Fl : List Flag), GraphOkT L J G → FlagsOkT q.r₀ (topR F q L) L J Fl →
    Nonempty (States Fu (Zper P 0 Fld.zero Φ L J).toReal P.p (L : ℝ) ((L : ℝ) ^ (3 - 2 * F.γ)) ((L : ℝ) ^ (2 + F.σ)) C c0 L J
      (er (Real.exp (-(q.Λ * G.E - 1 * (Fl.map fun F => F.r ^ (3 / 2 : ℝ)).sum))) *
        ZT P 0 Fld.zero Φ L J G (fun h => (Fl.map fun F => F.probR P ⊤ (h.rec' rk)).prod)))
set_option maxHeartbeats 1000000 in
/-- **Theorem G.10** -/
theorem G10_of (h9 : G_9 rk M) (hr : Rules10 rk M) (cA : C11at rk M) : G_10L rk M := by
  obtain ⟨C9, hC9, h9⟩ := h9
  intro F hF hτ s₀
  obtain ⟨CK, hCK, t9, h9⟩ := h9 F hF hτ s₀
  obtain ⟨d9, h9⟩ := h9 1 one_pos 0
  obtain ⟨tr, hr⟩ := hr F hF hτ s₀
  obtain ⟨tA, cA⟩ := cA F hF hτ s₀
  have Cp1 := hF.cp
  have g1 := hF.glt; have g0 := hF.gpos
  have σ0 : 0 < F.σ := hF.x.g11.1
  have σg : 50 * F.σ < 1 - 2 * F.γ := hF.x.g11.2.1
  have ξ0 : 0 < F.ξ := (exps9 hF.ok).2.1
  refine ⟨t9.sup (tr.sup tA), fun b1 hb hb0 q c hc => ?_⟩
  obtain ⟨LA, cA⟩ := cA q
  obtain ⟨C, hC, c0, hc0, Lr, hr⟩ := hr b1 hb hb0 q c hc
  obtain ⟨C1, hC1e⟩ : ∃ C1, C1 = C := ⟨_, rfl⟩
  have hC1 : 0 < C1 := hC1e ▸ hC
  set K := 3 * C1 + 12 + C9 * F.Cp with hK
  have K0 : 0 < K := by positivity
  -- large `L`
  have ks : F.κs / F.ξ < 1 := by have := hF.g2; have e : 4 * F.κs / F.ξ = 4 * (F.κs / F.ξ) := by ring
                                 have : 0 < F.κs / F.ξ := div_pos (exps9 hF.ok).1 ξ0
                                 linarith
  have e1 := small_pow ks CK (show (0 : ℝ) < 1 / 2 by norm_num)
  have e2 := small_pow (show 2 + F.σ < 3 - 2 * F.γ by linarith) (C + 9 * K) (show 0 < c0 / 2 by positivity)
  have e3 := small_pow (show (1 : ℝ) < 3 - 2 * F.γ by linarith) 3 (show 0 < c0 / 2 by positivity)
  obtain ⟨L1, hL1⟩ := eventually_atTop.1 ((e1.and e2).and e3)
  refine ⟨max (max d9 Lr) (max ⌈L1⌉₊ (max 4 ⌈LA⌉₊)), fun ε he μ m L J hL hE hJ J0 hI hS hN hF19 G Fl gk fk => ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨⟨l1, l3⟩, l4, l5, lA⟩ := hL
  obtain ⟨⟨a1, a2⟩, a3⟩ := hL1 L ((Nat.le_ceil _).trans (by exact_mod_cast l4))
  rw [Real.rpow_one] at a1 a3
  have L4 : (4 : ℝ) ≤ L := by exact_mod_cast l5
  set q' : Par := { q with ε := ε } with hq'
  set P := prm M F q' μ m with hP
  set Φ := Pref M F q' μ L with hΦ
  obtain ⟨Fu, S, St⟩ := hr ε he.right.left μ m L J l3 hE hJ J0 hI hS hN hF19 (cA ε he.right.right L ((Nat.le_ceil _).trans (by exact_mod_cast lA)) μ m hI hS hN)
  rw [← hC1e] at S
  obtain ⟨pL, g21, g22⟩ := step1 hC1 (by omega) S
  obtain ⟨St⟩ := St G Fl gk fk
  -- `J = 2u`
  obtain ⟨k, hk⟩ := hJ
  have k1 : 1 ≤ k := by rcases Nat.eq_zero_or_pos k with rfl | h; · omega
                        · exact h
  have u1 : 1 ≤ L * k := Nat.mul_pos (by omega) k1
  have Je : J = 2 * (L * k) := by rw [hk]; ring
  have Z2 := g22 (L * k) u1
  rw [← Je] at Z2
  have ZT : Zper P 0 Fld.zero Φ L J ≠ ⊤ := S.fin J J0
  have Z3 := (ENNReal.ofReal_le_iff_le_toReal ZT).1 Z2
  have Zpos : 0 < (Zper P 0 Fld.zero Φ L J).toReal := (Real.exp_pos _).trans_le Z3
  -- (G23)
  have H9 : Hyp9 rk M F q' s₀ CK μ m L L := ⟨⟨hE, hE, le_rfl, by nlinarith⟩, hI, hS, hN.mono (by linarith)⟩
  have d := (abs_le.1 (h9 q' he.left μ m L L l1 H9).2.2).1
  have zz : Zp M F q' μ m L L 0 = Zper P 0 Fld.zero Φ L L := rfl
  rw [zz] at d
  have ZL : Real.log (Zper P 0 Fld.zero Φ L L).toReal ≤ Fu L + C1 * (L : ℝ) ^ 2 := by
    obtain ⟨j, hj⟩ := hE
    have hj1 : 1 ≤ j := by omega
    have p := g22 j hj1
    rw [show 2 * j = L by omega] at p
    have p2 := (Real.exp_pos _).trans_le ((ENNReal.ofReal_le_iff_le_toReal (S.fin L (by omega))).1 p)
    have o := ENNReal.toReal_mono ENNReal.ofReal_ne_top S.opn
    have eo : (er (Real.exp (Fu L + C1 * (L : ℝ) ^ 2))).toReal = Real.exp (Fu L + C1 * (L : ℝ) ^ 2) := ENNReal.toReal_ofReal (Real.exp_pos _).le
    rw [eo] at o
    have := Real.log_le_log p2 o
    rwa [Real.log_exp] at this
  have gL := (g21 L (by omega)).2
  have tv : tvol L L = (L : ℝ) ^ 3 := by unfold tvol; ring
  rw [tv] at d
  have g23 : P.p * (L : ℝ) ^ 2 ≤ pL + K * L := by
    have L0 : (0 : ℝ) < L := by linarith
    have : (P.p * (L : ℝ) ^ 2) * L ≤ (pL + K * L) * L := by
      have e : (P.p * (L : ℝ) ^ 2) * L = P.p * (L : ℝ) ^ 3 := by ring
      rw [e]
      have cp : 0 ≤ C1 * (L : ℝ) ^ 2 := by positivity
      have : (pL + K * L) * L = L * pL + (3 * C1 + 12) * (L : ℝ) ^ 2 + C9 * F.Cp * (L : ℝ) ^ 2 := by rw [hK]; ring
      nlinarith [sq_nonneg (L : ℝ)]
    exact le_of_mul_le_mul_right this L0
  have L2n : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
  have CC : 0 ≤ C9 * F.Cp := by positivity
  have fin := steps34 (K := K) (pL := pL) St Zpos K0.le
    (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith))
    (fun u hu => (g21 u hu).2.trans (add_le_add_left (mul_le_mul_of_nonneg_right (by rw [hK]; linarith) L2n) _))
    (by
      have := Real.log_le_log (Real.exp_pos _) Z3
      rw [Real.log_exp] at this
      refine le_trans ?_ this
      have := mul_le_mul_of_nonneg_right (show 3 * C1 + 12 ≤ K by rw [hK]; linarith) L2n
      linarith)
    g23 a2 (by linarith)
  -- undo the weights
  set X := q.Λ * G.E - 1 * (Fl.map fun F => F.r ^ (3 / 2 : ℝ)).sum with hX
  have eZ : er (Zper P 0 Fld.zero Φ L J).toReal = Zper P 0 Fld.zero Φ L J := ENNReal.ofReal_toReal ZT
  rw [eZ] at fin
  have := mul_le_mul_left' fin (er (Real.exp X))
  rwa [← mul_assoc, er_exp_add, add_neg_cancel, Real.exp_zero, show er 1 = 1 from ENNReal.ofReal_one, one_mul] at this

/-- convexity at one member of the sequence -/
theorem cvx18 (hz : HolZ M) {c : Mem} {j : ℕ} (hP : PotOkM c.q.ε₀ (Pref M F c.q c.μ c.R)) (Rp : 0 < c.R) (h2 : 0 < DN j c.R) (x y : Fin 3 → ℝ) {α β : ℝ} (ha : 0 < α) (hb : 0 < β)
    (hab : α + β = 1) {u v : ℝ} (h3 : rat M F c j x ≤ (u : EReal)) (h4 : rat M F c j y ≤ (v : EReal)) :
      rat M F c j (fun i => α * x i + β * y i) ≤ ((α * u + β * v : ℝ) : EReal) := by
  replace h3 := supL_le.1 ((rat_le Rp h2).1 h3); replace h4 := supL_le.1 ((rat_le Rp h2).1 h4)
  refine (rat_le Rp h2).2 (supL_le.2 fun Q lam a1 a2 a3 a4 => upper_of_le ?_)
  have k1 := le_of_upper (h3 Q lam a1 a2 a3 a4); have k2 := le_of_upper (h4 Q lam a1 a2 a3 a4)
  have e : (fun i => c.a F * (α * x i + β * y i)) = fun i => α * (c.a F * x i) + β * (c.a F * y i) := by funext i; ring
  rw [e]
  refine (hz F _ _ _ _ _ Q lam _ _ α β hP ha hb hab).trans ((mul_le_mul' (ENNReal.rpow_le_rpow k1 ha.le) (ENNReal.rpow_le_rpow k2 hb.le)).trans (le_of_eq ?_))
  have pw : ∀ r s : ℝ, 0 ≤ s → er (Real.exp r) ^ s = er (Real.exp (s * r)) := fun r s hs => by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hs, ← Real.exp_mul, mul_comm]
  rw [pw _ _ ha.le, pw _ _ hb.le, er_exp_add]
  congr 2
  have : β = 1 - α := by linarith
  subst this; ring

set_option maxHeartbeats 1000000 in
/-- **Lemma G.18** -/
theorem G18_of (hM : M.Ok) {h : HC} {cper Cper e2s : ℝ} (hcp : 0 < cper) (hCp : 0 < Cper) (g28 : G28 rk M h cper Cper e2s) (f4 : F4u rk M) (cutT : CutT rk M) (cut : CutN M) (cv : CvxT M)
    (hz : HolZ M) (c11 : C11D rk M) : ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ C3 > 0, ∀ t' : Thr, ∀ c, SeqG rk M F (t.sup t') h e2s s₀ c →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ qj qq, QLim M F (c ∘ φ) qj qq ∧ (∀ j ≥ 1, ∀ z, cper * sq3 z ≤ qj j z ∧ qj j z ≤ C3 * sq3 z ∧ qj j z ≤ qj (j + 1) z) ∧
        (∀ j ≥ 1, Cvx (qj j)) ∧ Cvx qq ∧ (∀ z, qq z ≤ C3 * sq3 z) ∧ ∀ j ≥ 1, ∀ z, qj j z ≤ qq z := by
  intro F hF hτ s₀
  obtain ⟨t1, lo⟩ := low18 hF hM hτ hcp hCp g28 cutT cv c11 s₀
  obtain ⟨t2, C3, hC3, C4, hC4, R0, f4⟩ := f4 F hF hτ s₀
  obtain ⟨t3, Cc, hCc, cut⟩ := cut F hF hτ
  obtain ⟨t4, dc, c11⟩ := c11 F hF hτ s₀
  refine ⟨t1.sup (t2.sup (t3.sup t4)), C3, hC3, fun t' c hc => ?_⟩
  have mv : ∀ {t0 : Thr}, (∀ {q D}, SPrAll rk M F q ((t1.sup (t2.sup (t3.sup t4))).sup t') s₀ D → SPrAll rk M F q t0 s₀ D) → SeqG rk M F t0 h e2s s₀ c :=
    fun hh => ⟨hc.top, fun n => hh (hc.pri n), hc.slope, hc.h14⟩
  have low := lo (t2.sup (t3.sup t4)) c (mv fun h => h.left)
  have c2 : SeqG rk M F t2 h e2s s₀ c := mv fun h => h.left.right.left
  have c3 : SeqG rk M F (t2.sup (t3.sup t4)) h e2s s₀ c := mv fun h => h.left.right
  have up := fun j z et (he : (0 : ℝ) < et) => up18 hF hC4 f4 c2 j z he
  -- limits at rational points
  obtain ⟨L, φ, hφ, hL⟩ := CompactSpace.tendsto_subseq (fun n => fun i : ℕ × (Fin 3 → ℚ) => rat M F (c n) i.1 fun k => (i.2 k : ℝ))
  have hL' : ∀ j (r : Fin 3 → ℚ), Tendsto (fun n => rat M F (c (φ n)) j fun k => (r k : ℝ)) atTop (𝓝 (L (j, r))) := fun j r => (tendsto_pi_nhds.1 hL) (j, r)
  have ht := hφ.tendsto_atTop
  have lowφ := fun j hj z et he => ht.eventually (low j hj z et he)
  have upφ := fun j z et he => ht.eventually (up j z et he)
  have fin : ∀ {x : EReal} {u v : ℝ}, (u : EReal) ≤ x → x ≤ (v : EReal) → ((x.toReal : ℝ) : EReal) = x := fun h1 h2 =>
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) h2) (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h1)
  have cn := sq3_nn
  have real : ∀ j ≥ 1, ∀ z, ∀ᶠ n in atTop, (((rat M F (c (φ n)) j z).toReal : ℝ) : EReal) = rat M F (c (φ n)) j z ∧ -1 ≤ (rat M F (c (φ n)) j z).toReal ∧
      (rat M F (c (φ n)) j z).toReal ≤ C3 * sq3 z + 1 := fun j hj z => by
    filter_upwards [lowφ j hj z 1 one_pos, upφ j z 1 one_pos] with n h1 h2
    have e := fin h1 h2
    refine ⟨e, ?_, ?_⟩
    · rw [← e, EReal.coe_le_coe_iff] at h1; have := mul_nonneg hcp.le (cn z); linarith
    · rw [← e, EReal.coe_le_coe_iff] at h2; exact h2
  have ex : ∀ j ≥ 1, ∀ z, ∃ l : ℝ, Tendsto (fun n => (rat M F (c (φ n)) j z).toReal) atTop (𝓝 l) := fun j hj => by
    refine dens hC3.le (fun x y α β ha hb hab et he => ?_) (fun z => (real j hj z).mono fun n h => h.2.2) (fun z => (real j hj z).mono fun n h => h.2.1) fun r => ?_
    · filter_upwards [real j hj x, real j hj y, real j hj (fun i => α * x i + β * y i), ht.eventually (evR hc (DN_pos j)), ht.eventually (evR hc (eventually_gt_atTop 0)), ht.eventually (evR hc (eventually_ge_atTop dc))] with n h1 h2 h3 h4 h5 h6
      have := cvx18 hz (c11 _ _ h6 (hc.pri (φ n)).left.right.right.right _ _ (hc.slope (φ n)).1 (hc.slope (φ n)).2) h5 h4 x y ha hb hab h1.1.ge h2.1.ge
      rw [← h3.1, EReal.coe_le_coe_iff] at this
      linarith
    · refine ⟨(L (j, r)).toReal, ?_⟩
      have a1 := ge_of_tendsto (hL' j r) (lowφ j hj _ 1 one_pos)
      have a2 := le_of_tendsto (hL' j r) (upφ j _ 1 one_pos)
      exact (EReal.tendsto_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) a2) (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) a1)).comp (hL' j r)
  choose! qj hq using ex
  have hQ : ∀ j ≥ 1, ∀ z, Tendsto (fun n => rat M F (c (φ n)) j z) atTop (𝓝 ((qj j z : ℝ) : EReal)) := fun j hj z =>
    ((continuous_coe_real_ereal.tendsto _).comp (hq j hj z)).congr' ((real j hj z).mono fun n h => h.1)
  have b1 : ∀ j ≥ 1, ∀ z, cper * sq3 z ≤ qj j z := fun j hj z => le_of_forall_pos_le_add fun et he => by
    have := ge_of_tendsto (hQ j hj z) (lowφ j hj z et he)
    rw [EReal.coe_le_coe_iff] at this; linarith
  have b2 : ∀ j ≥ 1, ∀ z, qj j z ≤ C3 * sq3 z := fun j hj z => le_of_forall_pos_le_add fun et he => by
    have := le_of_tendsto (hQ j hj z) (upφ j z et he)
    rwa [EReal.coe_le_coe_iff] at this
  have b0 : ∀ j ≥ 1, ∀ z, 0 ≤ qj j z := fun j hj z => (mul_nonneg hcp.le (cn z)).trans (b1 j hj z)
  have cφ : SeqG rk M F (t2.sup (t3.sup t4)) h e2s s₀ (c ∘ φ) := ⟨hc.top.comp ht, fun n => c3.pri _, fun n => hc.slope _, fun f h0 h1 => ht.eventually (hc.h14 f h0 h1)⟩
  have b3 : ∀ j ≥ 1, ∀ z, qj j z ≤ qj (j + 1) z := fun j hj z => le_of_forall_pos_le_add fun et he => by
    have := mono18 (C3 := C3) (C4 := C4) (R0 := R0) (Cc := Cc) (dc := dc) hF hC3 hC4 hCc (fun q μ m R w1 z0 b B lam h1 h2 => f4 q μ m R w1 z0 b B lam h1 h2.left) (fun q hq => cut q hq.right.left)
      (fun q D hD hS => c11 q D hD hS.right.right) cφ j z (b0 (j + 1) (by omega) z) (hQ (j + 1) (by omega) z) he
    have := le_of_tendsto (hQ j hj z) this
    rwa [EReal.coe_le_coe_iff] at this
  have b4 : ∀ j ≥ 1, Cvx (qj j) := fun j hj => by
    refine ⟨convex_univ, fun x _ y _ α β ha hb hab => ?_⟩
    rcases ha.eq_or_lt with rfl | ha
    · have : β = 1 := by linarith
      subst this; simp
    rcases hb.eq_or_lt with rfl | hb
    · have : α = 1 := by linarith
      subst this; simp
    refine le_of_tendsto_of_tendsto (hq j hj _) (((hq j hj x).const_mul α).add ((hq j hj y).const_mul β)) ?_
    filter_upwards [real j hj x, real j hj y, real j hj (α • x + β • y), ht.eventually (evR hc (DN_pos j)), ht.eventually (evR hc (eventually_gt_atTop 0)), ht.eventually (evR hc (eventually_ge_atTop dc))] with n h1 h2 h3 h4 h5 h6
    have := cvx18 hz (c11 _ _ h6 (hc.pri (φ n)).left.right.right.right _ _ (hc.slope (φ n)).1 (hc.slope (φ n)).2) h5 h4 x y ha hb hab h1.1.ge h2.1.ge
    rwa [show (fun i => α * x i + β * y i) = α • x + β • y from rfl, ← h3.1, EReal.coe_le_coe_iff] at this
  obtain ⟨qq, h1, h2, h3, h4⟩ := q_of_qj (C3 := C3) (fun j hj z => ⟨b0 j hj z, b2 j hj z, b3 j hj z⟩) b4
  exact ⟨φ, hφ, qj, qq, ⟨hQ, h1⟩, fun j hj z => ⟨b1 j hj z, b2 j hj z, b3 j hj z⟩, b4, h2, fun z => (h3 z).2, h4⟩
/-- the statement `G_18` itself, with `ε₂^*` of Theorem G.14 -/
theorem G18_full (hM : M.Ok) {h : HC} {cper Cper e2s : ℝ} (hcp : 0 < cper) (hCp : 0 < Cper) (g28 : G28 rk M h cper Cper e2s) (f4 : F4u rk M) (cutT : CutT rk M) (cut : CutN M)
    (cv : CvxT M) (hz : HolZ M) (c11 : C11D rk M) : G_18 rk M h e2s := by
  intro F hF hτ s₀
  obtain ⟨t, C3, hC3, H⟩ := G18_of hM hcp hCp g28 f4 cutT cut cv hz c11 F hF hτ s₀
  refine ⟨t.sup t, C3, hC3, fun c hc => ?_⟩
  obtain ⟨φ, hφ, qj, qq, a1, a2, a3, a4, a5, -⟩ := H t c hc
  exact ⟨φ, hφ, qj, qq, a1, fun j hj z => ⟨(mul_nonneg hcp.le (sq3_nn z)).trans (a2 j hj z).1, (a2 j hj z).2⟩, a3, a4, a5⟩

/-- **Lemma G.19** from Theorem G.14 (through G.18), F.4, B.7(2) -/
theorem G19_full (hM : M.Ok) {h : HC} {cper Cper e2s : ℝ} (hcp : 0 < cper) (hCp : 0 < Cper) (g28 : G28 rk M h cper Cper e2s) (f4 : F4u rk M) (cutT : CutT rk M) (cut : CutN M)
    (cv : CvxT M) (hz : HolZ M) (c11 : C11D rk M) : G_19 rk M h e2s := by
  intro F hF hτ s₀
  obtain ⟨t1, C3', -, H⟩ := G18_of hM hcp hCp g28 f4 cutT cut cv hz c11 F hF hτ s₀
  obtain ⟨t2, C3, hC3, C4, hC4, R0, f4⟩ := f4 F hF hτ s₀
  obtain ⟨t3, Cc, hCc, cutT⟩ := cutT F hF hτ s₀
  refine ⟨t1.sup (t2.sup t3), fun c hc qj qq hq d κ k0 k1 ev hd z et het => ?_⟩
  obtain ⟨φ, hφ, qj', qq', a1, a2, -, -, -, a6⟩ := H _ c hc
  have q0 := q_props hφ hq a1 fun j hj z => ⟨(mul_nonneg hcp.le (sq3_nn z)).trans (a2 j hj z).1, a6 j hj z⟩
  have c' : SeqG rk M F (t2.sup t3) h e2s s₀ c := ⟨hc.top, fun n => (hc.pri n).right, hc.slope, hc.h14⟩
  have u := G19u hF hC3 hC4 hCc (t := t2.sup t3) (fun q μ m R w1 z0 b B lam h1 h2 => f4 q μ m R w1 z0 b B lam h1 h2.left)
    (fun f hf => by obtain ⟨R0, x⟩ := cutT f hf; exact ⟨R0, fun q μ m R d b h1 h2 => x q μ m R d b h1 h2.right⟩) c' hq q0 (show 0 < κ / 2 by positivity) z het
  filter_upwards [u, hd.eventually (le_mem_nhds (show κ / 2 < κ by linarith)), hd.eventually (ge_mem_nhds k1), evR hc (eventually_gt_atTop 0)] with n h1 h2 h3 h4
  exact h1 (d n) (ev n) ((le_div_iff₀ h4).1 h2) (by have := (div_le_iff₀ h4).1 h3; linarith)

/-- NAMED. REPAIRED: `C_K > 0`. The construction in the proof of G.16 up to and including (G33) and "Injectivity" -/
def Shell16 (rk : RankRule) (M : Model) : Prop := ∀ Cq > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∀ CK > 0, ∃ t : Thr, ∃ k0 : ℕ, ∀ κ', F.κs < κ' → ∀ Cy > 0, ∀ e, 0 < e →
  e ≤ 1 / 20 → ∀ Ce > 0, ∃ C5 > 0, ∃ D0, ∀ q : Par, q.Ok F t → ∀ μ m (Q' : Box) (D z0 : ℝ) (b : Fin 3 → ℝ) (d : ℕ), D0 ≤ D →
  Q'.IsCube → (Q'.L1 : ℝ) = Q'.s → (1 - 3 * e) * D ≤ Q'.s → Q'.s ≤ (1 - 2 * e) * D → (∃ k : ℤ, Q'.t0 = k + 1 / 2) → d = Q'.L1 + 2 * k0 * b₀ →
  n3 b ≤ Cy * D ^ (-F.γ) → G30 D κ' z0 → Hyp9 rk M F q s₀ CK μ m d d → PotOkM q.ε₀ (Pref M F q μ D) → PotOkM q.ε₀ (Pref M F q μ d) →
  coreInt M F q μ m D z0 b Q' (EvE Q' D Cq Ce) ≤ er (Real.exp (C5 * D ^ 2 * (1 + (d : ℝ) ^ F.κs + Real.log D))) * ZPhi M F q μ m d d (Fld.of b) (wd F d)
set_option maxHeartbeats 1000000 in
/-- **Theorem G.16** -/
theorem G16_of (h9 : G_9 rk M) (sh : Shell16 rk M) (cA : A1at rk M) : G_16 rk M := by
  intro Cq hCq F hF hτ s₀
  obtain ⟨C9, -, h9⟩ := h9
  obtain ⟨CK, hCK, t1, h9⟩ := h9 F hF hτ s₀
  obtain ⟨t2, k0, sh⟩ := sh Cq hCq F hF hτ s₀ CK hCK
  obtain ⟨tA, dA, cA⟩ := cA F hF hτ s₀ CK hCK
  refine ⟨CK, hCK, t1.sup (t2.sup tA), k0, fun κ' hκ' Cy hCy e e0 e1 Ce hCe => ?_⟩
  obtain ⟨C5, hC5, D5, sh⟩ := sh κ' hκ' Cy hCy e e0 e1 Ce hCe
  obtain ⟨d9, h9⟩ := h9 Cy hCy 3
  have γ0 := hF.gpos
  have κ0 : 0 < F.κs := by have := hF.x.g11.1; unfold Fix3.κs; have : 0 < F.σ := hF.x.g11.1; linarith
  -- `w_d ≤ 2 d^{-γ}`
  obtain ⟨dw, hw⟩ : ∃ dw : ℝ, ∀ d : ℝ, dw ≤ d → wd F d ≤ 2 * d ^ (-F.γ) := by
    have h := (tendsto_rpow_neg_atTop (y := 1) one_pos)
    have e2 : ∀ᶠ d : ℝ in atTop, F.γ * Real.log d ≤ d ^ F.κs := by
      have := (isLittleO_log_rpow_atTop κ0).bound (show 0 < 1 / F.γ by positivity)
      filter_upwards [this, eventually_ge_atTop 1] with d h1 h2
      rw [Real.norm_of_nonneg (Real.log_nonneg h2), Real.norm_of_nonneg (by positivity)] at h1
      calc F.γ * Real.log d ≤ F.γ * (1 / F.γ * d ^ F.κs) := mul_le_mul_of_nonneg_left h1 γ0.le
        _ = _ := by field_simp
    obtain ⟨dw, h⟩ := eventually_atTop.1 (e2.and (eventually_gt_atTop 0))
    refine ⟨dw, fun d hd => ?_⟩
    obtain ⟨h1, h2⟩ := h d hd
    have : wd F d ≤ d ^ (-F.γ) := by
      have e3 : d ^ (-F.γ) = Real.exp (Real.log d * -F.γ) := Real.rpow_def_of_pos h2 _
      unfold wd; rw [e3]; exact Real.exp_le_exp.2 (by linarith)
    have : 0 ≤ d ^ (-F.γ) := by positivity
    linarith
  refine ⟨3 * C5 + 2, by positivity, max (max D5 ((512 + 2 * k0 * b₀) / e)) (max (2 * d9) (max (2 * dw) (max 8 (2 * dA)))), fun q hq μ m Q' D z0 b d hD c' l1 l2 l3 tz hd hb hg H9 hPD => ?_⟩
  simp only [max_le_iff] at hD
  obtain ⟨⟨D1, D2⟩, D3, D4, D8, DA⟩ := hD
  have kk : (0 : ℝ) ≤ 2 * k0 * b₀ := by positivity
  rw [div_le_iff₀ e0] at D2
  have dr : (d : ℝ) = Q'.s + 2 * k0 * b₀ := by rw [hd, ← l1]; push_cast; ring
  have Dp : 0 < D := by linarith
  have dD : (d : ℝ) ≤ D := by rw [dr]; nlinarith
  have d2 : D / 2 ≤ d := by rw [dr]; nlinarith
  have S := sh q hq.right.left μ m Q' D z0 b d D1 c' l1 l2 l3 tz hd hb hg H9 hPD (cA q hq.right.right μ m d d (by exact_mod_cast (show (dA : ℝ) ≤ d by linarith)) H9)
  have d1 : (4 : ℝ) ≤ d := by linarith
  have bd : n3 b ≤ Cy * (d : ℝ) ^ (-F.γ) := hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) dD (by linarith)) hCy.le)
  obtain ⟨A, B, -⟩ := h9 q hq.left μ m d d (by exact_mod_cast (show (d9 : ℝ) ≤ d by linarith)) H9
  have nm : (Fld.of b).nm = n3 b := by
    unfold Fld.nm Fld.of n3; congr 1; simp [Fin.sum_univ_three]
  obtain ⟨-, x0, z1, z2, r, -⟩ := A (wd F d) (Fld.of b) ⟨le_rfl, hw d (by linarith)⟩ (by rw [nm]; exact bd)
  have B := B b bd
  set V := tvol d d with hV
  have V3 : V = (d : ℝ) ^ 3 := by rw [hV]; unfold tvol; ring
  have dp : (0 : ℝ) < d := by linarith
  have V0 : 0 < V := by rw [V3]; positivity
  set ZP := (ZPhi M F q μ m d d (Fld.of b) (wd F d)).toReal with hZP
  have zp : 0 < ZP := ENNReal.toReal_pos z1 z2
  have dn : (d : ℝ) ^ (-((3 : ℕ) : ℝ)) = V⁻¹ := by rw [Real.rpow_neg dp.le, Real.rpow_natCast, V3]
  rw [dn] at r B
  have V2 : V⁻¹ ≤ 1 / 2 := by
    rw [V3, one_div]; refine inv_anti₀ two_pos ?_
    calc (2 : ℝ) ≤ 4 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) d1 3
  have lg : Real.log ZP ≤ V * Pd M q μ m d d (Fld.of b) (wd F d) + 1 := by
    have r1 := (abs_le.1 r).1
    have r2 : ZP / 2 ≤ M.Zex q.ε μ (2 * m) d d (Fld.of b) (wd F d) := by
      have : 1 / 2 ≤ M.Zex q.ε μ (2 * m) d d (Fld.of b) (wd F d) / ZP := by linarith
      rw [le_div_iff₀ zp] at this; linarith
    have r3 := Real.log_le_log (by positivity) r2
    rw [Real.log_div zp.ne' two_ne_zero] at r3
    have r4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have e1 : V * Pd M q μ m d d (Fld.of b) (wd F d) = Real.log (M.Zex q.ε μ (2 * m) d d (Fld.of b) (wd F d)) := by unfold Pd; rw [← hV]; field_simp
    rw [e1]; linarith
  have ze : ZPhi M F q μ m d d (Fld.of b) (wd F d) = er (Real.exp (Real.log ZP)) := by rw [Real.exp_log zp, hZP]; exact (ENNReal.ofReal_toReal z2).symm
  rw [ze, er_exp_add] at S
  have ex := exp16 (κ := F.κs) hC5 (show 2 ≤ D by linarith) dp dD κ0
  have u1 := upper_of_le S
  refine ⟨upper.mono u1 (by linarith), upper.mono u1 ?_⟩
  have : V * Pd M q μ m d d (Fld.of b) (wd F d) ≤ V * Pp M F q μ m d d b + 1 := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 B).2 V0.le
    rw [mul_inv_cancel₀ V0.ne'] at this; linarith
  linarith

set_option maxHeartbeats 3000000 in
/-- **Theorem G.17, first half, as an application.** `C_per` is the constant of (G29). -/
theorem G17a_of (hM : M.Ok) {h : HC} {Cper e2s : ℝ} (hCper : 0 < Cper) (g29 : G29 rk M h Cper e2s) (h15 : G_15 M) (h16 : G_16 rk M) (cut : Cut27 M)
    (f4 : FHGR.U.Y.F4b rk M) (pb : Pbd M) (c11 : C11D rk M) :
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
    (H9.mono (le_max_right _ _)) hP).2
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
theorem G17_full (hM : M.Ok) (h14 : G_14 rk M) (h15 : G_15 M) (h16 : G_16 rk M) (cut : Cut27 M) (f4 : FHGR.U.Y.F4b rk M) (pb : Pbd M) (c11 : C11D rk M) (h : HC) :
    ∃ cper > 0, ∃ Cper > 0, ∃ e2s > 0, G28 rk M h cper Cper e2s ∧ G29 rk M h Cper e2s ∧ G_17 rk M h Cper e2s := by
  obtain ⟨cp, h1, Cp, h2, e2, h3, h4, h5⟩ := G14_split h14 h
  exact ⟨cp, h1, Cp, h2, e2, h3, h4, h5, G17_of h2 (G17a_of hM h2 h5 h15 h16 cut f4 pb c11)⟩


set_option maxHeartbeats 3000000 in
/-- *One cube*: for every `j ≥ 1`, all open kernels of cubes of side `D_j` with pins at rate `≤ e^{-R^{κ₁}}`, all walls -/
theorem cube20 (hF : Adm3 F) (hM : M.Ok) (hτ : F.X.P₀.τ = M.τ) (h15 : G_15 M) (h16 : G_16 rk M) (cut : Cut27 M) (pb : Pbd M) (c11 : C11D rk M) (pc : PreCh rk M) (s₀ : ℝ) :
    ∃ t : Thr, ∀ t0 : Thr, ∀ C3 C4 R0 : ℝ, 0 < C3 → 0 < C4 → F4c rk M F (t.sup t0) s₀ C3 C4 R0 → ∀ (h : HC) (e2s : ℝ) (c : ℕ → Mem), SeqG rk M F (t.sup t0) h e2s s₀ c →
    ∀ (qq : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ), 0 ≤ qq z →
    (∀ κ > 0, ∀ et > 0, ∀ᶠ n in atTop, ∀ d : ℕ, Even d → κ * (c n).R ≤ d → (d : ℝ) ≤ (c n).R →
      Pp M F (c n).q (c n).μ (c n).m d d (fun i => (c n).a F * z i) ≤ (prm M F (c n).q (c n).μ (c n).m).p + (c n).a F ^ 2 * (qq z + et)) →
    ∀ j, ∀ et > 0, ∀ᶠ n in atTop, ∀ (B : Box) (z0 : ℝ), 0 ≤ z0 → z0 ≤ Real.exp (-((c n).R ^ F.X.κ₁)) → B.IsCube → B.s = DN j (c n).R → (B.L1 : ℝ) = DN j (c n).R →
      So M F (c n).q (c n).μ (c n).m (c n).R z0 (fun i => (c n).a F * z i) B ≤
        er (Real.exp ((prm M F (c n).q (c n).μ (c n).m).p * (DN j (c n).R : ℝ) ^ 3 + (qq z + et) * ((c n).a F ^ 2 * (DN j (c n).R : ℝ) ^ 3))) := by
  obtain ⟨Cq, hCq, h15⟩ := h15
  obtain ⟨Cc, hCc, cut⟩ := cut
  obtain ⟨Cp, hCp, pb⟩ := pb
  obtain ⟨t1, h15⟩ := h15 F hF hτ
  obtain ⟨CK, hK, t2, k0, h16⟩ := h16 Cq hCq F hF hτ s₀
  obtain ⟨t3, cut⟩ := cut F hF hτ
  obtain ⟨t4, pb⟩ := pb F hF hτ
  obtain ⟨t5, dc, c11⟩ := c11 F hF hτ s₀
  obtain ⟨t6, Cr, -, pc⟩ := pc F hF hτ s₀
  obtain ⟨σ0, σ1, ξ0, κξ, κ0, κσ⟩ := exps hF.ok
  have γ0 := hF.gpos
  refine ⟨((t1.sup t2).sup (t3.sup t4)).sup (t5.sup t6), fun t0 C3 C4 R0 hC3 hC4 f4 h e2s c hc qq z q0 tori j et het => ?_⟩
  have zz := sq3_nn z
  -- `e`
  obtain ⟨e, e0, e1, he⟩ : ∃ e, 0 < e ∧ e ≤ 1 / 20 ∧ 10 * C3 * sq3 z * e ≤ et / 4 := by
    refine ⟨min (1 / 20) (et / 4 / (10 * C3 * sq3 z + 1)), by positivity, min_le_left _ _, ?_⟩
    have := min_le_right (1 / 20) (et / 4 / (10 * C3 * sq3 z + 1))
    rw [le_div_iff₀ (by positivity)] at this
    have k : 0 ≤ min (1 / 20) (et / 4 / (10 * C3 * sq3 z + 1)) := by positivity
    linarith
  obtain ⟨Ce, hCe, D15, h15⟩ := h15 e e0 e1 Cp
  have κκ : F.κs < F.X.κ₁ := κξ.trans hF.x.g5.1
  obtain ⟨Ce', hCe', D16, h16⟩ := h16 F.X.κ₁ κκ (n3 z + 1) (by have : 0 ≤ n3 z := Real.sqrt_nonneg _; linarith) e e0 e1 Ce hCe
  obtain ⟨d9, h9⟩ := hyp9v (rk := rk) (t := (((t1.sup t2).sup (t3.sup t4)).sup (t5.sup t6)).sup t0) (s₀ := s₀) hF hM CK
  obtain ⟨Rp0, pc⟩ := pc (1 / 2 ^ (j + 1)) (by positivity)
  set k : ℝ := 2 * k0 * b₀ with dk
  have kk : 0 ≤ k := by positivity
  set K : ℝ := |Cr| + 3 + Cc + 3 * k * Cp + 1 + 10 * C4 * e * (e / 2) ^ (-1 + F.σ) with hK'
  have K0 : 0 ≤ K := by positivity
  have DT : Tendsto (fun R : ℝ => (DN j R : ℝ)) atTop atTop := tendsto_atTop_mono' _ (DN_low j) (tendsto_id.atTop_div_const (by positivity))
  have sh := DT.eventually (Fin.shell (Ce := Ce') (κ := F.κs) (σ := F.σ) (b := 1) κσ one_pos)
  filter_upwards [evR hc sh, tori (1 / 2 ^ (j + 2)) (by positivity) (et / 4) (by positivity), evR hc (small hF.ok z), evR hc (dom hF.ok j K (b := et / 4) (by positivity)),
    evR hc (DT.eventually (eventually_ge_atTop (max (max (max D15 D16) (max dc R0)) (max ((512 + k) / e) (2 * d9))))), evR hc (DN_low j), evR hc (eventually_ge_atTop (max 1 Rp0))]
    with n sh trs b1 dm hD Dl hR B z0 z00 z01 hB hBs hBl
  simp only [max_le_iff] at hD hR
  obtain ⟨⟨⟨D1, D2⟩, D3, D4⟩, D5, D6⟩ := hD
  obtain ⟨R1, Rpc⟩ := hR
  have Rp : 0 < (c n).R := by linarith
  have DR := DN_leR Rp.le j
  have pr := hc.pri n
  obtain ⟨sl, su⟩ := hc.slope n
  set D : ℝ := (DN j (c n).R : ℝ) with hDD
  have Ds : 512 + k ≤ e * D := by have := (div_le_iff₀ e0).1 D5; linarith
  have D128 : 128 ≤ D := by nlinarith
  have Dp : 0 < D := by linarith
  have prD := pr.mono hF DR
  have ok := prD.1
  have slD := InI.mono hF hM ok.e0.1 Dp DR sl
  have hP := c11 _ D D3 prD.left.right.left _ _ slD su
  have hp := pb _ ok.left.left.right.right D _ (c n).m (by linarith) slD
  have z1 : z0 ≤ 1 := z01.trans (Real.exp_le_one_iff.2 (by have := Real.rpow_nonneg Rp.le F.X.κ₁; linarith))
  have κ1p : 0 < F.X.κ₁ := by linarith
  have zD : z0 ≤ Real.exp (-(D ^ F.X.κ₁)) := z01.trans (Real.exp_le_exp.2 (neg_le_neg (Real.rpow_le_rpow Dp.le DR κ1p.le)))
  have aa : 0 < (c n).a F := Real.rpow_pos_of_pos Rp _
  refine iSup₂_le fun lam hl => ?_
  have hw : WallOk B lam .open_ := ⟨hl, trivial⟩
  have B2 : (B.L2 : ℝ) = D := by rw [← hB.2.1]; exact hBl
  have B3 : B.len = D := by rw [hB.2.2.2]; exact hBs
  have VB : B.vol = D ^ 3 := Q_vol hB hBs hBl
  have pc := pc _ _ _ _ D z0 B lam .open_ Rpc (by rw [one_div, inv_mul_eq_div]; exact Dl) DR pr.left.right.right sl su hw (hBl.le.trans DR) (B2.le.trans DR) (B3.le.trans DR) (b := fun i => (c n).a F * z i)
  have R2 := sq_le_rpow R1 σ0.le
  have ea : (c n).a F = (c n).R ^ (-F.γ) := rfl
  rw [← ea] at dm
  set p := (prm M F (c n).q (c n).μ (c n).m).p with hpp
  have D3p : 0 < (c n).a F ^ 2 * D ^ 3 := by positivity
  have Kr : |Cr| * (c n).R ^ (2 + F.σ) ≤ K * (c n).R ^ (2 + F.σ) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ 3 + Cc + 3 * k * Cp + 1 + 10 * C4 * e * (e / 2) ^ (-1 + F.σ) := by positivity
    rw [hK']; linarith
  by_cases triv : er (Real.exp (-(Cp * B.s ^ 3))) ≤ Zu M F (c n).q (c n).μ (c n).m B.s z0 (fun i => (c n).a F * z i) .open_ B lam (fun _ => 1)
  swap
  · -- "discard the trivial case"
    rw [hBs] at triv
    refine (pc.trans (mul_le_mul_left' (not_le.1 triv).le _)).trans ?_
    rw [er_exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have a1 : -(Cp * D ^ 3) ≤ p * D ^ 3 := by have := mul_le_mul_of_nonneg_right (neg_le_of_abs_le hp) (show 0 ≤ D ^ 3 by positivity); linarith
    have a2 : Cr * (c n).R ^ 2 ≤ |Cr| * (c n).R ^ (2 + F.σ) := mul_le_mul (le_abs_self _) R2 (by positivity) (abs_nonneg _)
    have a3 : 0 ≤ (qq z + 3 * et / 4) * ((c n).a F ^ 2 * D ^ 3) := by positivity
    nlinarith
  obtain ⟨Q', hin, hz⟩ := h15 _ ok.left.left.left.left (c n).μ (c n).m B lam .open_ _ z0 (by rw [hBs]; exact D1) hB hw b1 z00 z1 (by rw [hBs]; exact slD) su (by rw [hBs]; exact hP) triv
  have sB : 0 < B.s := by rw [hBs]; exact Dp
  have inb := hin.inB e0 e1 sB
  have cu := cut _ ok.left.left.right.left (c n).μ (c n).m B Q' e (e * D / 2) Cq Ce lam .open_ (fun i => (c n).a F * z i) z0 e0 e1 (by rw [hBs]; linarith) hB hin hw b1 z00 z1
    (by rw [hBs]; exact slD) (by rw [hBs]; exact hP)
  obtain ⟨c', l1, l2, l3, tz, -⟩ := id hin
  rw [hBs] at inb hz cu l2 l3
  obtain ⟨-, -, v3, v4, v5, v6, v7, -, -⟩ := vols (L := D) e0 e1 kk (by simp) l2 l3 D5
  have eD : D ^ 2 * D = D ^ 3 := by ring
  rw [eD] at v3 v4
  have Vq' : Q'.vol = Q'.s ^ 3 := by unfold Box.vol; rw [← c'.2.1, c'.2.2.2, l1]; ring
  -- the torus
  set d : ℕ := Q'.L1 + 2 * k0 * b₀ with dd
  have dr : (d : ℝ) = Q'.s + k := by rw [dd, dk, ← l1]; push_cast; ring
  have ev : Even d := by
    obtain ⟨r, hr⟩ := c'.1.2.2.1
    exact ⟨128 * r + k0 * 256, by rw [dd, hr]; simp only [b₀]; ring⟩
  have d2 : D / 2 ≤ d := by rw [dr]; linarith
  have dD : (d : ℝ) ≤ D := by rw [dr]; nlinarith
  have dR := dD.trans DR
  have tor : TorOk F d d := ⟨ev, ev, le_rfl, le_mul_of_one_le_left (Nat.cast_nonneg _) hF.cp⟩
  have H9 := h9 _ ok D prD d d (by linarith) dD tor _ _ (InI.mono hF hM ok.e0.1 (by linarith) dD slD) su
  have hb : n3 (fun i => (c n).a F * z i) ≤ (n3 z + 1) * D ^ (-F.γ) := by
    have e2 : n3 (fun i => (c n).a F * z i) = (c n).a F * n3 z := by
      unfold n3; simp only [mul_pow]; rw [← Finset.mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq aa.le]
    have nz : 0 ≤ n3 z := Real.sqrt_nonneg _
    have : (c n).a F ≤ D ^ (-F.γ) := Real.rpow_le_rpow_of_nonpos Dp DR (by linarith)
    rw [e2]; nlinarith
  have g30 : G30 D F.X.κ₁ z0 := by
    rcases z00.eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    · exact Or.inr ⟨h0, zD⟩
  have P2 := (h16 _ ok.left.left.left.right (c n).μ (c n).m Q' D z0 _ d D2 c' l1 l2 l3 tz rfl hb g30 H9 hP).2
  have PP := trs d ev (by
    refine le_trans ?_ d2
    have : 1 / 2 ^ (j + 2) * (c n).R = (c n).R / 2 ^ (j + 1) / 2 := by rw [pow_succ 2 (j + 1)]; field_simp
    rw [this]; linarith) dR
  -- the frame, by F.4 at side `D`
  have w1 : 1 ≤ e * D / 2 := by linarith
  have fr : ∀ i ∈ frI, (⨆ (lam' : Record) (_ : Unrestr (fbox B Q' (e * D / 2) i) lam'), Zu M F (c n).q (c n).μ (c n).m D z0 (fun i => (c n).a F * z i) .open_ (fbox B Q' (e * D / 2) i) lam' (fun _ => 1)) ≤
      er (Real.exp (p * (fbox B Q' (e * D / 2) i).vol + C3 * ((c n).a F ^ 2 * sq3 z) * (fbox B Q' (e * D / 2) i).vol +
        C4 * ((fbox B Q' (e * D / 2) i).vol * (e * D / 2) ^ (-1 + F.σ)))) := by
    intro i _
    refine iSup₂_le fun lam' hl => le_of_upper ?_
    obtain ⟨⟨x1, x2, x3⟩, x4, x5, x6⟩ := fbox_sides (w := e * D / 2) inb i
    have := f4 _ (c n).μ (c n).m D (e * D / 2) z0 _ _ lam' D4 prD slD su b1 z00 zD w1 x1 x2 x3 (x4.trans hBl.le) (x5.trans B2.le) (x6.trans B3.le) hl
    rwa [sq3_smul] at this
  have tot := pc.trans (mul_le_mul_left' (hz.trans (mul_le_mul_left' (cu.trans (mul_le_mul' (mul_le_mul_left' (le_of_upper P2) _) (Finset.prod_le_prod' fr))) 2)) _)
  have two : (2 : ℝ≥0∞) = er (Real.exp (Real.log 2)) := by rw [Real.exp_log two_pos]; simp [er]
  rw [er_exp_sum, er_exp_add, er_exp_add, two, er_exp_add, er_exp_add] at tot
  refine tot.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have nV : ∑ i ∈ frI, (fbox B Q' (e * D / 2) i).vol = D ^ 3 - Q'.s ^ 3 := by rw [fbox_vol inb, Vq', VB]
  set eq := frI.equivFin
  have re : ∀ f : Fin 3 × Fin 3 × Fin 3 → ℝ, ∑ i ∈ frI, f i = ∑ j : Fin frI.card, f (eq.symm j).1 := by
    intro f; rw [← Finset.sum_coe_sort frI f]; exact (Equiv.sum_comp eq.symm fun x : frI => f x.1).symm
  rw [re] at nV ⊢
  have l00 : 0 ≤ Q'.s := by linarith
  have tv : tvol d d = (d : ℝ) ^ 3 := by unfold tvol; ring
  rw [tv]
  have fin := sum20 (p := p) (Cp := Cp) (qq := qq z) (C3 := C3) (C4 := C4) (Cc := Cc) (Cr := Cr) (Ce' := Ce') (D := D) (R := (c n).R) (V := D ^ 3) (l := Q'.s) (k := k) (d := d)
    (PP := Pp M F (c n).q (c n).μ (c n).m d d fun i => (c n).a F * z i) (a2 := (c n).a F ^ 2) (S := sq3 z) (e := e) (σ := F.σ) (W := D ^ (2 + F.κs) * Real.log (2 * D)) (et := et / 4)
    (v := fun j => (fbox B Q' (e * D / 2) (eq.symm j).1).vol) hp (by linarith) hC3 hC4 hCc zz (by positivity) e0 kk (by linarith) DR R2 σ0 rfl v3 (by rw [dr]; exact v4) (by rw [dr]; exact v5)
    (by rw [dr]; have : Q'.s ^ 3 ≤ (Q'.s + k) ^ 3 := pow_le_pow_left₀ l00 (by linarith) 3
        linarith) (by linarith) PP (by rw [← mul_assoc]; linarith) nV he
  rw [← hK'] at fin
  have e4 : Ce' * D ^ (2 + F.κs) * Real.log (2 * D) = Ce' * (D ^ (2 + F.κs) * Real.log (2 * D)) := by ring
  rw [e4]
  refine fin.trans ?_
  have e5 : (qq z + et) * ((c n).a F ^ 2 * D ^ 3) = (c n).a F ^ 2 * D ^ 3 * (qq z + 2 * (et / 4)) + et / 4 * ((c n).a F ^ 2 * D ^ 3) + et / 4 * ((c n).a F ^ 2 * D ^ 3) := by ring
  rw [e5]
  have : 0 ≤ et / 4 * ((c n).a F ^ 2 * D ^ 3) := by positivity
  linarith
set_option maxHeartbeats 2000000 in
/-- **Theorem G.20** -/
theorem G20_full (hM : M.Ok) {h : HC} {cper Cper e2s : ℝ} (hcp : 0 < cper) (hCp : 0 < Cper) (g28 : G28 rk M h cper Cper e2s) (h15 : G_15 M) (h16 : G_16 rk M) (f4 : F4u rk M)
    (cutT : CutT rk M) (cut : CutN M) (c27 : Cut27 M) (cv : CvxT M) (hz : HolZ M) (pb : Pbd M) (c11 : C11D rk M) (pc : PreCh rk M) : G_20 rk M h e2s := by
  intro F hF hτ s₀
  obtain ⟨t1, C3', -, H⟩ := G18_of hM hcp hCp g28 f4 cutT cut cv hz c11 F hF hτ s₀
  obtain ⟨t2, C3, hC3, C4, hC4, R0, f4⟩ := f4 F hF hτ s₀
  obtain ⟨t3, Cc, hCc, cutT⟩ := cutT F hF hτ s₀
  obtain ⟨t4, Cc', hCc', cut⟩ := cut F hF hτ
  obtain ⟨t5, dc, c11'⟩ := c11 F hF hτ s₀
  obtain ⟨t6, cube⟩ := cube20 hF hM hτ h15 h16 c27 pb c11 pc s₀
  refine ⟨t1.sup (t6.sup (t2.sup (t3.sup (t4.sup t5)))), fun c hc qj qq hq ρ hρ z et het => ?_⟩
  obtain ⟨φ, hφ, qj', qq', a1, a2, -, -, -, a6⟩ := H _ c hc
  have q0 := q_props hφ hq a1 fun j hj z => ⟨(mul_nonneg hcp.le (sq3_nn z)).trans (a2 j hj z).1, a6 j hj z⟩
  have qz : 0 ≤ qq z := (q0 1 le_rfl z).1.trans (q0 1 le_rfl z).2
  have c' : SeqG rk M F (t6.sup (t2.sup (t3.sup (t4.sup t5)))) h e2s s₀ c := ⟨hc.top, fun n => (hc.pri n).right, hc.slope, hc.h14⟩
  have f4' : F4c rk M F (t6.sup (t2.sup (t3.sup (t4.sup t5)))) s₀ C3 C4 R0 := fun q μ m R w1 z0 b B lam h1 h2 => f4 q μ m R w1 z0 b B lam h1 h2.right.left
  have tor := fun κ (hκ : (0 : ℝ) < κ) et (he : (0 : ℝ) < et) => G19u hF hC3 hC4 hCc (t := t6.sup (t2.sup (t3.sup (t4.sup t5)))) f4'
    (fun f hf => by obtain ⟨R0, x⟩ := cutT f hf; exact ⟨R0, fun q μ m R d b h1 h2 => x q μ m R d b h1 h2.right.right.left⟩) c' hq q0 hκ z he
  obtain ⟨κ, hκ, k1, k2, k3⟩ : ∃ κ > 0, 2 * κ ≤ ρ 0 ∧ 2 * κ ≤ ρ 1 ∧ 2 * κ ≤ ρ 2 := by
    refine ⟨min (ρ 0) (min (ρ 1) (ρ 2)) / 2, by have := (hρ 0).1; have := (hρ 1).1; have := (hρ 2).1; positivity, ?_, ?_, ?_⟩
    · have := min_le_left (ρ 0) (min (ρ 1) (ρ 2)); linarith
    · have := (min_le_right (ρ 0) (min (ρ 1) (ρ 2))).trans (min_le_left _ _); linarith
    · have := (min_le_right (ρ 0) (min (ρ 1) (ρ 2))).trans (min_le_right _ _); linarith
  obtain ⟨j, -, hj, jκ⟩ := choose_j (6 * C3 * sq3 z) κ hκ (et := et / 3) (by positivity)
  filter_upwards [cube _ C3 C4 R0 hC3 hC4 f4' h e2s c c' qq z qz tor j (et / 3) (by positivity), evR hc (small hF.ok z), evR hc (eventually_ge_atTop (max (max R0 dc) (max 1 (256 / κ)))),
    evR hc (DN_pos j), evR hc (DN_low j), evR hc (dom0 hF.ok (3 * 2 ^ (j + 1) * Cc' + 6 * C4) (b := et / 3 * κ ^ 3) (by positivity))]
    with n h1 h2 h3 h4 h5 h6 S lam ext z0 _ s1 s2 s3 u3 u1 u2 hw z00 z01
  simp only [max_le_iff] at h3
  obtain ⟨⟨R0', Rc⟩, R1, Rk⟩ := h3
  have Rp : 0 < (c n).R := by linarith
  obtain ⟨sl, su⟩ := hc.slope n
  have pr := (hc.pri n).right
  have aa : 0 < (c n).a F := Real.rpow_pos_of_pos Rp _
  rw [div_le_iff₀ hκ] at Rk
  have b2 : (b₀ : ℝ) = 256 := by norm_num [b₀]
  rw [b2] at s1 s2 s3
  have low : ∀ {x r : ℝ}, |x - r * (c n).R| ≤ 256 → 2 * κ ≤ r → κ * (c n).R ≤ x := fun h hr => by
    have := (abs_le.1 h).1; have := mul_le_mul_of_nonneg_right hr Rp.le; linarith
  have g1 := low s1 k1; have g2 := low s2 k2; have g3 := low s3 k3
  have Dκ : (DN j (c n).R : ℝ) ≤ κ * (c n).R := by
    refine (DN_le Rp.le j).trans ?_
    calc (c n).R / 2 ^ j = 1 / 2 ^ j * (c n).R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right jκ Rp.le
  have z1 : z0 ≤ 1 := z01.trans (Real.exp_le_one_iff.2 (by have := Real.rpow_nonneg Rp.le F.X.κ₁; linarith))
  have cu := fun n' a1 a2 a3 dv => cut _ pr.right.right.right.left.1 (c n).μ (c n).m (c n).R z0 (fun i => (c n).a F * z i) S lam ext n' a1 a2 a3 R1 sl
    (c11' _ _ Rc pr.right.right.right.right _ _ sl su) h2 z00 z1 hw u1 u2 u3 dv
  have fb := fill_bound hF hC3 hC4 hCc' hκ f4' (c := c n) (j := j) (z0 := z0) (z := z) (y := qq z + et / 3) (Q := S) (L1 := S.L1) (L2 := S.L2) (L3 := S.len) R0' R1 pr sl su h2 z00 z01 h4 h5
    (by linarith) (by exact_mod_cast Dκ.trans g1) (by exact_mod_cast Dκ.trans g2) (Dκ.trans g3) u1 u2 u3 g1 g2 g3 cu (fun B b1 b2 b3 => h1 B z0 z00 z01 b1 b2 b3)
  refine upper.mono fb ?_
  have V : S.vol = (S.L1 : ℝ) * S.L2 * S.len := rfl
  rw [← V]
  have V3 : (κ * (c n).R) ^ 3 ≤ S.vol := by
    rw [V]; calc (κ * (c n).R) ^ 3 = (κ * (c n).R) * (κ * (c n).R) * (κ * (c n).R) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul g1 g2 (by positivity) (by positivity)) g3 (by positivity) (by positivity)
  have V0 : 0 ≤ S.vol := le_trans (by positivity) V3
  have h7 : et / 3 * κ ^ 3 * (((c n).R ^ (-F.γ)) ^ 2 * (c n).R ^ 3) ≤ (c n).a F ^ 2 * S.vol * (et / 3) := by
    have := mul_le_mul_of_nonneg_left V3 (show 0 ≤ et / 3 * (c n).a F ^ 2 by positivity)
    have ea : (c n).a F = (c n).R ^ (-F.γ) := rfl
    rw [← ea]; calc _ = et / 3 * (c n).a F ^ 2 * (κ * (c n).R) ^ 3 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have h8 := mul_le_mul_of_nonneg_left (show qq z + et / 3 + 6 * C3 * sq3 z / (κ * 2 ^ j) ≤ qq z + et / 3 + et / 3 by linarith) (show 0 ≤ (c n).a F ^ 2 * S.vol by positivity)
  have e1 : (c n).a F ^ 2 * S.vol * (qq z + et) = (c n).a F ^ 2 * S.vol * (qq z + et / 3 + et / 3) + (c n).a F ^ 2 * S.vol * (et / 3) := by ring
  have e2 : ((c n).P F M).p = (prm M F (c n).q (c n).μ (c n).m).p := rfl
  rw [e1, e2]; linarith

set_option maxHeartbeats 1000000 in
/-- **Lemma G.18 with (E1)**: the lower constant of `q` is `c_per` of G.14, the upper one is `C₃` of Lemma F.4 -/
theorem G18_C (hM : M.Ok) {h : HC} {cper Cper e2s : ℝ} (hcp : 0 < cper) (hCp : 0 < Cper) (g28 : G28 rk M h cper Cper e2s) {F : Fix3} {C3 : ℝ} (hC3 : 0 < C3) (f4 : F4uAt rk M F C3) (cutT : CutT rk M) (cut : CutN M) (cv : CvxT M)
    (hz : HolZ M) (c11 : C11D rk M) (hF : Adm3 F) (hτ : F.X.P₀.τ = M.τ) (s₀ : ℝ) : ∃ t : Thr, ∀ t' : Thr, ∀ c, SeqG rk M F (t.sup t') h e2s s₀ c →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ qj qq, QLim M F (c ∘ φ) qj qq ∧ (∀ j ≥ 1, ∀ z, cper * sq3 z ≤ qj j z ∧ qj j z ≤ C3 * sq3 z ∧ qj j z ≤ qj (j + 1) z) ∧
        (∀ j ≥ 1, Cvx (qj j)) ∧ Cvx qq ∧ (∀ z, qq z ≤ C3 * sq3 z) ∧ ∀ j ≥ 1, ∀ z, qj j z ≤ qq z := by
  obtain ⟨t1, lo⟩ := low18 hF hM hτ hcp hCp g28 cutT cv c11 s₀
  obtain ⟨t2, C4, hC4, R0, f4⟩ := f4 s₀
  obtain ⟨t3, Cc, hCc, cut⟩ := cut F hF hτ
  obtain ⟨t4, dc, c11⟩ := c11 F hF hτ s₀
  refine ⟨t1.sup (t2.sup (t3.sup t4)), fun t' c hc => ?_⟩
  have mv : ∀ {t0 : Thr}, (∀ {q D}, SPrAll rk M F q ((t1.sup (t2.sup (t3.sup t4))).sup t') s₀ D → SPrAll rk M F q t0 s₀ D) → SeqG rk M F t0 h e2s s₀ c :=
    fun hh => ⟨hc.top, fun n => hh (hc.pri n), hc.slope, hc.h14⟩
  have low := lo (t2.sup (t3.sup t4)) c (mv fun h => h.left)
  have c2 : SeqG rk M F t2 h e2s s₀ c := mv fun h => h.left.right.left
  have c3 : SeqG rk M F (t2.sup (t3.sup t4)) h e2s s₀ c := mv fun h => h.left.right
  have up := fun j z et (he : (0 : ℝ) < et) => up18 hF hC4 f4 c2 j z he
  -- limits at rational points
  obtain ⟨L, φ, hφ, hL⟩ := CompactSpace.tendsto_subseq (fun n => fun i : ℕ × (Fin 3 → ℚ) => rat M F (c n) i.1 fun k => (i.2 k : ℝ))
  have hL' : ∀ j (r : Fin 3 → ℚ), Tendsto (fun n => rat M F (c (φ n)) j fun k => (r k : ℝ)) atTop (𝓝 (L (j, r))) := fun j r => (tendsto_pi_nhds.1 hL) (j, r)
  have ht := hφ.tendsto_atTop
  have lowφ := fun j hj z et he => ht.eventually (low j hj z et he)
  have upφ := fun j z et he => ht.eventually (up j z et he)
  have fin : ∀ {x : EReal} {u v : ℝ}, (u : EReal) ≤ x → x ≤ (v : EReal) → ((x.toReal : ℝ) : EReal) = x := fun h1 h2 =>
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) h2) (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h1)
  have cn := sq3_nn
  have real : ∀ j ≥ 1, ∀ z, ∀ᶠ n in atTop, (((rat M F (c (φ n)) j z).toReal : ℝ) : EReal) = rat M F (c (φ n)) j z ∧ -1 ≤ (rat M F (c (φ n)) j z).toReal ∧
      (rat M F (c (φ n)) j z).toReal ≤ C3 * sq3 z + 1 := fun j hj z => by
    filter_upwards [lowφ j hj z 1 one_pos, upφ j z 1 one_pos] with n h1 h2
    have e := fin h1 h2
    refine ⟨e, ?_, ?_⟩
    · rw [← e, EReal.coe_le_coe_iff] at h1; have := mul_nonneg hcp.le (cn z); linarith
    · rw [← e, EReal.coe_le_coe_iff] at h2; exact h2
  have ex : ∀ j ≥ 1, ∀ z, ∃ l : ℝ, Tendsto (fun n => (rat M F (c (φ n)) j z).toReal) atTop (𝓝 l) := fun j hj => by
    refine dens hC3.le (fun x y α β ha hb hab et he => ?_) (fun z => (real j hj z).mono fun n h => h.2.2) (fun z => (real j hj z).mono fun n h => h.2.1) fun r => ?_
    · filter_upwards [real j hj x, real j hj y, real j hj (fun i => α * x i + β * y i), ht.eventually (evR hc (DN_pos j)), ht.eventually (evR hc (eventually_gt_atTop 0)), ht.eventually (evR hc (eventually_ge_atTop dc))] with n h1 h2 h3 h4 h5 h6
      have := cvx18 hz (c11 _ _ h6 (hc.pri (φ n)).left.right.right.right _ _ (hc.slope (φ n)).1 (hc.slope (φ n)).2) h5 h4 x y ha hb hab h1.1.ge h2.1.ge
      rw [← h3.1, EReal.coe_le_coe_iff] at this
      linarith
    · refine ⟨(L (j, r)).toReal, ?_⟩
      have a1 := ge_of_tendsto (hL' j r) (lowφ j hj _ 1 one_pos)
      have a2 := le_of_tendsto (hL' j r) (upφ j _ 1 one_pos)
      exact (EReal.tendsto_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) a2) (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) a1)).comp (hL' j r)
  choose! qj hq using ex
  have hQ : ∀ j ≥ 1, ∀ z, Tendsto (fun n => rat M F (c (φ n)) j z) atTop (𝓝 ((qj j z : ℝ) : EReal)) := fun j hj z =>
    ((continuous_coe_real_ereal.tendsto _).comp (hq j hj z)).congr' ((real j hj z).mono fun n h => h.1)
  have b1 : ∀ j ≥ 1, ∀ z, cper * sq3 z ≤ qj j z := fun j hj z => le_of_forall_pos_le_add fun et he => by
    have := ge_of_tendsto (hQ j hj z) (lowφ j hj z et he)
    rw [EReal.coe_le_coe_iff] at this; linarith
  have b2 : ∀ j ≥ 1, ∀ z, qj j z ≤ C3 * sq3 z := fun j hj z => le_of_forall_pos_le_add fun et he => by
    have := le_of_tendsto (hQ j hj z) (upφ j z et he)
    rwa [EReal.coe_le_coe_iff] at this
  have b0 : ∀ j ≥ 1, ∀ z, 0 ≤ qj j z := fun j hj z => (mul_nonneg hcp.le (cn z)).trans (b1 j hj z)
  have cφ : SeqG rk M F (t2.sup (t3.sup t4)) h e2s s₀ (c ∘ φ) := ⟨hc.top.comp ht, fun n => c3.pri _, fun n => hc.slope _, fun f h0 h1 => ht.eventually (hc.h14 f h0 h1)⟩
  have b3 : ∀ j ≥ 1, ∀ z, qj j z ≤ qj (j + 1) z := fun j hj z => le_of_forall_pos_le_add fun et he => by
    have := mono18 (C3 := C3) (C4 := C4) (R0 := R0) (Cc := Cc) (dc := dc) hF hC3 hC4 hCc (fun q μ m R w1 z0 b B lam h1 h2 => f4 q μ m R w1 z0 b B lam h1 h2.left) (fun q hq => cut q hq.right.left)
      (fun q D hD hS => c11 q D hD hS.right.right) cφ j z (b0 (j + 1) (by omega) z) (hQ (j + 1) (by omega) z) he
    have := le_of_tendsto (hQ j hj z) this
    rwa [EReal.coe_le_coe_iff] at this
  have b4 : ∀ j ≥ 1, Cvx (qj j) := fun j hj => by
    refine ⟨convex_univ, fun x _ y _ α β ha hb hab => ?_⟩
    rcases ha.eq_or_lt with rfl | ha
    · have : β = 1 := by linarith
      subst this; simp
    rcases hb.eq_or_lt with rfl | hb
    · have : α = 1 := by linarith
      subst this; simp
    refine le_of_tendsto_of_tendsto (hq j hj _) (((hq j hj x).const_mul α).add ((hq j hj y).const_mul β)) ?_
    filter_upwards [real j hj x, real j hj y, real j hj (α • x + β • y), ht.eventually (evR hc (DN_pos j)), ht.eventually (evR hc (eventually_gt_atTop 0)), ht.eventually (evR hc (eventually_ge_atTop dc))] with n h1 h2 h3 h4 h5 h6
    have := cvx18 hz (c11 _ _ h6 (hc.pri (φ n)).left.right.right.right _ _ (hc.slope (φ n)).1 (hc.slope (φ n)).2) h5 h4 x y ha hb hab h1.1.ge h2.1.ge
    rwa [show (fun i => α * x i + β * y i) = α • x + β • y from rfl, ← h3.1, EReal.coe_le_coe_iff] at this
  obtain ⟨qq, h1, h2, h3, h4⟩ := q_of_qj (C3 := C3) (fun j hj z => ⟨b0 j hj z, b2 j hj z, b3 j hj z⟩) b4
  exact ⟨φ, hφ, qj, qq, ⟨hQ, h1⟩, fun j hj z => ⟨b1 j hj z, b2 j hj z, b3 j hj z⟩, b4, h2, fun z => (h3 z).2, h4⟩

theorem dens_full (hM : M.Ok) {h : HC} {cper Cper e2s : ℝ} (hcp : 0 < cper) (hCp : 0 < Cper) (g28 : G28 rk M h cper Cper e2s) (f4 : F4uC rk M) (cutT : CutT rk M) (cut : CutN M)
    (cv : CvxT M) (hz : HolZ M) (c11 : C11D rk M) (C1 : ℝ) : ∃ Cq, DensG rk M h e2s C1 cper Cq := by
  obtain ⟨C3, h3, f4⟩ := f4 C1
  refine ⟨C3, fun F hF hτ h1 s₀ => ?_⟩
  obtain ⟨t, H⟩ := G18_C hM hcp hCp g28 h3 (f4 F hF hτ h1) cutT cut cv hz c11 hF hτ s₀
  refine ⟨t.sup t, fun c hc => ?_⟩
  obtain ⟨φ, hφ, qj, qq, a1, a2, a3, a4, a5, a6⟩ := H t c hc
  refine ⟨φ, hφ, qj, qq, a1, hcp, fun x y s h0 h1 => ?_, fun z => ⟨((a2 1 le_rfl z).1).trans (a6 1 le_rfl z), a5 z⟩⟩
  have := a4.2 (Set.mem_univ x) (Set.mem_univ y) h0 (by linarith : (0 : ℝ) ≤ 1 - s) (by ring)
  simpa [Pi.add_def, Pi.smul_def] using this

#print axioms G10_of
#print axioms G16_of
#print axioms G17_full
#print axioms G18_full
#print axioms G19_full
#print axioms G20_full
#print axioms dens_full
end FHGR.U.X
