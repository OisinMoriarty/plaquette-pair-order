/-
FH.T_J2: how the parts fit. Steps 1, 2, 6 of J.3 with the concrete statements: the fields `step1`, `step6a`, `step6b` of `J.SideInputs` for the
assertions `As` and torus statements `To` of FH.T_J1.
`SPr1`, `Seq1`, `G_17c`, `G_20c` are copies of `FHGR.SPrAll`, `SeqG`, `G_17` (second clause), `G_20` with ONE correction: Theorem D.4 is asked for sides
`≥ 1` only. In GR_Stmt the clause reads "for all `s > 0` and all slopes of `I_s`"; `I_s` grows to all of `ℝ` as `s → 0`, so D.4 with one constant `C4`
is asked at every real slope, which nothing supplies. The proofs of FH.GR_* use the clause at `s = d ≥ 1` and `s = R ≥ L₁ ≥ 1` only.
No axioms, no `sorry`.
-/
import FH.T_J1
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T
open FH FHG

/-- S-prior(`D`) for every slope of the window of each side -/
def SPr1 (rk : FHG.RankRule) (M : Model) (F : Fix3) (q : Par) (t : Thr) (s₀ D : ℝ) : Prop := q.Ok F t ∧
  (∀ s μ m, 3 / 2 * q.Df ≤ s → s ≤ (1 - F.X.cgap) * D → InI M F q s μ → Sub M q.ε μ m → FHGR.LocAt M F q rk μ m s) ∧
  ∀ s μ m, 1 ≤ s → InI M F q s μ → Sub M q.ε μ m → FHG.D4 F q (M := M) s₀ μ m
/-- the clause of GR_Stmt asks more -/
theorem SPr1.of_all {rk : FHG.RankRule} {M : Model} {F : Fix3} {q : Par} {t : Thr} {s₀ D : ℝ} (h : FHGR.SPrAll rk M F q t s₀ D) : SPr1 rk M F q t s₀ D :=
  ⟨h.1, h.2.1, fun s μ m a => h.2.2 s μ m (by linarith)⟩
/-- sequences of G.9 -/
structure Seq1 (rk : FHG.RankRule) (M : Model) (F : Fix3) (t : Thr) (h : HC) (e2s s₀ : ℝ) (c : ℕ → FHGR.Mem) : Prop where
  top : Tendsto (fun n => (c n).R) atTop atTop
  pri : ∀ n, SPr1 rk M F (c n).q t s₀ (c n).R
  slope : ∀ n, InI M F (c n).q (c n).R (c n).μ ∧ Sub M (c n).q.ε (c n).μ (c n).m
  h14 : ∀ f, 0 < f → f < 1 → ∀ᶠ n in atTop, ∀ d J : ℕ, TorOk F d J → f * (c n).R ≤ d → (d : ℝ) ≤ (1 - F.X.cgap) * (c n).R →
    FHGR.Hyp14 M F (c n).q h e2s (c n).L₁ (c n).μ d J
/-- the upper bound (G35) at side `Q.s` for all walls, prices and fields -/
def U17 (M : Model) (F : Fix3) (q : Par) (μ m D : ℝ) : Prop := ∀ (Q : Box) (lam : Record) (ext : FHG.ExtM) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ), Q.s = D →
  Q.IsCube → FHGR.WallOk Q lam ext → B10 (prm M F q μ m) Q.s H b → er (1 / 2 * cstar F.X.P₀ * Q.s ^ F.ξ) ≤ H → B9 (prm M F q μ m) Q.s H Hact →
    upper (FHGR.Zu M F q μ m Q.s (gOf Hact) b ext Q lam fun _ => 1) ((prm M F q μ m).p * Q.vol + F.X.C₁ / 4 * sq3 b * Q.vol +
      F.X.C₂ / 4 * Q.s ^ (2 + F.σ))
/-- Theorem G.17, second clause -/
def G_17c (rk : FHG.RankRule) (M : Model) (h : HC) (Cper e2s : ℝ) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr,
  8 * Cper ≤ F.X.C₁ → ∃ e, 0 < e ∧ e ≤ 1 / 20 ∧ ∃ D0, ∀ q : Par, ∀ L₁ μ m D, D0 ≤ D → SPr1 rk M F q t s₀ D → InI M F q D μ → Sub M q.ε μ m →
    (∀ d : ℕ, Even d → (1 - 4 * e) * D ≤ d → (d : ℝ) ≤ (1 - e) * D → FHGR.Hyp14 M F q h e2s L₁ μ d d) → U17 M F q μ m D
/-- the conclusion of G.20 along `c` for the density `qq` -/
def U20 (M : Model) (F : Fix3) (c : ℕ → FHGR.Mem) (qq : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ ρ : Fin 3 → ℝ, (∀ i, 0 < ρ i ∧ ρ i ≤ 1) → ∀ z, ∀ et > 0, ∀ᶠ n in atTop, ∀ (S : Box) (lam : Record) (ext : FHG.ExtM) (z0 : ℝ),
    S.OnLattice → |(S.L1 : ℝ) - ρ 0 * (c n).R| ≤ b₀ → |(S.L2 : ℝ) - ρ 1 * (c n).R| ≤ b₀ → |S.len - ρ 2 * (c n).R| ≤ b₀ → S.len ≤ (c n).R →
    (S.L1 : ℝ) ≤ (c n).R → (S.L2 : ℝ) ≤ (c n).R → FHGR.WallOk S lam ext → 0 ≤ z0 → z0 ≤ Real.exp (-((c n).R ^ F.X.κ₁)) →
      upper (FHGR.Zu M F (c n).q (c n).μ (c n).m (c n).R z0 (fun i => (c n).a F * z i) ext S lam fun _ => 1)
        (((c n).P F M).p * S.vol + (c n).a F ^ 2 * S.vol * (qq z + et))
/-- Theorem G.20 -/
def G_20c (rk : FHG.RankRule) (M : Model) (h : HC) (e2s : ℝ) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr,
  ∀ c, Seq1 rk M F t h e2s s₀ c → ∀ qj qq, FHGR.QLim M F c qj qq → U20 M F c qq
/-- NAMED. (C23), `n = 2`, with `ε₂(R₀) ≤ ε₂^*` by the choice of `R₀` (0.5): the threshold is `t.Rmin` -/
def Eps2N (rk : FHG.RankRule) (M : Model) : Prop := ∀ e2s > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ d0 : ℝ, ∀ q D, SPr1 rk M F q t s₀ D →
  ∀ d J : ℕ, d0 ≤ d → (d : ℝ) ≤ D → TorOk F d J → ∀ μ m, InI M F q d μ → Sub M q.ε μ m → ∃ e2 ≤ e2s, FHGR.Eps2 M F q μ d J e2

section
variable {rk : FHG.RankRule} {M : Model} {F : Fix3} {hF : F.Ok} {CK : ℝ} {T : Thr} {q : ℕ → Par} {hb : ∀ n, Base F T (q n)}
  {hD : Tendsto (fun n => (q n).Df) atTop atTop} {h : HC} {C9 : ℝ} {cF : ℕ → ℝ} {I : J.TorusInputs (Chof hF CK T q hb hD) (As rk M F q) (To rk M F h C9 q cF)}

theorem cand_ok {s : J.Sq} (hs : J.Cand _ _ _ I s) (k : ℕ) : (Par.at (q (s k).1) (s k).2.1).Ok F T :=
  (hb _).ok (hs.pos k) ((hs.small k).trans_le (min_le_left _ _))
/-- S-prior at the side `D_k` of a sequence of candidates, for all slopes -/
theorem cand_spr {t : Thr} {s₀ : ℝ} (h4 : D4all M F T s₀) (hT : ∀ q : Par, q.Ok F T → q.Ok F t) {s : J.Sq} (hs : J.Cand _ _ _ I s) (k : ℕ) :
    SPr1 rk M F (Par.at (q (s k).1) (s k).2.1) t s₀ (s k).2.2 := by
  refine ⟨hT _ (cand_ok hs k), fun d μ m a b hμ hm => ?_, fun d μ m a hμ hm => h4 _ (cand_ok hs k) d μ m a hμ hm⟩
  obtain ⟨x, y, z, w⟩ := hs.sprior _ _ _ k d a b
  exact ⟨w μ m hμ hm, z μ m hμ hm, y μ m hμ hm, (x μ m hμ hm).1⟩
/-- the number `L₁` of G.3 at a candidate -/
def L1k (I : J.TorusInputs (Chof hF CK T q hb hD) (As rk M F q) (To rk M F h C9 q cF)) (n : ℕ) : ℝ := ((max 1 (J.L₁ _ _ _ I n) : ℕ) : ℝ)

set_option maxHeartbeats 1000000 in
/-- **Step 2**: the hypotheses of Theorem G.14 (`FHGR.Hyp14`: (G7), anchor, `ε₂(R₀)`) at every torus of side `d₀ ≤ d ≤ D_k` -/
theorem hyp14_of (hM : M.Ok) {t : Thr} {e2s s₀ d1 : ℝ} (h4 : D4all M F T s₀) (hT : ∀ q : Par, q.Ok F T → q.Ok F t)
    (e2 : ∀ q D, SPr1 rk M F q t s₀ D → ∀ d J : ℕ, d1 ≤ d → (d : ℝ) ≤ D → TorOk F d J → ∀ μ m, InI M F q d μ → Sub M q.ε μ m → ∃ e2 ≤ e2s, FHGR.Eps2 M F q μ d J e2) :
    ∃ d0 : ℝ, ∀ s, J.Cand _ _ _ I s → ∀ k (d Jt : ℕ), d0 ≤ d → (d : ℝ) ≤ (s k).2.2 → TorOk F d Jt → ∀ μ m, InI M F (q (s k).1) (s k).2.2 μ → Sub M (s k).2.1 μ m →
      FHGR.Hyp14 M F (Par.at (q (s k).1) (s k).2.1) h e2s (L1k I (s k).1) μ d Jt := by
  obtain ⟨t0, t1⟩ := hF.θ
  have τ0 := hM.pos.1
  obtain ⟨g, hg⟩ := J.g9side_small (Kof hF CK) (1 / 2) (by norm_num)
  refine ⟨max (max d1 g) (max (4 / F.θ) (max (4 * M.τ / F.θ) 1)), fun s hs k d Jt hd hdD hJ μ m hμ hm => ?_⟩
  have ok := cand_ok hs k
  have x1 : d1 ≤ d := ((le_max_left _ _).trans (le_max_left _ _)).trans hd
  have x2 : g ≤ d := by exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans hd
  have x3 : 4 / F.θ ≤ d := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
  have x4 : 4 * M.τ / F.θ ≤ d := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hd
  have x5 : (1 : ℝ) ≤ d := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hd
  have L1 : (1 : ℝ) ≤ L1k I (s k).1 := by unfold L1k; exact_mod_cast le_max_left _ _
  have iD : InI M F (q (s k).1) d μ := InI.mono hF hM ok.e0.1 (by linarith) hdD hμ
  have gap : (Kof hF CK).cgap ≤ 1 / 4 := (Kof hF CK).cgap_le
  obtain ⟨-, G2, G3⟩ := J.supply_G14 _ _ _ I (hs.pos k) (hs.small k) (hs.sprior _ _ _ k) hdD (by have := hg d x2; nlinarith)
  change (s k).2.1 ≤ ((4 * L1k I (s k).1 / F.θ) ^ 4)⁻¹ at G2
  change 4 * L1k I (s k).1 / F.θ < d → ∃ R : ℕ, Even R ∧ F.θ * d / 2 ≤ R ∧ (R : ℝ) ≤ F.θ * d ∧ _ at G3
  refine ⟨?_, ?_, e2 _ _ (cand_spr h4 hT hs k) d Jt x1 hdD hJ μ m iD hm⟩
  · show (s k).2.1 ≤ Dst F (Par.at (q (s k).1) (s k).2.1) (L1k I (s k).1) ^ (-4 : ℝ)
    unfold Dst
    rcases max_choice ((q (s k).1).ε₀ ^ (-F.A)) (4 * L1k I (s k).1 / F.θ) with hh | hh
    · change _ ≤ (max ((q (s k).1).ε₀ ^ (-F.A)) (4 * L1k I (s k).1 / F.θ)) ^ (-4 : ℝ)
      rw [hh, ← Real.rpow_mul (show 0 ≤ (q (s k).1).ε₀ from le_of_lt ok.e0.1), show -F.A * -4 = 4 * F.A by ring]
      exact ok.e.2.1
    · change _ ≤ (max ((q (s k).1).ε₀ ^ (-F.A)) (4 * L1k I (s k).1 / F.θ)) ^ (-4 : ℝ)
      rw [hh, Real.rpow_neg (by positivity)]
      exact_mod_cast G2
  · by_cases hl : 4 * L1k I (s k).1 / F.θ < d
    · obtain ⟨R, hev, r1, r2, -, hH⟩ := G3 hl
      refine ⟨R, ⟨hev, r1, r2⟩, fun _ => ?_⟩
      have Rp : (0 : ℝ) < R := lt_of_lt_of_le (by positivity) r1
      have R2 : 2 * M.τ ≤ R := by rw [div_le_iff₀ t0] at x4; linarith
      set j := ⌈(R : ℝ) / (2 * M.τ)⌉₊
      have k1 : (R : ℝ) / (2 * M.τ) ≤ j := Nat.le_ceil _
      have k2 : (j : ℝ) < R / (2 * M.τ) + 1 := Nat.ceil_lt_add_one (by positivity)
      rw [div_le_iff₀ (by positivity)] at k1
      have k3 : (j : ℝ) * (2 * M.τ) < R + 2 * M.τ := by
        have := mul_lt_mul_of_pos_right k2 (show 0 < 2 * M.τ by positivity)
        rwa [add_mul, div_mul_cancel₀ _ (by positivity), one_mul] at this
      have b1 : (R : ℝ) ^ 2 ≤ 2 * R * j * M.τ := by nlinarith
      have b2 : 2 * R * j * M.τ ≤ 2 * (R : ℝ) ^ 2 := by nlinarith
      have b3 : ∃ i : ℕ, 2 * R * j * M.τ / M.τ = 2 * (R : ℝ) * i := ⟨j, by field_simp⟩
      exact ⟨2 * R * j * M.τ, ⟨hev, r1, r2, ⟨b1, b2⟩, b3⟩, hH _ b1 b2 b3⟩
    · obtain ⟨R, a, b, c⟩ := exists_R (F := F) (d := d) (by rw [div_le_iff₀ t0] at x3; linarith)
      exact ⟨R, ⟨a, b, c⟩, fun hh => absurd ((le_max_right _ _).trans_lt hh) hl⟩

/-- **Step 1** of J.3 from Theorem C.11 -/
theorem step1_of (hM : M.Ok) {t : Thr} {s₀ L0 : ℝ} (h4 : D4all M F T s₀) (hT : ∀ q : Par, q.Ok F T → q.Ok F t)
    (hc : ∀ q : Par, ∀ ε D μ m, L0 ≤ D → InI M F q D μ → Sub M ε μ m → FHGR.SPr rk M F { q with ε := ε } t s₀ μ m D →
      FH.PotOkM q.ε₀ (Pref M F { q with ε := ε } μ D) ∧ ∀ s, 3 / 2 * q.Df ≤ s → s ≤ (1 - F.X.cgap) * D →
        TailLe (Pref M F { q with ε := ε } μ D) (Pref M F { q with ε := ε } μ s) s (1 / 100))
    {s : J.Sq} (hs : J.Cand _ _ _ I s) : J.NoFail (As rk M F q).Pre s := by
  intro hn
  obtain ⟨k, k1, k2⟩ := ((hs.D_tend.eventually_ge_atTop L0).and (hs.D_tend.eventually_ge_atTop 1)).exists
  refine hn k fun μ m hμ hm => ?_
  have g := hF.x.gap.1
  obtain ⟨a, b⟩ := hc _ _ _ μ m k1 hμ hm ⟨hT _ (cand_ok hs k), inp_of_upTo hF hM h4 (cand_ok hs k) (hs.sprior _ _ _ k) (by nlinarith [hF.x.gap.1, show (Kof hF CK).cgap = F.X.cgap from rfl]) k2 hμ hm⟩
  exact ⟨potOk_iff.2 a, b⟩

/-- the member of a sequence of G.9 at `(n_k, ε_k, D_k)` -/
def mem (q : ℕ → Par) (L : ℕ → ℝ) (s : J.Sq) (μ m : ℕ → ℝ) (k : ℕ) : FHGR.Mem := ⟨(s k).2.2, Par.at (q (s k).1) (s k).2.1, L (s k).1, μ k, m k⟩
variable (M F q) in
/-- concrete `G17` of `J.SeqSt`: eventually (G35) at `D_k` for all slopes of `I_{D_k}` -/
def G17s (s : J.Sq) : Prop := ∀ᶠ k in atTop, ∀ μ m, InI M F (q (s k).1) (s k).2.2 μ → Sub M (s k).2.1 μ m → U17 M F (Par.at (q (s k).1) (s k).2.1) μ m (s k).2.2
variable (M F q) in
/-- concrete `G20`: for all slopes along `s`, every subsequence, and every density (G36) of it: the same `q` that D.17 and D.19 use -/
def G20s (s : J.Sq) : Prop := ∀ μ m : ℕ → ℝ, (∀ k, InI M F (q (s k).1) (s k).2.2 (μ k) ∧ Sub M (s k).2.1 (μ k) (m k)) → ∀ φ : ℕ → ℕ, StrictMono φ → ∀ qj qq,
  FHGR.QLim M F (mem q (fun _ => 0) s μ m ∘ φ) qj qq → U20 M F (mem q (fun _ => 0) s μ m ∘ φ) qq

/-- **Step 6**, Theorem G.17 -/
theorem step6a_of (hM : M.Ok) {t1 t : Thr} {e2s s₀ d1 Cper : ℝ} (h4 : D4all M F T s₀) (hT : ∀ q : Par, q.Ok F T → q.Ok F t) (hT1 : ∀ q : Par, q.Ok F T → q.Ok F t1)
    (e2 : ∀ q D, SPr1 rk M F q t s₀ D → ∀ d J : ℕ, d1 ≤ d → (d : ℝ) ≤ D → TorOk F d J → ∀ μ m, InI M F q d μ → Sub M q.ε μ m → ∃ e2 ≤ e2s, FHGR.Eps2 M F q μ d J e2)
    (hC : 8 * Cper ≤ F.X.C₁) (h17 : 8 * Cper ≤ F.X.C₁ → ∃ e, 0 < e ∧ e ≤ 1 / 20 ∧ ∃ D0, ∀ q : Par, ∀ L₁ μ m D, D0 ≤ D → SPr1 rk M F q t1 s₀ D → InI M F q D μ → Sub M q.ε μ m →
      (∀ d : ℕ, Even d → (1 - 4 * e) * D ≤ d → (d : ℝ) ≤ (1 - e) * D → FHGR.Hyp14 M F q h e2s L₁ μ d d) → U17 M F q μ m D)
    {s : J.Sq} (hs : J.Cand _ _ _ I s) : G17s M F q s := by
  obtain ⟨d0, h14⟩ := hyp14_of (I := I) hM h4 hT e2
  obtain ⟨e, e0, e1, D0, h17⟩ := h17 hC
  filter_upwards [hs.D_tend.eventually_ge_atTop D0, hs.D_tend.eventually_ge_atTop (2 * d0), hs.D_tend.eventually_ge_atTop 1] with k k1 k2 k3 μ m hμ hm
  refine h17 _ (L1k I (s k).1) μ m _ k1 (cand_spr h4 hT1 hs k) hμ hm fun d hev a b => ?_
  exact h14 s hs k d d (by nlinarith) (by nlinarith) ⟨hev, hev, le_rfl, by have := mul_le_mul_of_nonneg_right hF.cp (Nat.cast_nonneg (α := ℝ) d); linarith⟩ μ m hμ hm

/-- **Step 6**, Theorem G.20 -/
theorem step6b_of (hM : M.Ok) {t1 t : Thr} {e2s s₀ d1 : ℝ} (h4 : D4all M F T s₀) (hT : ∀ q : Par, q.Ok F T → q.Ok F t) (hT1 : ∀ q : Par, q.Ok F T → q.Ok F t1)
    (e2 : ∀ q D, SPr1 rk M F q t s₀ D → ∀ d J : ℕ, d1 ≤ d → (d : ℝ) ≤ D → TorOk F d J → ∀ μ m, InI M F q d μ → Sub M q.ε μ m → ∃ e2 ≤ e2s, FHGR.Eps2 M F q μ d J e2)
    (h20 : ∀ c, Seq1 rk M F t1 h e2s s₀ c → ∀ qj qq, FHGR.QLim M F c qj qq → U20 M F c qq)
    {s : J.Sq} (hs : J.Cand _ _ _ I s) : G20s M F q s := by
  obtain ⟨d0, h14⟩ := hyp14_of (I := I) hM h4 hT e2
  intro μ m hμ φ hφ qj qq hq
  have g := hF.x.gap.1
  have S : Seq1 rk M F t1 h e2s s₀ (mem q (L1k I) s μ m ∘ φ) := by
    refine ⟨hs.D_tend.comp hφ.tendsto_atTop, fun n => cand_spr h4 hT1 hs (φ n), fun n => hμ (φ n), fun f f0 _ => ?_⟩
    have l := hs.D_tend.comp hφ.tendsto_atTop
    filter_upwards [l.eventually_ge_atTop (d0 / f), l.eventually_ge_atTop 0] with n n1 n2 d J hJ a b
    change d0 / f ≤ (s (φ n)).2.2 at n1
    change 0 ≤ (s (φ n)).2.2 at n2
    change f * (s (φ n)).2.2 ≤ d at a
    change (d : ℝ) ≤ (1 - F.X.cgap) * (s (φ n)).2.2 at b
    rw [div_le_iff₀ f0] at n1
    exact h14 s hs (φ n) d J (by linarith) (by nlinarith) hJ (μ (φ n)) (m (φ n)) (hμ _).1 (hμ _).2
  intro ρ hρ z et het
  exact h20 _ S qj qq hq ρ hρ z et het
end

theorem _root_.FHG.Par.Ok.assoc {F : Fix3} {q : Par} {t1 t2 t3 : Thr} (o : q.Ok F ((t1.sup t2).sup t3)) : q.Ok F (t1.sup (t2.sup t3)) := by
  have a := o.left.left; have b := o.left.right; have c := o.right
  exact ⟨⟨max_le a.Df.1 (max_le b.Df.1 c.Df.1), a.Df.2⟩, a.Λ, a.r, a.e0, ⟨a.R.1, max_le a.R.2 (max_le b.R.2 c.R.2)⟩, a.e.1, a.e.2.1, a.e.2.2.1,
    le_min a.e.2.2.2 (le_min b.e.2.2.2 c.e.2.2.2)⟩

/-- **The part of J.1–J.3 that rests on Parts C, F.19, G, H, with concrete statements.** Order: `h` (Part H), `C_per, ε₂^*`; then items 1–3 with
`8 C_per ≤ C₁`; one threshold `t`; any sequence of items 4 with `D_f → ∞`. The remaining fields of `SideInputs` (steps 3, 4, 7, 8) are those of
Parts D, E, F at the side `D`; `d17, d19, d20` are free here. -/
theorem J_from {rk : FHG.RankRule} {M : Model} (hM : M.Ok) (f19 : FHGR.F_19 rk M) (g9 : FHGR.G_9 rk M) (g10 : FHGR.G_10L rk M) (c11 : FHGR.C11at rk M)
    (c11t : C11tail rk M) (e2 : Eps2N rk M) {h : HC} (pH : PartHat rk M h) {Cper e2s : ℝ} (he2 : 0 < e2s) (g17 : G_17c rk M h Cper e2s) (g20 : G_20c rk M h e2s)
    {F : Fix3} (hF : F.Ok) (hτ : F.X.P₀.τ = M.τ) (hC : 8 * Cper ≤ F.X.C₁) {s₀ : ℝ} (h4 : ∃ t, D4all M F t s₀) :
    ∃ (C9 : ℝ) (CK : ℝ) (t : Thr), ∀ t' : Thr, ∀ q : ℕ → Par, ∀ (hb : ∀ n, Base F (t.sup t') (q n)) (hD : Tendsto (fun n => (q n).Df) atTop atTop),
      ∃ (cF : ℕ → ℝ) (I : J.TorusInputs (Chof hF CK (t.sup t') q hb hD) (As rk M F q) (To rk M F h C9 q cF)), (∀ n, 0 < cF n) ∧
        ∀ s, J.Cand _ _ _ I s → J.NoFail (As rk M F q).Pre s ∧ G17s M F q s ∧ G20s M F q s := by
  obtain ⟨C9, CK, t0, H⟩ := torusInputs hM hF hτ h4 f19 g9 g10 c11 pH
  obtain ⟨t4, h4⟩ := h4
  obtain ⟨t1, L0, c11t⟩ := c11t F hF hτ s₀
  obtain ⟨t2, d1, e2⟩ := e2 e2s he2 F hF hτ s₀
  obtain ⟨t3, g17⟩ := g17 F hF hτ s₀
  obtain ⟨t5, g20⟩ := g20 F hF hτ s₀
  set t6 := t4.sup (t1.sup (t2.sup (t3.sup t5)))
  refine ⟨C9, CK, t0.sup t6, fun t' q hb hD => ?_⟩
  have hb' : ∀ n, Base F (t0.sup (t6.sup t')) (q n) := fun n => by
    obtain ⟨ε, o⟩ := hb n
    exact ⟨ε, o.assoc⟩
  obtain ⟨cF, h0, I⟩ := H (t6.sup t') q hb' hD
  have h4' : D4all M F ((t0.sup t6).sup t') s₀ := fun q hq => h4 q hq.left.right.left
  have I' : J.TorusInputs (Chof hF CK ((t0.sup t6).sup t') q hb hD) (As rk M F q) (To rk M F h C9 q cF) := by
    have e : Chof hF CK ((t0.sup t6).sup t') q hb hD = Chof hF CK (t0.sup (t6.sup t')) q hb' hD := by
      unfold Chof
      congr 1
      funext n
      unfold e0of Thr.sup
      simp only [min_assoc]
    rw [e]; exact I
  exact ⟨cF, I', h0, fun s hs => ⟨step1_of hM h4' (fun q hq => hq.left.right.right.left) c11t hs,
    step6a_of hM h4' (fun q hq => hq.left.right.right.right.left) (fun q hq => hq.left.right.right.right.right.left) e2 hC g17 hs,
    step6b_of hM h4' (fun q hq => hq.left.right.right.right.left) (fun q hq => hq.left.right.right.right.right.right) e2 g20 hs⟩⟩
end FH.T
#print axioms FH.T.hyp14_of
#print axioms FH.T.J_from
