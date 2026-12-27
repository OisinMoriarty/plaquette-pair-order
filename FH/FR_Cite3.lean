/-
FH.FR_Cite3: Theorem F.22 (l. 3880) of the working text.md assembled from its citations. Named hypotheses, at every allowed `Y`: `MeasOk`, Lemma B.8, Lemma B.3
(`Need_WF`, `Need_CapsNear`), Theorem B.13 (`Need_B_13`, Range I), F.1, F.6, F.12, F.17 (first claim), and `Core_F22` = Steps 1–5 of Ranges III, IV.
Range II is proved. No axioms, no `sorry`.
-/
import FH.FR_Cite2
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {rk : RankRule} {X : Fixd}

open Classical in
/-- test 5 fails on a regular side (trace sum at least one) -/
def bad5 (rk : RankRule) (c : Case) (h : MHist) (Q' : Box) : ℝ≥0∞ := if 1 ≤ trR rk c 1 h Q' then 1 else 0

/-- failure of F at `D`: the data of `AssertFv`, as a witness record (its `B` is not used) -/
structure Fails (rk : RankRule) (X : Fixd) (c : Case) (w : Wit) (e : Flag) : Prop where
  cube : w.Q.IsCube ∧ w.Q.s = c.D
  fld : B10 c.P c.D c.H w.b
  adm : w.adm = true ∧ Admitted c.P c.H w.Q w.wall ∧ w.wall.caps.Perm (capsOf rk w.Q w.G)
  ext : w.ext.fits w.Q w.wall
  graph : GraphOk w.Q w.G ∧ CapBase w.G
  ch : ∀ i, c.Λ - c.D ^ (-c.P.δ) ≤ (w.G.edge i).charge
  flags : FlagsOk c.P c.r₀ c.D w.Q w.Fl
  extra : ExtraOkv c w.Q (X.d * c.D) e
  ev : ∀ fl, w.ev fl = e.prob rk c.P c.H (w.h fl)
  big : er (Real.exp (-(c.D ^ (-c.P.δ) * c.T))) * Zo c.P c.g w.b c.Φ w.ext w.Q w.wall < w.mass rk c fun _ => 1

theorem fails_of_not {c : Case} (h : ¬ AssertFv rk X c.P c.Λ c.r₀ c.Φ c.D) : ∃ (H Ha : ℝ≥0∞) (w : Wit) (e : Flag), H ≠ 0 ∧ B9 c.P c.D H Ha ∧
    Fails rk X { c with H := H, Hact := Ha } w e := by
  unfold AssertFv at h
  push_neg at h
  obtain ⟨Q, H, Hact, b, lam, ext, G, Fl, e, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩ := h
  refine ⟨H, Hact, ⟨Q, lam, ext, G, Fl, b, fun fl => e.prob rk c.P H ⟨Q, lam, G, fl, false⟩, 0, true⟩, e, a3, a4, ⟨a1, a2⟩, a5, ⟨rfl, a6, a7⟩, a8, ⟨a9, a10⟩, a11, a12,
    ⟨a13, a14, a15, a16, a17⟩, fun _ => rfl, ?_⟩
  unfold Wit.mass
  simp only [mul_one]
  exact a18

/-- Lemma B.3(1): an end is within `4` of the location of its edge, so the caps of a graph lie near their face -/
def Need_CapsNear (rk : RankRule) (X : Fixd) : Prop := ∀ (c : Case) (w : Wit) (e : Flag), Fails rk X c w e → CapsNear w.Q w.wall
/-- Range I: Theorem B.13 (its range is `H ≤ r^{ξ₁}`, `r ≥ D/(2K²)`) -/
def Need_B_13 (rk : RankRule) (X : Fixd) : Prop := ∃ Df0, ∀ c, Sqv rk X Df0 c → (∀ n, ¬ Range (c n)) → ∀ᶠ n in atTop, ∀ w e, ¬ Fails rk X (c n) w e
/-- CORE (Steps 1–5 of Range III and Range IV): along failures with `λ_D → ℓ ≠ 0`, with D.17, D.19, D.20 at `D` and one density with (E1), a placement of
the extra test fails test 5 with probability at most `1/4` for large `D` (the text gets `1/8 + o(1)`). It uses F.9–F.11, F.21, (F28) and Part E; nothing
of this is proved here. -/
def Core_F22 (rk : RankRule) (X : Fixd) (cq Cq : ℝ) : Prop := ∃ Df0, ∀ (c c0 : ℕ → Case) (w : ℕ → Wit) (e : ℕ → Flag) (q : (Fin 3 → ℝ) → ℝ) (ℓ : ℝ≥0∞), ℓ ≠ 0 →
  Sqv rk X Df0 c → LargeH c → Tendsto (fun n => (c n).lam) atTop (𝓝 ℓ) → ((∀ n, (c n).H = ⊤) ∨ ∀ n, (c n).H ≠ ⊤) →
  IsDensity c0 q → (∀ n, ∃ H Ha, c n = { c0 n with H := H, Hact := Ha }) → QOk q cq Cq → Need_D_17 c q → Need_D_19 c q → Need_D_20 c →
  (∀ n, Fails rk X (c n) (w n) (e n)) → ∀ᶠ n in atTop, (w n).EC rk (c n) (e n).cnd (bad5 rk (c n)) ≤ er (1 / 4)

theorem bad5_JM (hm : MeasOk rk) (c : Case) : JM (bad5 rk c) := fun Q lam G k ev ph x =>
  Measurable.ite (measurableSet_le measurable_const (hm.tr c 1 Q lam G k ev ph x)) measurable_const measurable_const

/-- an extra test at depth `dD` is a candidate of F.17 with `c₀ = d/4`, `κ₀ = 1/8` -/
theorem extra_cnd (hX : FixOk X) {c : Case} {Q : Box} {e : Flag} (hK : c.P.K = X.P₀.K) (hD : 4000 / X.d ≤ c.D) (he : ExtraOkv c Q (X.d * c.D) e) :
    e.cnd.Ok c.P c.D (X.d / 4) (1 / 8) Q ∧ 0 < e.r ∧ c.D / (2 * (X.P₀.K : ℝ) ^ 2) ≤ e.r := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := he
  rw [hK] at a4 a5
  have hd := hX.dd.1
  have hK256 : (256 : ℝ) ≤ X.P₀.K := by exact_mod_cast hX.kk.2.1
  have hKd : 8 ≤ X.P₀.K * X.d := (div_le_iff₀ hd).1 hX.kk.2.2
  have hdD : 4000 ≤ X.d * c.D := by rwa [div_le_iff₀ hd, mul_comm] at hD
  have h0 : 0 < c.D := by by_contra hh; nlinarith [not_lt.1 hh]
  have hK0 : (0 : ℝ) < X.P₀.K := by linarith
  have hr0 : 0 < e.r := by
    by_contra hh
    have : 2 * (X.P₀.K : ℝ) ^ 2 * e.r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hh)
    linarith
  have hrd : 8 * e.r ≤ X.d * c.D := by
    calc _ ≤ X.P₀.K * X.d * e.r := by gcongr
      _ = X.d * (X.P₀.K * e.r) := by ring
      _ ≤ _ := by gcongr
  have hr1 : c.D / (2 * (X.P₀.K : ℝ) ^ 2) ≤ e.r := by rw [div_le_iff₀ (by positivity)]; linarith
  have hsd : ∀ u ∈ e.cnd.sides, 0 < u ∧ u ≤ 2 * e.r := by
    intro u hu
    unfold Cnd.sides at hu; split at hu
    · exact ⟨lt_of_lt_of_le hr0 hu.1, hu.2⟩
    · have : u = e.r := hu
      rw [this]; exact ⟨hr0, by linarith⟩
  refine ⟨⟨by rw [hK]; exact hr1, fun u hu => ?_, a1, le_rfl, le_rfl, fun u hu ph v _ hv y hy z hz => a2 ?_⟩, hr0, hr1⟩
  · have := (hsd u hu).2; nlinarith
  · obtain ⟨hu, huD⟩ := hsd u hu
    obtain ⟨z1, z2, z3⟩ := hz
    obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hy
    obtain ⟨⟨v1, v2⟩, ⟨v3, v4⟩, v5, v6⟩ := hv
    have r1 := abs_le.1 (rndR_near ph.o.1 ph.up1 (e.x.1 + 1 / 2 + v.1 - Lof u / 2))
    have r2 := abs_le.1 (rndR_near ph.o.2 ph.up2 (e.x.2.1 + 1 / 2 + v.2.1 - Lof u / 2))
    have rL := abs_le.1 (Lof_near hu.le)
    simp only [cand, Box.t1, if_pos hu, Flag.cnd] at y1 y2 y3 y4 y5 y6 v1 v2 v3 v4 v5 v6
    rw [abs_le] at z1 z2 z3
    refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

set_option maxHeartbeats 1000000 in
/-- The contradiction that ends every range: F.18, F.17 (first claim) and a failure probability of test 5 at most `1/4`. -/
theorem contra_core (hX : FixOk X) (hm : MeasOk rk) (h8 : Need_B_8 rk X) (hwf : Need_WF rk) (h17 : F_17av rk X) (Cb CA : ℝ) :
    ∃ Df0, ∀ cρ, 0 < cρ → ∀ ℓ md c w gg, WSqv rk X Df0 Cb CA cρ ℓ md c w gg → ∀ e : ℕ → Flag, (∀ n, ExtraOkv (c n) (w n).Q (X.d * (c n).D) (e n)) →
      (∀ n fl, (w n).ev fl = (e n).prob rk (c n).P (c n).H ((w n).h fl)) → (∀ᶠ n in atTop, (w n).EC rk (c n) (e n).cnd (bad5 rk (c n)) ≤ er (1 / 4)) → False := by
  classical
  obtain ⟨Λ₀, hmass⟩ := mass_ok hX h8
  obtain ⟨Da, ha⟩ := h17 Cb CA (X.d / 4) (1 / 8) (by have := hX.dd.1; positivity) (by norm_num)
  obtain ⟨Db, h18⟩ := F_18_cite hX h8 Cb CA
  refine ⟨max (max 1 Λ₀) (max Da Db), fun cρ hcρ ℓ md c w gg hw e he hev h5 => ?_⟩
  have low : ∀ {D' : ℝ}, D' ≤ max (max 1 Λ₀) (max Da Db) → WSqv rk X D' Cb CA cρ ℓ md c w gg := fun h =>
    ⟨⟨hw.sq.old, fun n => ⟨(hw.sq.pri n).old, (hw.sq.pri n).F, h.trans (hw.sq.pri n).df⟩⟩, hw.rng, hw.ok, hw.capb, hw.evm, hw.lim, hw.gauge, hw.small⟩
  have hq := hw.sq.old
  have f18 := h18 cρ hcρ ℓ md c w gg (low ((le_max_right _ _).trans (le_max_right _ _))) e he hev (1 / 100) (by norm_num)
  obtain ⟨n, ⟨hM0, hMT⟩, ha, h2, h5, hD4, hDK⟩ := ((hmass _ _ _ _ _ _ _ _ (low (le_max_left _ _))).and
    ((ha cρ hcρ ℓ md c w gg (low ((le_max_left _ _).trans (le_max_right _ _))) (1 / 100) (by norm_num)).and (f18.and (h5.and
      ((hq.top.eventually_ge_atTop (4000 / X.d)).and (hq.top.eventually_ge_atTop (2 * (2 * (X.P₀.K : ℝ) ^ 2)))))))).exists
  have hKn : (c n).P.K = X.P₀.K := (hq.pri n).same.2.2.2.2.2.2.2.2.2
  have hK : (0 : ℝ) < X.P₀.K := by have := hX.kk.2.1; exact_mod_cast (by omega : 0 < X.P₀.K)
  obtain ⟨hr, hr0, hr1⟩ := extra_cnd hX hKn hD4 (he n)
  obtain ⟨hx1, hx2⟩ := ha _ hr
  have hΦ := (hq.pri n).c11
  have hrr : 2 ≤ (e n).r := by refine le_trans ?_ hr1; rw [le_div_iff₀ (by positivity)]; exact hDK
  have hside : ∀ u ∈ (e n).cnd.sides, 2 ≤ u := by
    intro u hu; unfold Cnd.sides at hu; split at hu
    · exact hrr.trans hu.1
    · rw [Set.mem_singleton_iff.1 hu]; exact hrr
  set r := (e n).cnd
  set adm : MHist → Box → ℝ≥0∞ := fun h Q' => if Admitted (c n).P (c n).H Q' (candRec rk h Q') then 1 else 0 with hadm
  set bad : MHist → Box → ℝ≥0∞ := fun h Q' => if ¬ Excl Q' ∧ ¬ PassNo5 (c n).P (c n).H Q' (candRec rk h Q') then 1 else 0 with hbad
  set ex : MHist → Box → ℝ≥0∞ := fun _ Q' => if Excl Q' then 1 else 0 with hex
  have hlaw : ∑' ph, r.law ph = 1 := hr.2.2.1
  have hκ : 0 < r.κ := lt_of_lt_of_le (by norm_num) hr.2.2.2.1
  have key : (1 : ℝ≥0∞) ≤ (w n).EC rk (c n) r (fun h Q' => adm h Q' + (bad h Q' + (bad5 rk (c n) h Q' + ex h Q'))) := by
    have e1 : (w n).E rk (c n) (fun _ => r.avg fun _ => 1) = 1 := by
      rw [avg_const r hr0 hκ hlaw]; exact E_const _ _ hM0 hMT ENNReal.one_ne_top
    rw [← e1]
    unfold Wit.EC Wit.E
    refine ENNReal.div_le_div_right (mass_mono' _ _ fun fl hfl => avg_mono' r fun ph u hu v => ?_) _
    by_cases a1 : Excl (cand ph r.x u v)
    · simp only [hex, if_pos a1]; exact le_add_left (le_add_left (le_add_left le_rfl))
    by_cases a2 : PassNo5 (c n).P (c n).H (cand ph r.x u v) (candRec rk ((w n).h fl) (cand ph r.x u v))
    · by_cases a3 : Admitted (c n).P (c n).H (cand ph r.x u v) (candRec rk ((w n).h fl) (cand ph r.x u v))
      · simp only [hadm, if_pos a3]; exact le_self_add
      · have hwf' := hwf (c n) (w n) Cb (hw.ok n) (hw.capb n) fl hfl ph r.x u v (hside u hu) a2
        have := trace_of_fail (c n) _ _ (show (0 : ℝ) ≤ u by linarith [hside u hu]) hwf' a2 a3
        refine le_add_left (le_add_left (le_add_right ?_))
        unfold bad5; rw [if_pos this]
    · simp only [hbad, if_pos (And.intro a1 a2)]; exact le_add_left le_self_add
  have hevm := hw.evm n
  rw [EC_add hm _ _ hΦ hevm r (hm.adm _ _), EC_add hm _ _ hΦ hevm r (hm.no5 _ _), EC_add hm _ _ hΦ hevm r (bad5_JM hm _)] at key
  have hexE : (w n).EC rk (c n) r ex ≤ er (1 / 20) := by
    have h20 : er (1 / 20) = 1 / 20 := by
      have := er_frac 20 (by norm_num); push_cast at this; exact this
    have : (w n).EC rk (c n) r ex = r.avg fun Q' => if Excl Q' then 1 else 0 := by
      unfold Wit.EC; exact E_const _ _ hM0 hMT (ne_top_of_lt hx1)
    rw [this, h20]; exact hx1.le
  have h4 : (w n).EC rk (c n) r adm ≤ er (1 / 2) + er (1 / 100) := by
    refine le_trans ?_ (add_le_add le_rfl h2)
    have hc : (w n).E rk (c n) (fun _ => er (1 / 2)) = er (1 / 2) := E_const _ _ hM0 hMT ENNReal.ofReal_ne_top
    nth_rewrite 1 [← hc]
    rw [← E_add hm _ _ hΦ hevm (fun _ _ => measurable_const)]
    refine E_mono _ _ fun fl => ?_
    show (e n).padm rk (c n).P (c n).H ((w n).h fl) ≤ _
    have he2 : er (1 / 2) = 1 / 2 := by have := er_frac 2 (by norm_num); push_cast at this; exact this
    by_cases hp : 1 / 2 ≤ (e n).padm rk (c n).P (c n).H ((w n).h fl)
    · rw [if_pos hp]
      refine le_trans ?_ le_add_self
      have : r.avg (fun Q' => if Admitted (c n).P (c n).H Q' (candRec rk ((w n).h fl) Q') then 1 else 0) ≤ r.avg fun _ => 1 :=
        avg_mono _ fun Q' => by split <;> simp
      rw [avg_const _ hr0 hκ hlaw] at this
      exact this
    · rw [if_neg hp, add_zero, he2]; exact (not_le.1 hp).le
  have h6 := key.trans (add_le_add h4 (add_le_add hx2 (add_le_add h5 hexE)))
  rw [← er_add (by norm_num) (by norm_num), ← er_add (by norm_num) (by norm_num), ← er_add (by norm_num) (by norm_num), ← er_add (by norm_num) (by norm_num),
    ENNReal.one_le_ofReal] at h6
  norm_num at h6

/-! ## The witness of a failure: (F32) and F.6 -/
def Wit.withB (w : Wit) (B : ℝ) : Wit := { w with B := B }

/-- "A failure at `D` is, by F.1 and F.6, an admitted witness": loss `C₁T` of F.1, `C₆D^{-δ/2}T` of F.6, `D^{-δ}T` of the failure. -/
theorem fail_ok (hX : FixOk X) {c : Case} {w : Wit} {e : Flag} {C1 C6 : ℝ} (hs : SPrior rk X c) (hD : 1 ≤ c.D) (hf : Fails rk X c w e)
    (hcn : CapsNear w.Q w.wall) (h1 : LowerCase c C1)
    (h6 : ∀ Q lam ext b, Q.IsCube → Q.s = c.D → Adm c.P c.H Q lam → ext.fits Q lam → B10 c.P c.D c.H b →
      logZ (Zo c.P c.g 0 c.Φ ext Q lam) - ((C6 * c.D ^ (-c.P.δ / 2) * c.T : ℝ) : EReal) ≤ logZ (Zo c.P c.g b c.Φ ext Q lam)) :
    (w.withB ((C1 + c.D ^ (-c.P.δ) + C6 * c.D ^ (-c.P.δ / 2)) * c.T)).Ok rk c 1 := by
  have h0 : 0 < c.D := by linarith
  have ha := amp_pos c.P c.H h0
  have hδ : 0 ≤ c.P.δ := by rw [same_δ hs.same]; unfold Params.δ; linarith [hX.g11.1]
  have hDδ : c.D ^ (-c.P.δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD (by linarith)
  have hAd : Adm c.P c.H w.Q w.wall := ⟨hf.adm.2.1, hcn⟩
  refine ⟨hf.cube, ?_, hf.graph.1, hf.ch, hf.flags, hf.ext, fun fl => ?_, ?_, ?_⟩
  · refine (hf.fld.trans (min_le_right _ _)).trans ?_
    exact mul_le_mul_of_nonneg_right hDδ ha.le
  · show w.ev fl ≤ 1
    rw [hf.ev fl]
    unfold Flag.prob
    have hp : ∀ m : ℕ, (1 - e.padm rk c.P c.H (w.h fl)) ^ m ≤ 1 := fun m => pow_le_one' tsub_le_self m
    cases e.mode <;> simp only
    · split <;> simp
    · exact hp _
    · split
      · exact le_rfl
      · exact hp _
  · show (if w.adm = true then _ else _)
    rw [if_pos hf.adm.1]; exact hf.adm.2
  · show ((c.P.p * w.Q.vol - (C1 + c.D ^ (-c.P.δ) + C6 * c.D ^ (-c.P.δ / 2)) * c.T : ℝ) : EReal) ≤ logZ (w.mass rk c fun _ => 1) +
      (if w.adm = true then (Hm c.Hact w.m : EReal) else 0)
    rw [if_pos hf.adm.1]
    have hb := hf.big
    have k1 := h1 w.Q w.wall w.ext hf.cube.1 hf.cube.2 hAd hf.ext
    have k6 := h6 w.Q w.wall w.ext w.b hf.cube.1 hf.cube.2 hAd hf.ext hf.fld
    change _ ≤ _ + ((Hm c.Hact w.m : ℝ≥0∞) : EReal) at k1
    generalize Zo c.P c.g w.b c.Φ w.ext w.Q w.wall = Zb at hb k6
    generalize Zo c.P c.g 0 c.Φ w.ext w.Q w.wall = Z0 at k1 k6
    generalize Hm c.Hact w.m = h at k1 ⊢
    generalize w.mass rk c (fun _ => 1) = M at hb ⊢
    have hM0 : M ≠ 0 := (lt_of_le_of_lt (zero_le _) hb).ne'
    have hbot : logZ M ≠ ⊥ := by unfold logZ; rw [if_neg hM0]; split <;> simp
    by_cases hh : h = ⊤
    · rw [hh, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot hbot]; exact le_top
    by_cases hMT : M = ⊤
    · have : logZ M = ⊤ := by unfold logZ; rw [if_neg hM0, if_pos hMT]
      rw [this, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot h)]; exact le_top
    have ht : (h : EReal) = ((h.toReal : ℝ) : EReal) := by rw [EReal.coe_ennreal_toReal hh]
    rw [ht] at k1 ⊢
    have hZb : Zb ≠ ⊤ := by
      intro h; rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'] at hb; exact not_top_lt hb
    have k2 : ((c.P.p * w.Q.vol - C1 * c.T - h.toReal : ℝ) : EReal) ≤ logZ Z0 := by
      rw [EReal.coe_sub]; exact EReal.sub_le_of_le_add k1
    have k3 : lower (c.P.p * w.Q.vol - C1 * c.T - h.toReal - C6 * c.D ^ (-c.P.δ / 2) * c.T) Zb := by
      unfold lower; rw [EReal.coe_sub]; exact (EReal.sub_le_sub k2 le_rfl).trans k6
    have k4 := lower_exp k3 hZb
    have k5 := (mul_le_mul_left' k4 (er (Real.exp (-(c.D ^ (-c.P.δ) * c.T))))).trans hb.le
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_toReal hMT] at k5
    have k7 := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 k5
    have k8 := (Real.le_log_iff_exp_le (ENNReal.toReal_pos hM0 hMT)).2 k7
    unfold logZ; rw [if_neg hM0, if_neg hMT, ← EReal.coe_add]
    exact_mod_cast (by linarith)

/-- the bound for `A` of that witness -/
theorem fail_A (hX : FixOk X) {c : Case} {w : Wit} {e : Flag} {C1 C6 κ g : ℝ} (hs : SPrior rk X c) (hD : 1 ≤ c.D) (hf : Fails rk X c w e)
    (hC1 : 0 ≤ C1) (hC6 : 0 ≤ C6) (h1 : c.D ^ (-c.P.δ) ≤ κ) (hκ : κ ≤ 1) (h2 : C6 * c.D ^ (-c.P.δ / 2) ≤ κ) (h3 : c.D ^ (2 + c.P.σ) ≤ κ * c.T) :
    (w.withB ((C1 + c.D ^ (-c.P.δ) + C6 * c.D ^ (-c.P.δ / 2)) * c.T)).A c g ≤ (C1 + 4 * κ) * c.T + g := by
  have h0 : 0 < c.D := by linarith
  have ha := amp_pos c.P c.H h0
  have hT : 0 ≤ c.T := T_nn h0.le
  have hδ0 : 0 ≤ c.D ^ (-c.P.δ) := Real.rpow_nonneg h0.le _
  have hδ1 : 0 ≤ c.D ^ (-c.P.δ / 2) := Real.rpow_nonneg h0.le _
  have hb : n3 w.b ≤ c.D ^ (-c.P.δ) * c.a := hf.fld.trans (min_le_right _ _)
  have hb0 : 0 ≤ n3 w.b := by unfold n3; positivity
  have hb2 : n3 w.b ^ 2 * c.D ^ 3 ≤ κ * c.T := by
    have e1 : (c.D ^ (-c.P.δ)) ^ 2 ≤ κ := by nlinarith
    calc _ ≤ (c.D ^ (-c.P.δ) * c.a) ^ 2 * c.D ^ 3 := by gcongr
      _ = (c.D ^ (-c.P.δ)) ^ 2 * c.T := by unfold Case.T TT Case.a; ring
      _ ≤ _ := by gcongr
  unfold Wit.A
  show max ((C1 + c.D ^ (-c.P.δ) + C6 * c.D ^ (-c.P.δ / 2)) * c.T) 0 + n3 w.b ^ 2 * c.D ^ 3 + c.D ^ (2 + c.P.σ) + g ≤ _
  rw [max_eq_left (by positivity)]
  nlinarith

/-! ## Rates -/
theorem ev_rates (hX : FixOk X) {c : ℕ → Case} (hq : Sq rk X c) (C6 : ℝ) {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ n in atTop, 256 ≤ (c n).D ∧ (c n).D ^ (-(c n).P.δ) ≤ κ ∧
    C6 * (c n).D ^ (-(c n).P.δ / 2) ≤ κ ∧ (c n).D ^ (2 + (c n).P.σ) ≤ κ * (c n).T ∧ (c n).D ^ (2 + 2 * (c n).P.σ) ≤ κ * (c n).T := by
  have hs := hX.g11
  have hδ : 0 < X.P₀.δ := by unfold Params.δ; linarith [hs.1]
  filter_upwards [hq.top.eventually_ge_atTop 256, hq.top.eventually ((tendsto_rpow_neg_atTop hδ).eventually_le_const hκ),
    hq.top.eventually (small_pow (show -X.P₀.δ / 2 < 0 by linarith) C6 hκ), hq.top.eventually (small_pow (show 2 + X.P₀.σ < 3 - 2 * X.P₀.γ by linarith) 1 hκ),
    hq.top.eventually (small_pow (show 2 + 2 * X.P₀.σ < 3 - 2 * X.P₀.γ by linarith) 1 hκ)] with n hD h1 h2 h3 h4
  have hP := (hq.pri n).same
  have h0 : 0 < (c n).D := by linarith
  obtain ⟨t1, t2⟩ := TT_mono_top (c n).P (by rw [hP.2.2.2.2.2.1]; exact hX.g12.1) (c n).H h0
  rw [hP.2.1] at t2
  rw [Real.rpow_zero, mul_one] at h2
  rw [one_mul] at h3 h4
  have hT : κ * (c n).D ^ (3 - 2 * X.P₀.γ) ≤ κ * (c n).T := by rw [← t2]; exact mul_le_mul_of_nonneg_left t1 hκ.le
  rw [same_δ hP, hP.2.2.1]
  exact ⟨hD, h1, h2, h3.trans hT, h4.trans hT⟩

/-- `λ_D → 0`: `H_act|m| = o(T)` for all admitted walls: F.2 on regular sides, the last claim of F.1 in the band -/
theorem Hm_small (hX : FixOk X) {c : ℕ → Case} (hq : Sq rk X c) (hr : LargeH c) (hl : Tendsto (fun n => (c n).lam) atTop (𝓝 0)) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n in atTop, ∀ Q lam, Q.IsCube → Q.s = (c n).D → Adm (c n).P (c n).H Q lam → Hm (c n).Hact (netCount Q lam) ≤ er (κ * (c n).T) := by
  obtain ⟨C, hC, h2⟩ := F_2_proved hX
  refine ev_of_sub fun s hs hf => ?_
  rcases dich fun n => Screened (c (s n)).P (c (s n)).H (c (s n)).D with ⟨t, ht, h'⟩ | ⟨t, ht, h'⟩
  · obtain ⟨n, hn⟩ := (F_1c_proved hX _ (hq.sub (hs.comp ht)) (fun n => hr _) h' κ hκ).exists
    exact hf _ hn
  · have hq' := hq.sub (hs.comp ht)
    have hl' := hl.comp (hs.comp ht).tendsto_atTop
    obtain ⟨n, h1, h3, h4⟩ := ((hl'.eventually_lt_const (show (0 : ℝ≥0∞) < er (κ / 6) by simpa using hκ)).and
      ((hq'.top.eventually_ge_atTop 1).and (hq'.top.eventually_ge_atTop X.P₀.B))).exists
    apply hf (t n)
    intro Q lam hQ hQs had
    set c0 := c (s (t n))
    have hP := (hq.pri (s (t n))).same
    have hD : 1 ≤ c0.D := h3
    have h0 : 0 < c0.D := by linarith
    have ha := amp_pos c0.P c0.H h0
    have hm := (h2 c0.P c0.H Q lam hP (by rw [hQs]; exact hD) (by rw [hQs, hP.2.2.2.2.2.2.2.2.1]; exact h4) hQ (hq.pos _) had.1).2 (by rw [hQs]; exact h' n)
    rw [hQs] at hm
    have h1' : c0.Hact ≤ er (κ / 6) * er (c0.a * c0.D) := by
      have h5 : c0.Hact / er (c0.a * c0.D) ≤ er (κ / 6) := le_of_lt h1
      have hpos : 0 < c0.a * c0.D := mul_pos ha h0
      rwa [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top] at h5
    have hm' : (((netCount Q lam).natAbs : ℕ) : ℝ≥0∞) ≤ er (6 * c0.a * c0.D ^ 2) := by
      rw [← ENNReal.ofReal_natCast, Nat.cast_natAbs, Int.cast_abs]; exact ENNReal.ofReal_le_ofReal hm
    unfold Hm
    refine (mul_le_mul' h1' hm').trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by have : 0 < c0.a := ha; positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold Case.T TT Case.a
    exact le_of_eq (by ring)

set_option maxHeartbeats 1000000 in
/-- Range II of F.22, `λ = 0`, the band included: no hypotheses about fluxes of the parent wall, no Part E. -/
theorem F22_II (hX : FixOk X) (hm : MeasOk rk) (h8 : Need_B_8 rk X) (hwf : Need_WF rk) (hcn : Need_CapsNear rk X) (h1 : F_1b rk X) (h6 : F_6 rk X)
    (h12 : F_12v rk X) (h17 : F_17av rk X) : ∃ Df0, ∀ (c : ℕ → Case) (w : ℕ → Wit) (e : ℕ → Flag), Sqv rk X Df0 c → LargeH c → Tendsto (fun n => (c n).lam) atTop (𝓝 0) →
      (∀ n, Fails rk X (c n) (w n) (e n)) → False := by
  classical
  obtain ⟨D1, hA⟩ := contra_core hX hm h8 hwf h17 1 7
  obtain ⟨D2, hB⟩ := F_17b_cite hX hm h8 h12 1 7 (X.d / 4) (1 / 8) (by have := hX.dd.1; positivity) (by norm_num)
  obtain ⟨C, hC, hB⟩ := hB 1 one_pos 0
  obtain ⟨C6, hC6, h6⟩ := h6 0
  refine ⟨max D1 D2, fun c w e hsq hr hl hf => ?_⟩
  set κ := min 1 (1 / (32 * C))
  have hκ : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκC : C * κ ≤ 1 / 32 := by
    calc _ ≤ C * (1 / (32 * C)) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  have hq := hsq.old
  have hκd : 0 < X.κd := hX.g8.1
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((ev_rates hX hq C6 hκ).and ((Hm_small hX hq hr hl hκ).and ((h1 c hq hr hl κ hκ).and ((h6 c hq hr hl).and
    ((hl.eventually_lt_const ENNReal.zero_lt_top).and ((hq.top.eventually_gt_atTop 1).and ((hq.top.eventually_ge_atTop (4000 / X.d)).and
      (hq.top.eventually ((tendsto_rpow_neg_atTop (half_pos hκd)).eventually_lt_const hκ)))))))))
  have hs : StrictMono fun n : ℕ => n + N := fun a b h => Nat.add_lt_add_right h N
  replace hN := fun n : ℕ => hN (n + N) (Nat.le_add_left _ _)
  set c' := fun n => c (n + N)
  set B' : ℕ → ℝ := fun n => (κ + (c' n).D ^ (-(c' n).P.δ) + C6 * (c' n).D ^ (-(c' n).P.δ / 2)) * (c' n).T with hB'
  set w' : ℕ → Wit := fun n => (w (n + N)).withB (B' n) with hw'
  set gg : ℕ → ℝ := fun n => (Hm (c' n).Hact (w' n).m).toReal with hgg
  have hq' : Sq rk X c' := hq.sub hs
  have hD1 : ∀ n, 1 ≤ (c' n).D := fun n => by linarith [(hN n).1.1]
  have hT0 : ∀ n, 0 ≤ (c' n).T := fun n => T_nn (by linarith [hD1 n])
  have hAd : ∀ n, Adm (c' n).P (c' n).H (w' n).Q (w' n).wall := fun n => ⟨(hf (n + N)).adm.2.1, hcn (c (n + N)) (w (n + N)) (e (n + N)) (hf (n + N))⟩
  have hggT : ∀ n, gg n ≤ κ * (c' n).T := fun n => by
    have := (hN n).2.1 _ _ (hf (n + N)).cube.1 (hf (n + N)).cube.2 (hAd n)
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hκ.le (hT0 n)) this
  have hA6 : ∀ n, (w' n).A (c' n) (gg n) ≤ 6 * κ * (c' n).T := fun n => by
    obtain ⟨r1, r2, r3, r4, -⟩ := (hN n).1
    have := fail_A (g := gg n) hX (hq'.pri n) (hD1 n) (hf (n + N)) hκ.le hC6.le r2 hκ1 r3 r4
    have h2 := hggT n
    change (w' n).A (c' n) (gg n) ≤ _ at this
    linarith
  have hHtop : ∀ n, (c' n).H ≠ ⊤ := fun n htop => by
    have hδ : 0 < (c' n).P.δ := by rw [same_δ (hq'.pri n).same]; unfold Params.δ; linarith [hX.g11.1]
    have h3 : (c' n).Hact = ⊤ := hact_top (hq'.rate n) (hN n).2.2.2.2.2.1 hδ htop
    have h4 : (c' n).lam = ⊤ := by unfold Case.lam; rw [h3]; exact ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top
    have h5 : (c' n).lam < ⊤ := (hN n).2.2.2.2.1
    rw [h4] at h5; exact (lt_irrefl (⊤ : ℝ≥0∞)) h5
  have hev : ∀ n fl, (w' n).ev fl = (e (n + N)).prob rk (c' n).P (c' n).H ((w' n).h fl) := fun n fl => (hf (n + N)).ev fl
  have hW : ∀ {D' : ℝ}, D' ≤ max D1 D2 → WSqv rk X D' 1 7 1 0 .zero c' w' gg := fun hD' => by
    refine ⟨⟨hq', fun n => ⟨(hsq.pri _).old, (hsq.pri _).F, hD'.trans (hsq.pri _).df⟩⟩, fun n => hr _, fun n => ?_, fun n => (hf (n + N)).graph.2, fun n k ev => ?_,
      hl.comp hs.tendsto_atTop, ⟨rfl, fun n => ⟨(hf (n + N)).adm.1, hHtop n, rfl⟩⟩, fun n => (hA6 n).trans ?_⟩
    · exact fail_ok hX (hq'.pri n) (hD1 n) (hf (n + N)) (hcn _ _ _ (hf (n + N))) (hN n).2.2.1 (hN n).2.2.2.1
    · simp only [hev]; exact prob_meas hm _ _ _ _ _ _ k ev
    · have := hT0 n; nlinarith
  refine hA 1 one_pos 0 .zero c' w' gg (hW (le_max_left _ _)) (fun n => e (n + N)) (fun n => (hf (n + N)).extra) hev ?_
  filter_upwards [hB .zero c' w' gg (hW (le_max_right _ _))] with n hn
  obtain ⟨hr1, -, -⟩ := extra_cnd hX (hq'.pri n).same.2.2.2.2.2.2.2.2.2 (hN n).2.2.2.2.2.2.1 (hf (n + N)).extra
  have h2 := hn _ hr1 1 one_pos le_rfl
  have hTp : 0 < (c' n).T := by
    have := amp_pos (c' n).P (c' n).H (by linarith [hD1 n] : 0 < (c' n).D)
    have := hD1 n
    unfold Case.T TT; positivity
  refine le_trans (EC_mono _ _ _ fun fl Q' => ?_) (h2.trans (ENNReal.ofReal_le_ofReal ?_))
  · show bad5 rk (c' n) _ _ ≤ trR rk (c' n) 1 _ _
    unfold bad5; split
    · assumption
    · exact zero_le _
  · rw [Real.one_rpow, one_mul]
    have b1 : Ahat X (c' n) (w' n) (gg n) / (c' n).T = (w' n).A (c' n) (gg n) / (c' n).T + (c' n).D ^ (-(X.κd) / 2) := by unfold Ahat; field_simp
    have b2 : (w' n).A (c' n) (gg n) / (c' n).T ≤ 6 * κ := by rw [div_le_iff₀ hTp]; exact hA6 n
    have b3 : (c' n).D ^ (2 + 2 * (c' n).P.σ) / (c' n).T ≤ κ := by rw [div_le_iff₀ hTp]; exact (hN n).1.2.2.2.2
    have b4 : (c' n).D ^ (-(X.κd) / 2) ≤ κ := by rw [neg_div]; exact (hN n).2.2.2.2.2.2.2.le
    rw [b1]
    calc _ ≤ C * (8 * κ) := by gcongr; linarith
      _ ≤ _ := by linarith

set_option maxHeartbeats 1000000 in
/-- Ranges III and IV of F.22 after Step 5: the witness exists and the contradiction follows from the core bound for test 5. -/
theorem F22_III (hX : FixOk X) (hm : MeasOk rk) (h8 : Need_B_8 rk X) (hwf : Need_WF rk) (hcn : Need_CapsNear rk X) (h1 : F_1a rk X) (h6 : F_6 rk X)
    (h17 : F_17av rk X) : ∃ Df0, ∀ (c : ℕ → Case) (w : ℕ → Wit) (e : ℕ → Flag) (ℓ : ℝ≥0∞), ℓ ≠ 0 → Sqv rk X Df0 c → LargeH c →
      Tendsto (fun n => (c n).lam) atTop (𝓝 ℓ) → ((∀ n, (c n).H = ⊤) ∨ ∀ n, (c n).H ≠ ⊤) → (∀ n, Fails rk X (c n) (w n) (e n)) →
      (∀ᶠ n in atTop, (w n).EC rk (c n) (e n).cnd (bad5 rk (c n)) ≤ er (1 / 4)) → False := by
  classical
  obtain ⟨C1, hC1, h1⟩ := h1
  obtain ⟨Df0, hA⟩ := contra_core hX hm h8 hwf h17 1 (C1 + 4 + 12)
  obtain ⟨C2, hC2, hF2⟩ := F_2_proved hX
  refine ⟨Df0, fun c w e ℓ hℓ hsq hr hl hHH hf h5 => ?_⟩
  obtain ⟨C6, hC6, h6⟩ := h6 ℓ
  have hq := hsq.old
  set cρ := (min ℓ 1).toReal / 8
  have hmin0 : min ℓ 1 ≠ 0 := by rw [ne_eq, min_eq_iff]; simp [hℓ]
  have hmint : min ℓ 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hcρ : 0 < cρ := by have := ENNReal.toReal_pos hmin0 hmint; positivity
  have hcρ1 : cρ ≤ 1 := by
    have : (min ℓ 1).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right ℓ 1); simpa using this
    show (min ℓ 1).toReal / 8 ≤ 1; linarith
  have h4c : er (4 * cρ) < ℓ := by
    have e1 : 4 * cρ = (min ℓ 1).toReal / 2 := by show 4 * ((min ℓ 1).toReal / 8) = _; ring
    have h2 : er (4 * cρ) < er (min ℓ 1).toReal := (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hmin0 hmint)).2 (by
      rw [e1]; have := ENNReal.toReal_pos hmin0 hmint; linarith)
    rw [er_toReal hmint] at h2
    exact lt_of_lt_of_le h2 (min_le_left _ _)
  have hξ : X.P₀.ξ₁ + X.P₀.θ₁ - 1 < 0 := by have := hX.g4; have := θ_pos hX; linarith
  have hA' : Sq rk { X with Cadm := X.Cadm } c := hq
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((ev_rates hX hq C6 one_pos).and ((h1 X.Cadm hX.pos.2.2.2.2.2.1 c hA' hr).and ((h6 c hq hr hl).and
    ((hl.eventually_const_lt h4c).and ((hq.top.eventually_ge_atTop X.P₀.B).and
      (hq.top.eventually (small_pow hξ 1 (show 0 < 4 * cρ by positivity))))))))
  have hs : StrictMono fun n : ℕ => n + N := fun a b h => Nat.add_lt_add_right h N
  replace hN := fun n : ℕ => hN (n + N) (Nat.le_add_left _ _)
  set c' := fun n => c (n + N)
  set B' : ℕ → ℝ := fun n => (C1 + (c' n).D ^ (-(c' n).P.δ) + C6 * (c' n).D ^ (-(c' n).P.δ / 2)) * (c' n).T
  set w' : ℕ → Wit := fun n => (w (n + N)).withB (B' n)
  have hq' : Sq rk X c' := hq.sub hs
  have hD1 : ∀ n, 1 ≤ (c' n).D := fun n => by linarith [(hN n).1.1]
  have hT0 : ∀ n, 0 ≤ (c' n).T := fun n => T_nn (by linarith [hD1 n])
  have hev : ∀ n fl, (w' n).ev fl = (e (n + N)).prob rk (c' n).P (c' n).H ((w' n).h fl) := fun n fl => (hf (n + N)).ev fl
  have mk : ∀ (md : Mode) (gg : ℕ → ℝ), md.Ok cρ ℓ c' w' gg → (∀ n, gg n ≤ 12 * (c' n).T) → WSqv rk X Df0 1 (C1 + 4 + 12) cρ ℓ md c' w' gg := by
    intro md gg hg hgT
    refine ⟨⟨hq', fun n => hsq.pri _⟩, fun n => hr _, fun n => ?_, fun n => (hf (n + N)).graph.2, fun n k ev => ?_, hl.comp hs.tendsto_atTop, hg, fun n => ?_⟩
    · exact fail_ok hX (hq'.pri n) (hD1 n) (hf (n + N)) (hcn _ _ _ (hf (n + N))) (hN n).2.1 (hN n).2.2.1
    · simp only [hev]; exact prob_meas hm _ _ _ _ _ _ k ev
    · obtain ⟨r1, r2, r3, r4, -⟩ := (hN n).1
      have := fail_A (g := gg n) hX (hq'.pri n) (hD1 n) (hf (n + N)) hC1.le hC6.le r2 le_rfl r3 r4
      have h2 := hgT n
      change (w' n).A (c' n) (gg n) ≤ _ at this
      linarith
  have fin : ∀ (md : Mode) (gg : ℕ → ℝ), WSqv rk X Df0 1 (C1 + 4 + 12) cρ ℓ md c' w' gg → False := fun md gg hW =>
    hA cρ hcρ ℓ md c' w' gg hW (fun n => e (n + N)) (fun n => (hf (n + N)).extra) hev (hs.tendsto_atTop.eventually h5)
  rcases hHH with hH | hH
  · exact fin .top (fun _ => 0) (mk .top _ (fun n => ⟨(hf (n + N)).adm.1, hH _, rfl⟩) fun n => by have := hT0 n; positivity)
  · refine fin .pos (fun n => 2 * cρ * (c' n).a * (c' n).D * |((w' n).m : ℝ)|) (mk .pos _ ⟨hℓ, fun n => ⟨(hf (n + N)).adm.1, hH _, ?_, rfl⟩⟩ fun n => ?_)
    · have h0 : 0 < (c' n).D := by linarith [hD1 n]
      have ha : 0 < (c' n).a := amp_pos _ _ h0
      have h2 : er (4 * cρ) ≤ (c' n).Hact / er ((c' n).a * (c' n).D) := (hN n).2.2.2.1.le
      rw [ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 (mul_pos ha h0)).ne') (.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by positivity)] at h2
      convert h2 using 2; ring
    · have h0 : 0 < (c' n).D := by linarith [hD1 n]
      have hP := (hq'.pri n).same
      have ha : 0 < amp (c' n).P (c' n).H (c' n).D := amp_pos _ _ h0
      have hp1 : 0 < (c' n).P.p₁ := by rw [hP.2.2.2.2.2.1]; exact hX.g12.1
      -- the parent is regular
      have hreg : ¬ Screened (c' n).P (c' n).H (c' n).D := by
        intro hsc
        have t1 := T_screened hp1 (hq'.pos n) h0 hsc
        have t2 : (c' n).D ^ (-X.P₀.θ₁) ≤ amp (c' n).P (c' n).H (c' n).D := by
          refine le_of_sq_le_sq ?_ ha.le
          have hD3 : 0 < (c' n).D ^ 3 := by positivity
          refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) t1) hD3
          rw [hP.2.2.2.2.1, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_add h0]; congr 1; push_cast; ring
        have h2 : er (4 * cρ) < (c' n).Hact / er ((c' n).a * (c' n).D) := (hN n).2.2.2.1
        have h3 : (c' n).Hact ≤ er ((c' n).D ^ X.P₀.ξ₁) := (hq'.rate n).2.trans (by have := hsc; unfold Screened at this; rwa [same_ξ hP] at this)
        have h4 : (c' n).Hact / er ((c' n).a * (c' n).D) ≤ er (4 * cρ) := by
          have hpos : 0 < (c' n).a * (c' n).D := mul_pos ha h0
          rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (by positivity)]
          refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
          have h5 := (hN n).2.2.2.2.2
          rw [Real.rpow_zero, mul_one, one_mul] at h5
          change (c' n).D ^ (X.P₀.ξ₁ + X.P₀.θ₁ - 1) ≤ 4 * cρ at h5
          calc (c' n).D ^ X.P₀.ξ₁ = (c' n).D ^ (X.P₀.ξ₁ + X.P₀.θ₁ - 1) * ((c' n).D ^ (-X.P₀.θ₁) * (c' n).D) := by
                nth_rewrite 4 [← Real.rpow_one (c' n).D]
                rw [← Real.rpow_add h0, ← Real.rpow_add h0]; congr 1; ring
            _ ≤ 4 * cρ * ((c' n).a * (c' n).D) := by
                have : (c' n).D ^ (-X.P₀.θ₁) ≤ (c' n).a := t2
                gcongr
        exact absurd h2 (not_lt.2 h4)
      have hQs : (w' n).Q.s = (c' n).D := (hf (n + N)).cube.2
      have hm := (hF2 (c' n).P (c' n).H (w' n).Q (w' n).wall hP (by rw [hQs]; exact hD1 n)
        (by rw [hQs, hP.2.2.2.2.2.2.2.2.1]; exact (hN n).2.2.2.2.1) (hf (n + N)).cube.1 (hq'.pos n) (hf (n + N)).adm.2.1).2
        (by rw [hQs]; exact hreg)
      rw [hQs] at hm
      change |((w' n).m : ℝ)| ≤ 6 * (c' n).a * (c' n).D ^ 2 at hm
      have ha' : 0 < (c' n).a := ha
      calc _ ≤ 2 * 1 * (c' n).a * (c' n).D * (6 * (c' n).a * (c' n).D ^ 2) := by gcongr
        _ = _ := by unfold Case.T TT Case.a; ring

/-- the core with the quantifiers of F.22 -/
def Core_F22_all (rk : RankRule) (X : Fixd) : Prop := ∀ cq Cq, 0 < cq → cq ≤ Cq → X.η₀ ≤ 3 * (10 : ℝ) ^ (-16 : ℤ) * (Cq / cq) ^ (-(9 / 2) : ℝ) →
  ∀ d cg, ∃ K₀, ∀ K ≥ K₀, ∃ C0m, ∀ C₀ ≥ C0m, FixOk (X.re d cg K C₀) → Core_F22 rk (X.re d cg K C₀) cq Cq

set_option maxHeartbeats 1000000 in
/-- Theorem F.22 from its citations. -/
theorem F_22_cite (hm : MeasOk rk) (hwf : Need_WF rk) (hcore : Core_F22_all rk X)
    (hY : ∀ d cg K C₀, let Y := X.re d cg K C₀; FixOk Y → Need_B_8 rk Y ∧ Need_CapsNear rk Y ∧ Need_B_13 rk Y ∧ F_1a rk Y ∧ F_1b rk Y ∧ F_6 rk Y ∧ F_12v rk Y ∧ F_17av rk Y) :
    F_22v rk X := by
  classical
  intro cq Cq hcq hCq hη d cg
  obtain ⟨K₀, hcore⟩ := hcore cq Cq hcq hCq hη d cg
  refine ⟨K₀, fun K hK => ?_⟩
  obtain ⟨C0m, hcore⟩ := hcore K hK
  refine ⟨C0m, fun C₀ hC₀ => ?_⟩
  intro Y hX
  obtain ⟨h8, hcn, h13, h1a, h1b, h6, h12, h17⟩ := hY d cg K C₀ hX
  obtain ⟨Dc, hcore⟩ := hcore C₀ hC₀ hX
  obtain ⟨D1, h13⟩ := h13
  obtain ⟨D2, h2⟩ := F22_II hX hm h8 hwf hcn h1b h6 h12 h17
  obtain ⟨D3, h3⟩ := F22_III hX hm h8 hwf hcn h1a h6 h17
  refine ⟨max (max Dc D1) (max D2 D3), fun c hsq hAt => ev_of_sub fun s hs hbad => ?_⟩
  set DD := max (max Dc D1) (max D2 D3)
  choose H Ha w e hH0 hB9 hF using fun n => fails_of_not (hbad n)
  set c1 : ℕ → Case := fun n => { c (s n) with H := H n, Hact := Ha n } with hc1
  have hsq1 : Sqv rk Y DD c1 := by
    refine ⟨⟨hsq.old.top.comp hs.tendsto_atTop, fun n => ?_, hB9, hH0⟩, fun n => ⟨?_, (hsq.pri (s n)).F, (hsq.pri (s n)).df⟩⟩ <;>
    exact ⟨(hsq.old.pri _).same, (hsq.old.pri _).std, (hsq.old.pri _).par, (hsq.old.pri _).c11, (hsq.old.pri _).F, (hsq.old.pri _).P, (hsq.old.pri _).L, (hsq.old.pri _).d4⟩
  have sub : ∀ {D' : ℝ} {t : ℕ → ℕ}, StrictMono t → D' ≤ DD → Sqv rk Y D' (c1 ∘ t) := fun ht h =>
    ⟨hsq1.old.sub ht, fun n => ⟨(hsq1.pri _).old, (hsq1.pri _).F, h.trans (hsq1.pri _).df⟩⟩
  -- Range I
  rcases dich fun n => Range (c1 n) with ⟨t, ht, hr⟩ | ⟨t, ht, hr⟩
  swap
  · obtain ⟨n, hn⟩ := (h13 _ (sub ht ((le_max_right _ _).trans (le_max_left _ _))) hr).exists
    exact hn _ _ (hF (t n))
  obtain ⟨ℓ, -, u, hu, hl⟩ := isCompact_univ.tendsto_subseq (x := fun n => (c1 (t n)).lam) fun n => Set.mem_univ _
  have htu := ht.comp hu
  by_cases hℓ : ℓ = 0
  · -- Range II
    subst hℓ
    exact h2 (c1 ∘ (t ∘ u)) (w ∘ (t ∘ u)) (e ∘ (t ∘ u)) (sub htu ((le_max_left _ _).trans (le_max_right _ _))) (fun n => hr _) hl fun n => hF _
  -- Ranges III, IV
  have main : ∀ v : ℕ → ℕ, StrictMono v → ((∀ n, (c1 (t (u (v n)))).H = ⊤) ∨ ∀ n, (c1 (t (u (v n)))).H ≠ ⊤) → False := by
    intro v hv hHv
    have h4 := hs.comp (htu.comp hv)
    obtain ⟨s', hs', q, hq, hqo, hthm⟩ := hAt _ h4
    have h5 := htu.comp (hv.comp hs')
    set j := (t ∘ u) ∘ (v ∘ s')
    have hS := sub h5 (le_refl DD)
    obtain ⟨d17, d19, d20⟩ := hthm (c1 ∘ j) (fun n => ⟨_, _, rfl⟩) hS
    have hl' : Tendsto (fun n => ((c1 ∘ j) n).lam) atTop (𝓝 ℓ) := hl.comp (hv.comp hs').tendsto_atTop
    have hH' : (∀ n, ((c1 ∘ j) n).H = ⊤) ∨ ∀ n, ((c1 ∘ j) n).H ≠ ⊤ := hHv.imp (fun h n => h (s' n)) fun h n => h (s' n)
    refine h3 (c1 ∘ j) (w ∘ j) (e ∘ j) ℓ hℓ (sub h5 ((le_max_right _ _).trans (le_max_right _ _))) (fun n => hr _) hl' hH' (fun n => hF _) ?_
    exact hcore (c1 ∘ j) _ (w ∘ j) (e ∘ j) q ℓ hℓ (sub h5 ((le_max_left _ _).trans (le_max_left _ _))) (fun n => hr _) hl' hH' hq (fun n => ⟨_, _, rfl⟩) hqo d17 d19 d20 fun n => hF _
  rcases dich fun n => (c1 (t (u n))).H = ⊤ with ⟨v, hv, h⟩ | ⟨v, hv, h⟩
  · exact main v hv (.inl h)
  · exact main v hv (.inr h)

#print axioms F22_III
#print axioms F_22_cite
#print axioms fail_ok
#print axioms F22_II
#print axioms contra_core
end FH
