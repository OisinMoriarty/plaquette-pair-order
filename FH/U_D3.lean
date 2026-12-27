/-
FH.U_D3: **join of Part D to Parts G, F, J**. `dnamed_of` proves `DNamed` (Theorems D.17, D.19, Lemma D.20 along the sequences of candidates of J.3, for the density (G36),
all exteriors that can occur and the exact pressure) from `DIn`, the list of what is left of Part D.
`G14u`: the hypotheses of Theorem G.14 at a torus of side `d ≥ d₀` (l. 3088), concrete.
No axioms, no `sorry`.
-/
import FH.U_D2
import FH.U_T3
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T.U
open FH FH.DR
open FHG (Model Fix3 Par Thr InI Sub TorOk Pref prm HC)
variable [FHGR.U.Item3]
/-- the state `S` is one of the family, and at the torus of side `d` (if `d ≥ d₀`) the hypotheses of Theorem G.14 hold -/
def G14u (rk : RankRule) (M : Model) (F : Fix3) (h : HC) (e2s : ℝ) (t : Thr) (s₀ d0 : ℝ) : State → ℕ → Prop := fun S d => d0 ≤ d →
  ∃ (q : Par) (μ m D L₁ p : ℝ) (H Ha : ℝ≥0∞), S = st (setP (caseOf M F q μ m D H Ha) p) ∧ (d : ℝ) ≤ D ∧ FHGR.U.SPrAll (pull rk) M F q t s₀ D ∧ InI M F q D μ ∧
    Sub M q.ε μ m ∧ ∀ J, TorOk F d J → FHGR.Hyp14 M F q h e2s L₁ μ d J
/-- **What is left of Part D** at fixed items 1-3. `dc`: constants of Part D, `Pal`: the palette. -/
structure DIn (rk : RankRule) (M : Model) (h : HC) (e2s : ℝ) (F : Fix3) (Cs ps : ℝ) (dc : DConst) (Pal : Palette) (Cp : ℝ) : Prop where
  /-- glue -/
  cp0 : 0 ≤ Cp
  /-- glue: the constants of Part D fit those of item 3 -/
  cg : dc.cgap = (XF F Cs ps).cgap
  cμ : (XF F Cs ps).Cst ≤ dc.cμ
  mp : (XF F Cs ps).pst + (XF F Cs ps).Cst + Cp ≤ dc.Mp
  /-- glue: (D1), l. 3074 -/
  d1 : D1 { (XF F Cs ps).P₀ with ν := 1 } dc
  /-- result: Lemma B.7, for the two suprema that define the density -/
  cmp : ∀ k, KOk (XF F Cs ps).P₀ dc k → CmpDens (XF F Cs ps).P₀ (dc.kk k)
  /-- result: Theorems C.11(e), G.9 (l. 1384): the pressure of the prefix `J(D)` exists and differs from `2τ p_∞` by at most `C_p/D` -/
  pres : ∀ s₀ : ℝ, ∃ t : Thr, ∀ (q : Par) (D μ m : ℝ), 1 ≤ D → FHGR.U.SPrAll (pull rk) M F q t s₀ D → InI M F q D μ → Sub M q.ε μ m → FHGR.U.PotOkM q.ε₀ (Pref M F q μ D) →
    ∃ p, |p - (prm M F q μ m).p| ≤ Cp / D ∧ PresOk dc.str (st (setP (caseOf M F q μ m D ⊤ ⊤) p))
  /-- standard: the prefix is measurable in the times (C.0) -/
  meas : ∀ (q : Par) (D μ : ℝ), FHGR.U.PotOkM q.ε₀ (Pref M F q μ D) → FH.DR.MeasOk (st (caseOf M F q μ 0 D ⊤ ⊤)).Φ
  /-- the named statements of Part D (fields of `Asm14R`, `Asm17`, `Asm19`, `Asm20`) -/
  asm : ∀ s₀ : ℝ, ∃ t : Thr, ∀ d0 : ℝ, Asm14R (AFu rk (XF F Cs ps) Cp) (G14u rk M F h e2s t s₀ d0) (XF F Cs ps).P₀ dc Pal ∧
    Asm17 (AFu rk (XF F Cs ps) Cp) (G14u rk M F h e2s t s₀ d0) (XF F Cs ps).P₀ dc Pal ∧ Asm19 (XF F Cs ps).P₀ dc ∧
    Asm20 (AFu rk (XF F Cs ps) Cp) (G14u rk M F h e2s t s₀ d0) (XF F Cs ps).P₀ dc Pal

set_option maxHeartbeats 1000000 in
/-- `hyp14_of` with `d₀` chosen before the sequence of items 4 -/
theorem hyp14_pre {rk : FHG.RankRule} {M : Model} {F : Fix3} (hF : F.Ok) (CK : ℝ) (hM : M.Ok) (d1 : ℝ) :
    ∃ d0 : ℝ, ∀ (T : Thr) (q : ℕ → Par) (hb : ∀ n, Base F T (q n)) (hD : Tendsto (fun n => (q n).Df) atTop atTop) {h : HC} (C9 : ℝ) (cF : ℕ → ℝ)
      (I : J.TorusInputs (Chof hF CK T q hb hD) (As rk M F q) (To rk M F h C9 q cF)) (t : Thr) (e2s s₀ : ℝ), D4all M F T s₀ → (∀ q : Par, q.Ok F T → q.Ok F t) →
      (∀ q D, FHGR.U.SPrAll rk M F q t s₀ D → ∀ d J : ℕ, d1 ≤ d → (d : ℝ) ≤ D → TorOk F d J → ∀ μ m, InI M F q d μ → Sub M q.ε μ m → ∃ e2 ≤ e2s, FHGR.Eps2 M F q μ d J e2) →
      ∀ s, J.Cand _ _ _ I s → ∀ k (d Jt : ℕ), d0 ≤ d → (d : ℝ) ≤ (s k).2.2 → TorOk F d Jt → ∀ μ m, InI M F (q (s k).1) (s k).2.2 μ → Sub M (s k).2.1 μ m →
      FHGR.Hyp14 M F (Par.at (q (s k).1) (s k).2.1) h e2s (L1k I (s k).1) μ d Jt := by
  obtain ⟨t0, t1⟩ := hF.θ
  have τ0 := hM.pos.1
  obtain ⟨g, hg⟩ := J.g9side_small (Kof hF CK) (1 / 2) (by norm_num)
  refine ⟨max (max d1 g) (max (4 / F.θ) (max (4 * M.τ / F.θ) 1)), fun T q hb hD h C9 cF I t e2s s₀ h4 hT e2 s hs k d Jt hd hdD hJ μ m hμ hm => ?_⟩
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
  · show (s k).2.1 ≤ FHG.Dst F (Par.at (q (s k).1) (s k).2.1) (L1k I (s k).1) ^ (-4 : ℝ)
    unfold FHG.Dst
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
    · obtain ⟨R, a, b, c⟩ := FHG.exists_R (F := F) (d := d) (by rw [div_le_iff₀ t0] at x3; linarith)
      exact ⟨R, ⟨a, b, c⟩, fun hh => absurd ((le_max_right _ _).trans_lt hh) hl⟩

/-- **Part D along the sequences of candidates** -/
theorem dnamed_of {rk : RankRule} {M : Model} (hM : M.Ok) (e2 : Eps2N (pull rk) M) {h : HC} {e2s : ℝ} (he2 : 0 < e2s) {Cs ps : ℝ} (hCs : 0 < Cs) (hps : 0 < ps)
    (hst : StdAt M Cs ps) {F : Fix3} (hF : F.Ok) (hA : FHGR.U.Adm3 F) (hτ : F.X.P₀.τ = M.τ) {s₀ : ℝ} (h4 : ∃ t, D4all M F t s₀) {dc : DConst} {Pal : Palette} {Cp : ℝ}
    (a : DIn rk M h e2s F Cs ps dc Pal Cp) : ∀ C9 CK, ∃ k, 4 * (F.X.P₀.B : ℝ) + 4 * b₀ ≤ k ∧ DNamed rk M h F hF k C9 CK := by
  intro C9 CK
  obtain ⟨t4, h4⟩ := h4
  obtain ⟨te, d1, e2⟩ := e2 e2s he2 F hA hτ s₀
  obtain ⟨ts, hst⟩ := hst F hA hτ
  obtain ⟨tp, hpres⟩ := a.pres s₀
  obtain ⟨ta, asm⟩ := a.asm s₀
  obtain ⟨d0, h14⟩ := hyp14_pre (rk := pull rk) hF CK hM d1
  obtain ⟨a14, a17, a19, a20⟩ := asm d0
  obtain ⟨k, hk, Df0, -, h17, h20⟩ := partDR a14
  obtain ⟨-, h17, h19⟩ := h17 a17
  have h19 := h19 a19
  have h20 := h20 a20
  obtain ⟨Dx, x1, x2⟩ := df0_exists (XF F Cs ps).Cst
  set X := XF F Cs ps with hXd
  have hX : FixOk X := XF_ok hF hCs hps
  set Df1 := max Df0 Dx with hDf1
  have C0 : 0 < X.Cst := hX.pos.2.2.2.2.2.2.2.1
  have hc : CompatP X (dc.kk k) Df1 Cp := by
    refine ⟨⟨a.cg, a.cμ, by have := a.mp; have := a.cp0; show X.pst + X.Cst ≤ dc.Mp; linarith, { a.d1 with k0 := hk }, x1.trans (le_max_right _ _), ?_⟩, a.mp⟩
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) C0.le) x2
    have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ Dx) (le_max_right Df0 Dx) 8
    linarith
  have cPb : (b₀ : ℝ) ≤ dc.cP := a.d1.cPb
  have hk' : 4 * (F.X.P₀.B : ℝ) + 4 * dc.cP ≤ k := hk
  refine ⟨k, by linarith, (t4.sup te).sup ((ts.sup tp).sup (ta.sup (tDf (max Df1 (s₀ * F.X.P₀.K))))), fun T hT q hb hD cF I s d₀ hs hP _ => ?_⟩
  have hT4 : D4all M F T s₀ := fun q hq => h4 q (hT q hq).left.left
  have g := hF.x.gap.1
  -- along a subsequence, for prices `H, H_act`
  have com : ∀ μ m, Slp M F q s μ m → ∀ φ : ℕ → ℕ, StrictMono φ → ∀ c', Pr M F q s μ m φ c' → ∃ p : ℕ → ℝ,
      Tendsto (fun n => (c' n).D) atTop atTop ∧ (∀ n, FH.U.SPriorv rk X Df1 (c' n)) ∧ (∀ n, |p n - (c' n).P.p| ≤ Cp / (c' n).D) ∧
      SqD rk X Df1 Cp (fun n => setP (c' n) (p n)) ∧ ∀ n, OkAt (G14u rk M F h e2s ta s₀ d0) dc k Df0 (st (setP (c' n) (p n))) (setP (c' n) (p n)).D := by
    intro μ m hμ φ hφ c' hc'
    have o := fun k => cand_ok hs k
    have oT := fun k => hT _ (o k)
    have D1 : ∀ k, 1 ≤ (s k).2.2 := fun k => (o k).Df.2.trans (hs.side k)
    have pot := fun k => (hP k _ _ (hμ k).1 (hμ k).2).1
    have pr := fun k => hpres _ _ _ _ (D1 k) (cand_spr hT4 (fun q hq => (hT q hq).right.left.right) hs k) (hμ k).1 (hμ k).2 (pot k)
    choose p hp1 hp2 using pr
    have top : Tendsto (fun n => (c' n).D) atTop atTop := by
      refine (hs.D_tend.comp hφ.tendsto_atTop).congr fun n => ?_
      obtain ⟨H, Ha, e, -⟩ := hc' n
      rw [e]; rfl
    have pri : ∀ n, FH.U.SPriorv rk X Df1 (c' n) := fun n => by
      obtain ⟨H, Ha, e, -⟩ := hc' n
      rw [e]
      have gK : (Kof hF CK).cgap = F.X.cgap := rfl
      obtain ⟨p1, p2⟩ := hP (φ n) _ _ (hμ _).1 (hμ _).2
      exact sprior_of (rk := rk) H Ha hF (oT (φ n)).right.left.left (o (φ n)).Df.2 ((le_max_left _ _).trans (oT (φ n)).right.right.right.Df.1)
        ((le_max_right _ _).trans (oT (φ n)).right.right.right.Df.1)
        (inp_of_upTo hF hM hT4 (o (φ n)) (hs.sprior _ _ _ (φ n)) (by nlinarith [D1 (φ n)]) (D1 (φ n)) (hμ _).1 (hμ _).2)
        (hst _ (oT (φ n)).right.left.left _ _ _ (D1 (φ n)) (hμ _).1 (hμ _).2) (potOk_iff.1 p1) p2
    have hp : ∀ n, |p (φ n) - (c' n).P.p| ≤ Cp / (c' n).D := fun n => by
      obtain ⟨H, Ha, e, -⟩ := hc' n
      rw [e]; exact hp1 (φ n)
    refine ⟨fun n => p (φ n), top, pri, hp, sqD_of top pri (fun n => ?_) (fun n => ?_) hp, fun n => ?_⟩
    · obtain ⟨H, Ha, e, -, b⟩ := hc' n
      have eH : (c' n).H = H := by rw [e]
      have eHa : (c' n).Hact = Ha := by rw [e]
      rw [eH, eHa]; exact b
    · obtain ⟨H, Ha, e, h0, -⟩ := hc' n
      have eH : (c' n).H = H := by rw [e]
      rw [eH]; exact h0
    · obtain ⟨H, Ha, e, -⟩ := hc' n
      rw [e]
      refine ⟨Or.inl (hp2 (φ n)), a.meas (Par.at (q (s (φ n)).1) (s (φ n)).2.1) _ _ (pot (φ n)), (le_max_left _ _).trans ((le_max_left _ _).trans (oT (φ n)).right.right.right.Df.1), ?_⟩
      intro d _ d0' hd hdd
      have hdD : (d : ℝ) ≤ (s (φ n)).2.2 := by
        refine hd.trans ?_
        change (1 - dc.cgap) * (s (φ n)).2.2 ≤ _
        rw [a.cg]; change (1 - F.X.cgap) * _ ≤ _; nlinarith [D1 (φ n)]
      exact ⟨_, _, _, _, L1k I (s (φ n)).1, _, H, Ha, rfl, hdD, cand_spr hT4 (fun q hq => (hT q hq).right.right.left) hs (φ n), (hμ _).1, (hμ _).2,
        fun J hJ => h14 T q hb hD C9 cF I te e2s s₀ hT4 (fun q hq => (hT q hq).left.right) e2 s hs (φ n) d J hdd hdD hJ _ _ (hμ _).1 (hμ _).2⟩
  have dens : ∀ μ m, Slp M F q s μ m → ∀ φ : ℕ → ℕ, StrictMono φ → ∀ qj qq, FHGR.QLim M F (mem q (fun _ => 0) s μ m ∘ φ) qj qq → ∀ c', Pr M F q s μ m φ c' → ∀ p : ℕ → ℝ,
      (∀ n, |p n - (c' n).P.p| ≤ Cp / (c' n).D) → (∀ n, FH.U.SPriorv rk X Df1 (c' n)) → (∀ n, 1 ≤ (c' n).D) → DensC dc.str (fun n => setP (c' n) (p n)) qj qq := by
    intro μ m hμ φ hφ qj qq hq c' hc' p hp pri D1
    refine densC_of (dc := dc.kk k) (a.cmp k hk) hq (hs.D_tend.comp hφ.tendsto_atTop) (fun n => ?_) hp (fun n => st_oku (rk := rk) hX hc (p0 := (c' n).P.p) a.cp0 (D1 n) (hp n) ?_)
      fun n => (pri n).old.c11
    · obtain ⟨H, Ha, e, -⟩ := hc' n
      exact ⟨H, Ha, e⟩
    · exact pri n
  have oneD : ∀ μ m, ∀ φ : ℕ → ℕ, ∀ c', Pr M F q s μ m φ c' → ∀ n, 1 ≤ (c' n).D := fun μ m φ c' hc' n => by
    obtain ⟨H, Ha, e, -⟩ := hc' n
    rw [e]; exact (cand_ok hs (φ n)).Df.2.trans (hs.side (φ n))
  refine ⟨fun μ m hμ φ hφ qj qq hq c' hc' => ?_, fun _ μ m hμ φ hφ qj qq hq c' hc' => ?_, fun μ m hμ φ hφ c' hc' => ?_⟩
  · obtain ⟨p, top, pri, hp, sq, ok⟩ := com μ m hμ φ hφ c' hc'
    exact lift17 hX a.cp0 top pri hp (need17u_of_D (dc := dc.kk k) hX hc a.cp0 sq ok h17 (dens μ m hμ φ hφ qj qq hq c' hc' p hp pri (oneD μ m φ c' hc')))
  · obtain ⟨p, top, pri, hp, sq, ok⟩ := com μ m hμ φ hφ c' hc'
    exact lift19 hX a.cp0 top pri hp (need19u_of_D (dc := dc.kk k) hX hc a.cp0 sq ok h19 (dens μ m hμ φ hφ qj qq hq c' hc' p hp pri (oneD μ m φ c' hc')))
  · obtain ⟨p, top, pri, hp, sq, ok⟩ := com μ m hμ φ hφ c' hc'
    exact lift20 hX a.cp0 top pri hp (need20u_of_D (dc := dc.kk k) hX hc a.cp0 sq ok h20)
end FH.T.U
#print axioms FH.T.U.dnamed_of
