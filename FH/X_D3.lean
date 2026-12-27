/-
FH.X_D3: Join of Part D to Parts G, F, J from the corrected statements; one limit density (`SameQ`) instead of the two-sided `CmpDens`. The proof is that of FH.U_D3.
No axioms, no `sorry`.
-/
import FH.U_D3
import FH.X_PartD
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T.U.X
open FH FH.DR FH.T.U
open FHG (Model Fix3 Par Thr InI Sub TorOk Pref prm HC)
variable [FHGR.U.Item3]

/-! ## One density for Parts D and G, as the text has it -/
/-- NAMED (l. 3397, "Same `q` as in Part G"). WEAKER than `CmpDens`. The text compares the two families of suprema (sides, positions, phases, strips differ) in the limit only: one common
subsequence on which all limits exist; each `q_j` of one family is at most the limit `q` of the other, by a tiling, Lemma B.7(2) (an upper bound) and Lemma F.4. So the limits agree;
nothing is said on the two `q_j` for one `j`, and no two-sided bound for one box is claimed. -/
def SameQ (rk : RankRule) (M : Model) (F : Fix3) (X : Fixd) (Cp str : ℝ) : Prop := ∃ Df2 : ℝ, ∀ (cm : ℕ → FHGR.Mem) (qj : ℕ → (Fin 3 → ℝ) → ℝ) (qq : (Fin 3 → ℝ) → ℝ),
  FHGR.QLim M F cm qj qq → Tendsto (fun n => (cm n).R) atTop atTop → ∀ (c : ℕ → Case) (p : ℕ → ℝ), (∀ n, ∃ H Ha, c n = caseOf M F (cm n).q (cm n).μ (cm n).m (cm n).R H Ha) →
    (∀ n, |p n - (c n).P.p| ≤ Cp / (c n).D) → (∀ n, FH.U.SPriorv rk X Df2 (c n)) → (∀ n, 1 ≤ (c n).D) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ qj' : ℕ → V3_D → ℝ, DensC str (fun n => setP (c (ψ n)) (p (ψ n))) qj' qq
/-- it follows from the two-sided `CmpDens` -/
theorem sameQ_of_cmp {rk : RankRule} {M : Model} {F : Fix3} {X : Fixd} {dc : DConst} {Df1 Cp : ℝ} (hX : FixOk X) (hc : CompatP X dc Df1 Cp) (h0 : 0 ≤ Cp) (h : CmpDens X.P₀ dc) :
    SameQ rk M F X Cp dc.str :=
  ⟨Df1, fun cm qj qq hq top c p hcm hp pri D1 => ⟨id, strictMono_id, qj, densC_of (dc := dc) h hq top hcm hp
    (fun n => st_oku (rk := rk) hX hc (p0 := (c n).P.p) h0 (D1 n) (hp n) (pri n)) fun n => (pri n).old.c11⟩⟩
theorem qlim_sub {M : Model} {F : Fix3} {cm : ℕ → FHGR.Mem} {qj qq} (h : FHGR.QLim M F cm qj qq) {φ : ℕ → ℕ} (hφ : StrictMono φ) : FHGR.QLim M F (cm ∘ φ) qj qq :=
  ⟨fun j hj z => (h.1 j hj z).comp hφ.tendsto_atTop, h.2⟩
/-- D.17 for a sequence, if every subsequence has a subsequence with D.17 -/
theorem need17_sub {kmax : ℝ} {c : ℕ → Case} {q : (Fin 3 → ℝ) → ℝ} (hσ : ∀ n, (c n).P.σ = (c 0).P.σ)
    (h : ∀ s : ℕ → ℕ, StrictMono s → ∃ t : ℕ → ℕ, StrictMono t ∧ FH.U.Need_D_17 kmax (c ∘ s ∘ t) q) : FH.U.Need_D_17 kmax c q := by
  intro A₅ Csep k₀ Q w ext l hk hQ hfl hadd h14 htot y hy
  refine ev_of_sub fun s hs hf => ?_
  obtain ⟨t, ht, H⟩ := h s hs
  have key := H A₅ Csep k₀ (Q ∘ s ∘ t) (w ∘ s ∘ t) (ext ∘ s ∘ t) l hk (fun n => hQ _) (fun f j k1 k2 h1 h2 => (hfl f j k1 k2 h1 h2).comp (hs.comp ht).tendsto_atTop) hadd
    (by change l.E14 (c (s (t 0))).P.σ A₅; rw [hσ]; exact h14) htot y hy
  obtain ⟨n, hn⟩ := key.exists
  exact hf _ hn
theorem need19_sub {c : ℕ → Case} {q : (Fin 3 → ℝ) → ℝ} (hσ : ∀ n, (c n).P.σ = (c 0).P.σ)
    (h : ∀ s : ℕ → ℕ, StrictMono s → ∃ t : ℕ → ℕ, StrictMono t ∧ FH.U.Need_D_19 (c ∘ s ∘ t) q) : FH.U.Need_D_19 c q := by
  intro ℓ Q w ext l hℓ hlam hQ hfl hadd h14 y hy
  refine ev_of_sub fun s hs hf => ?_
  obtain ⟨t, ht, H⟩ := h s hs
  have key := H ℓ (Q ∘ s ∘ t) (w ∘ s ∘ t) (ext ∘ s ∘ t) l hℓ (hlam.comp (hs.comp ht).tendsto_atTop) (fun n => hQ _)
    (fun f j k1 k2 h1 h2 => (hfl f j k1 k2 h1 h2).comp (hs.comp ht).tendsto_atTop) hadd (by change l.E14 (c (s (t 0))).P.σ 1; rw [hσ]; exact h14) y hy
  obtain ⟨n, hn⟩ := key.exists
  exact hf _ hn

/-- R3: PROVED (formerly the field `meas` of `DIn`): measurability of the prefix in the times (C.0) is a clause of `PotOkM` -/
theorem meas_pref {M : Model} {F : Fix3} (q : Par) (D μ : ℝ) (h : FHGR.U.PotOkM q.ε₀ (Pref M F q μ D)) : FH.DR.MeasOk (st (caseOf M F q μ 0 D ⊤ ⊤)).Φ :=
  fun X w n us => h.meas X w [] n us
/-- G.14 at a torus of side d, with the exact same pressure as the physical model.
    The pressure cannot be varied independently of a representing prefix. -/
def G14Exact (rk : RankRule) (M : Model) (F : Fix3) (h : HC) (e2s : ℝ) (t : Thr) (s₀ d0 : ℝ) : State → ℕ → Prop := fun S d => d0 ≤ d →
  ∃ (q : Par) (μ m D L₁ p : ℝ) (H Ha : ℝ≥0∞), S = st (setP (caseOf M F q μ m D H Ha) p) ∧ (d : ℝ) ≤ D ∧ FHGR.U.SPrAll (pull rk) M F q t s₀ D ∧ InI M F q D μ ∧
    Sub M q.ε μ m ∧ p = (prm M F q μ m).p ∧ ∀ J, TorOk F d J → FHGR.Hyp14 M F q h e2s L₁ μ d J

theorem G14Exact.weak {rk M F h e2s t s₀ d0 S d} (hg : G14Exact rk M F h e2s t s₀ d0 S d) :
    G14u rk M F h e2s t s₀ d0 S d := by
  intro hd
  obtain ⟨q, μ, m, D, L, p, H, Ha, e, le, sp, i, hs, -, a⟩ := hg hd
  exact ⟨q, μ, m, D, L, p, H, Ha, e, le, sp, i, hs, a⟩

/-- D.14, D.17″, D.17, D.19 and D.20 share both thresholds.
    This is the output needed in the joint argument. -/
def JointD (A : PriorPreds) (G : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (Pal : Palette) : Prop :=
  ∃ k, KOk P₀ c k ∧ ∃ Df0,
    let Ok := OkAt G c k Df0
    DR.D_14g A P₀ (c.kk k) Pal Ok ∧ DR.D_17''g A P₀ (c.kk k) Pal Ok ∧
      DR.D_17g A P₀ (c.kk k) Ok ∧ DR.D_19g A P₀ (c.kk k) Ok ∧ DR.D_20g A P₀ (c.kk k) Ok

omit [FHGR.U.Item3] in
/-- The earlier three citation lists imply the required joint output. -/
theorem JointD.of_asm {A G P₀ c Pal} (a14 : FH.X.Asm14R A G P₀ c Pal)
    (a17 : FH.X.Asm17 A G P₀ c Pal) (a19 : Asm19 P₀ c) : JointD A G P₀ c Pal := by
  obtain ⟨k,hk,Df0,h14,h17,h20⟩ := FH.X.partDR a14
  obtain ⟨hpp,h17,h19⟩ := h17 a17
  exact ⟨k,hk,Df0,h14,hpp,h17,h19 a19,h20⟩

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
  /-- result (l. 3397): Parts D and G have the same limit density. Weaker than the former `cmp` -/
  same : SameQ rk M F (XF F Cs ps) Cp dc.str
  /-- The price used for the sequence is the exact pressure. The old shift bound follows with difference zero. -/
  pres : ∀ s₀ : ℝ, ∃ t : Thr, ∀ (q : Par) (D μ m : ℝ), 1 ≤ D → FHGR.U.SPrAll (pull rk) M F q t s₀ D → InI M F q D μ → Sub M q.ε μ m → FHGR.U.PotOkM q.ε₀ (Pref M F q μ D) →
    ∃ p, |p - (prm M F q μ m).p| ≤ Cp / D ∧ PriceOk dc.str (st (setP (caseOf M F q μ m D ⊤ ⊤) p)) ∧ p = (prm M F q μ m).p
  /-- Shared thresholds for the named statements. -/
  asm : ∀ s₀ : ℝ, ∃ t : Thr, ∀ d0 : ℝ, JointD (AFu rk (XF F Cs ps) Cp)
    (G14Exact rk M F h e2s t s₀ d0) (XF F Cs ps).P₀ dc Pal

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
  obtain ⟨k, hk, Df0, -, -, h17, h19, h20⟩ := asm d0
  obtain ⟨Dx, x1, x2⟩ := df0_exists (XF F Cs ps).Cst
  set X := XF F Cs ps with hXd
  have hX : FixOk X := XF_ok hF hCs hps
  obtain ⟨Df2, same⟩ := a.same
  set Df1 := max (max Df0 Dx) Df2 with hDf1
  have C0 : 0 < X.Cst := hX.pos.2.2.2.2.2.2.2.1
  have hc : CompatP X (dc.kk k) Df1 Cp := by
    refine ⟨⟨a.cg, a.cμ, by have := a.mp; have := a.cp0; show X.pst + X.Cst ≤ dc.Mp; linarith, { a.d1 with k0 := hk }, x1.trans ((le_max_right _ _).trans (le_max_left _ _)), ?_⟩, a.mp⟩
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) C0.le) x2
    have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ Dx) ((le_max_right Df0 Dx).trans (le_max_left _ Df2)) 8
    linarith
  have cPb : (b₀ : ℝ) ≤ dc.cP := a.d1.cPb
  have hk' : 4 * (F.X.P₀.B : ℝ) + 4 * dc.cP ≤ k := hk
  refine ⟨k, by linarith, (t4.sup te).sup ((ts.sup tp).sup (ta.sup (tDf (max Df1 (s₀ * F.X.P₀.K))))), fun T hT q hb hD cF I s d₀ hs hP _ => ?_⟩
  have hT4 : D4all M F T s₀ := fun q hq => h4 q (hT q hq).left.left
  have g := hF.x.gap.1
  -- along a subsequence, for prices `H, H_act`
  have com : ∀ μ m, Slp M F q s μ m → ∀ φ : ℕ → ℕ, StrictMono φ → ∀ c', Pr M F q s μ m φ c' → ∃ p : ℕ → ℝ,
      Tendsto (fun n => (c' n).D) atTop atTop ∧ (∀ n, FH.U.SPriorv rk X Df1 (c' n)) ∧ (∀ n, |p n - (c' n).P.p| ≤ Cp / (c' n).D) ∧
      SqD rk X Df1 Cp (fun n => setP (c' n) (p n)) ∧ ∀ n, OkAt (G14Exact rk M F h e2s ta s₀ d0) dc k Df0 (st (setP (c' n) (p n))) (setP (c' n) (p n)).D := by
    intro μ m hμ φ hφ c' hc'
    have o := fun k => cand_ok hs k
    have oT := fun k => hT _ (o k)
    have D1 : ∀ k, 1 ≤ (s k).2.2 := fun k => (o k).Df.2.trans (hs.side k)
    have pot := fun k => (hP k _ _ (hμ k).1 (hμ k).2).1
    have pr := fun k => hpres _ _ _ _ (D1 k) (cand_spr hT4 (fun q hq => (hT q hq).right.left.right) hs k) (hμ k).1 (hμ k).2 (pot k)
    choose p hp1 hp2 heq using pr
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
      refine ⟨hp2 (φ n), meas_pref (Par.at (q (s (φ n)).1) (s (φ n)).2.1) _ _ (pot (φ n)), ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans (oT (φ n)).right.right.right.Df.1), ?_⟩
      intro d _ d0' hd hdd
      have hdD : (d : ℝ) ≤ (s (φ n)).2.2 := by
        refine hd.trans ?_
        change (1 - dc.cgap) * (s (φ n)).2.2 ≤ _
        rw [a.cg]; change (1 - F.X.cgap) * _ ≤ _; nlinarith [D1 (φ n)]
      exact ⟨_, _, _, _, L1k I (s (φ n)).1, _, H, Ha, rfl, hdD, cand_spr hT4 (fun q hq => (hT q hq).right.right.left) hs (φ n), (hμ _).1, (hμ _).2, heq (φ n),
        fun J hJ => h14 T q hb hD C9 cF I te e2s s₀ hT4 (fun q hq => (hT q hq).left.right) e2 s hs (φ n) d J hdd hdD hJ _ _ (hμ _).1 (hμ _).2⟩
  have oneD : ∀ μ m, ∀ φ : ℕ → ℕ, ∀ c', Pr M F q s μ m φ c' → ∀ n, 1 ≤ (c' n).D := fun μ m φ c' hc' n => by
    obtain ⟨H, Ha, e, -⟩ := hc' n
    rw [e]; exact (cand_ok hs (φ n)).Df.2.trans (hs.side (φ n))
  -- a subsequence of any subsequence, with a density of Part D
  have dens : ∀ μ m, Slp M F q s μ m → ∀ φ : ℕ → ℕ, StrictMono φ → ∀ qj qq, FHGR.QLim M F (mem q (fun _ => 0) s μ m ∘ φ) qj qq → ∀ c', Pr M F q s μ m φ c' →
      ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ p : ℕ → ℝ, Tendsto (fun n => ((c' ∘ σ ∘ ψ) n).D) atTop atTop ∧
        (∀ n, FH.U.SPriorv rk X Df1 ((c' ∘ σ ∘ ψ) n)) ∧ (∀ n, |p n - ((c' ∘ σ ∘ ψ) n).P.p| ≤ Cp / ((c' ∘ σ ∘ ψ) n).D) ∧
        SqD rk X Df1 Cp (fun n => setP ((c' ∘ σ ∘ ψ) n) (p n)) ∧
        (∀ n, OkAt (G14Exact rk M F h e2s ta s₀ d0) dc k Df0 (st (setP ((c' ∘ σ ∘ ψ) n) (p n))) (setP ((c' ∘ σ ∘ ψ) n) (p n)).D) ∧
        ∃ qj', DensC dc.str (fun n => setP ((c' ∘ σ ∘ ψ) n) (p n)) qj' qq := by
    intro μ m hμ φ hφ qj qq hq c' hc' σ hσ
    obtain ⟨p, top, pri, hp, sq, ok⟩ := com μ m hμ φ hφ c' hc'
    obtain ⟨ψ, hψ, qj', hd⟩ := same (mem q (fun _ => 0) s μ m ∘ φ ∘ σ) qj qq (qlim_sub hq hσ) (hs.D_tend.comp (hφ.comp hσ).tendsto_atTop) (c' ∘ σ) (p ∘ σ)
      (fun n => by obtain ⟨H, Ha, e, -⟩ := hc' (σ n); exact ⟨H, Ha, e⟩) (fun n => hp _)
      (fun n => ⟨(pri (σ n)).old, (pri (σ n)).F, (le_max_right _ _).trans (pri (σ n)).df⟩) (fun n => oneD μ m φ c' hc' _)
    exact ⟨ψ, hψ, fun n => p (σ (ψ n)), top.comp (hσ.comp hψ).tendsto_atTop, fun n => pri _, fun n => hp _, sq.sub (hσ.comp hψ).tendsto_atTop, fun n => ok _, qj', hd⟩
  have sg : ∀ μ m, ∀ φ : ℕ → ℕ, ∀ c', Pr M F q s μ m φ c' → ∀ n, (c' n).P.σ = (c' 0).P.σ := fun μ m φ c' hc' n => by
    obtain ⟨H, Ha, e, -⟩ := hc' n
    obtain ⟨H', Ha', e', -⟩ := hc' 0
    rw [e, e']; rfl
  refine ⟨fun μ m hμ φ hφ qj qq hq c' hc' => ?_, fun _ μ m hμ φ hφ qj qq hq c' hc' => ?_, fun μ m hμ φ hφ c' hc' => ?_⟩
  · refine need17_sub (sg μ m φ c' hc') fun σ hσ => ?_
    obtain ⟨ψ, hψ, p, top, pri, hp, sq, ok, qj', hd⟩ := dens μ m hμ φ hφ qj qq hq c' hc' σ hσ
    exact ⟨ψ, hψ, lift17 hX a.cp0 top pri hp (need17u_of_D (dc := dc.kk k) hX hc a.cp0 sq ok h17 hd)⟩
  · refine need19_sub (sg μ m φ c' hc') fun σ hσ => ?_
    obtain ⟨ψ, hψ, p, top, pri, hp, sq, ok, qj', hd⟩ := dens μ m hμ φ hφ qj qq hq c' hc' σ hσ
    exact ⟨ψ, hψ, lift19 hX a.cp0 top pri hp (need19u_of_D (dc := dc.kk k) hX hc a.cp0 sq ok h19 hd)⟩
  · obtain ⟨p, top, pri, hp, sq, ok⟩ := com μ m hμ φ hφ c' hc'
    exact lift20 hX a.cp0 top pri hp (need20u_of_D (dc := dc.kk k) hX hc a.cp0 sq ok h20)

#print axioms sameQ_of_cmp
#print axioms dnamed_of
end FH.T.U.X
