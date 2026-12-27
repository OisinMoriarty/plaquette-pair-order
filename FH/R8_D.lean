/-
FH.R8_D. D.13 and D.16 on the same pressure-correct tori.
The constants are dcK, with 0 ≤ str ≤ 16. The hypotheses on the tori appear once,
before passing to the k selected by D.14. All local estimates keep their original class.
-/
import FH.K_Cst
import FH.KQ_R13b
import FH.KQ_J16
import FH.R8_D2Full
import FH.DT_Meas
import FH.DT_D103
import FH.DT_Moments
import FH.R8_Small
import FH.R8_PComparison
import FH.SH_RBridge
import FH.SH_VFinal
import FH.C8_Final
import FH.R8_QSame
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R8
open FH FH.DR FH.T.U FH.T.U.X FH.R5
open FH.K (dcK)
open FHG (Model Fix3 Par Thr InI Sub Pref prm HC)
open FH.T (pull XF caseOf)

/-- The model already chosen in R8_All. This witness is constructed there,
    and is never a field of the external assumptions. -/
def Physical (M : Model) := ∃ L : FH.HI.Local, L.Good ∧ ∃ pref, M = FH.P.modelP L pref

theorem Physical.price {M : Model} (a : Physical M) {F : Fix3} (hF : F.Ok)
    (hτ : F.X.P₀.τ = M.τ) {q : Par} {t : Thr} (hq : q.Ok F t) (μ m : ℝ) :
    DR.ModelPrice (prm M F q μ m) := by
  obtain ⟨L, hL, pref, rfl⟩ := a
  exact DR.ModelPrice.of_modelP hL pref hτ hq.e.1 (FH.F8.eps_small hF hq) μ m

theorem Physical.tie {M : Model} (a : Physical M) :
    ∃ cp ≥ 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∃ t : Thr,
      ∀ q : Par, q.Ok F t → ∀ R μ m, 1 ≤ R → InI M F q R μ → Sub M q.ε μ m →
        FH.F4.PTie (prm M F q μ m) cp := by
  obtain ⟨L, hL, pref, rfl⟩ := a
  obtain ⟨_, cp, -, hcp, t⟩ := FH.F8.model_pok hL pref
  refine ⟨cp, hcp, fun F hF hτ => ?_⟩
  obtain ⟨u, hu⟩ := t F hF hτ
  exact ⟨u, fun q hq R μ m hR hi hs => (hu q hq R μ m hR hi hs).tie⟩

/-- Populate the exact-price field of X.DIn. The chosen shift has size zero
    on every physical case, independently of the prefix length. -/
theorem Physical.direct {M : Model} (a : Physical M) {F : Fix3} (hF : F.Ok)
    (hτ : F.X.P₀.τ = M.τ) {Cp : ℝ} (hCp : 0 ≤ Cp) {q : Par} {t : Thr}
    (hq : q.Ok F t) (μ m D str : ℝ) (hD : 1 ≤ D) :
    ∃ p, |p - (prm M F q μ m).p| ≤ Cp / D ∧
      PriceOk str (st (setP (caseOf M F q μ m D ⊤ ⊤) p)) ∧ p = (prm M F q μ m).p :=
  ⟨(prm M F q μ m).p, by rw [sub_self, abs_zero]; exact div_nonneg hCp (zero_le_one.trans hD),
      Or.inr (a.price hF hτ hq μ m), rfl⟩

variable {A : PriorPreds} {G : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Pal : Palette}

/-- A state with the k selected in D.14 also has the base side condition. -/
theorem base_ok {k : ℝ} (hk : KOk P₀ c c.k₀) {S : State} (h : StateOk P₀ (c.kk k) S) :
    StateOk P₀ c S := by
  have d := h.d1
  exact { same := h.same, exp := h.exp, pot := h.pot, supp := h.supp, mu := h.mu,
          nu := h.nu, pr := h.pr, eps := h.eps,
          d1 := { h0pos := d.h0pos, C0pos := d.C0pos, hspos := d.hspos, Cra1 := d.Cra1,
                  Cgen6 := d.Cgen6, h0le := d.h0le, nu := d.nu, hh := d.hh, hB := d.hB,
                  cB := d.cB, BcP := d.BcP, cPb := d.cPb, Bdy := d.Bdy,
                  k0 := by rw [h.same.B]; exact hk
                  gap := d.gap, sep := d.sep } }

/-- The marker-free representative uses the actual state's unmarked size bound. -/
theorem sup_of_shape {S : State} {Φ : MPot} (hs : StateOk P₀ c S)
    (he : S.Φ = fun X x => Φ X x []) (h : FHGR.U.W.Shape Φ) : ∃ Φ', KQ.Sup S Φ' := by
  refine ⟨KQ.strip Φ, he, ?_⟩
  exact { reads := fun X x x' _ _ heq _ => h.reads X x x' [] [] heq rfl
          norm := by
            obtain ⟨β, a, b⟩ := hs.pot.norm
            rw [he] at a
            exact ⟨β, fun X x _ => a X x, b⟩
          small := hs.pot.small
          periods := fun a j X x _ u v => h.periods a j X x [] u v
          rev := fun X x _ r => h.rev X x [] r
          refl := fun ax X x _ => h.refl ax X x []
          nopin := fun X x _ r => h.nopin X x [] r
          meas := fun X w _ n us => h.meas X w [] n us
          empty := fun x _ => h.empty x []
          conn := fun X r x _ => h.conn X r x [] }

/-- For sufficiently large D, one fixed torus identifies the state with a prefix.
    No reflection hypothesis is imposed on the arbitrary states of small boxes. -/
theorem eventual_sup [FHGR.U.Item3] {rk : RankRule} {M : Model} {F : Fix3} {h : HC}
    {e2s s₀ d0 k Df0 cp : ℝ} {t t' : Thr}
    (shape : ∀ q : Par, q.Ok F t → ∀ μ L : ℝ, 1 ≤ L → InI M F q L μ →
      FHGR.U.W.Shape (Pref M F q μ L))
    (tie : ∀ q : Par, q.Ok F t → ∀ R μ m, 1 ≤ R → InI M F q R μ → Sub M q.ε μ m →
      FH.F4.PTie (prm M F q μ m) cp) :
    ∃ D₁ : ℝ, ∀ S D, StateOk P₀ (c.kk k) S →
      OkAt (G14Exact rk M F h e2s (t.sup t') s₀ d0) c k Df0 S D ∧ D₁ ≤ D → (∃ Φ, KQ.Sup S Φ) ∧ FH.F4.PTie S.P cp := by
  obtain ⟨n, hn⟩ := exists_nat_gt d0
  let m := b₀ * (n + 1)
  have hm : (n : ℝ) + 1 ≤ m := by
    unfold m b₀
    push_cast
    linarith
  have m0 : 0 < m := by unfold m b₀; positivity
  refine ⟨2 * (m : ℝ), fun S D hS hO => ?_⟩
  have m1 : (m : ℝ) ≤ (1 - (c.kk k).cgap) * D := by
    have d : 0 ≤ D := le_trans (by positivity) hO.2
    have g := hS.d1.gap.2
    nlinarith [hO.2, mul_le_mul_of_nonneg_right g d]
  obtain ⟨q, μ, v, L, L₁, p, H, Ha, e, ml, hpr, hi, hsub, hp, -⟩ :=
    hO.1.g14 m (dvd_mul_right _ _) m0 m1 (by linarith)
  have l1 : 1 ≤ L := by linarith
  constructor
  · refine sup_of_shape hS ?_ (shape q hpr.1.left μ L l1 hi)
    rw [e]; rfl
  · rw [e, hp]
    exact tie q hpr.1.left L μ v l1 hi hsub

/-- Common periodic estimates. The same genuine marked potential is used for D.13
    and D.16. Offset lattices in D.10.3 cover the arbitrary residues of D.13.3. -/
structure Per (A : PriorPreds) (G : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (Φ : State → ℕ → MPot) (cper : ℝ) : Prop where
  gp : GP P₀ c (DT.tor Φ) (KQ.GPr G c) cper
  pfx : KQ.Pfx P₀ c (Standing G c) Φ

/-- The exposed-core estimate D.17′. D.17″ now follows from the palette and measurability. -/
structure D17 (A : PriorPreds) (G : State → ℕ → Prop) (P₀ : Params) (c : DConst) (Pal : Palette) : Prop where
  d17' : ∀ k Df0, KOk P₀ c k → DR.D_14g A P₀ (c.kk k) Pal (OkAt G c k Df0) →
    FH.X.D_17'c A P₀ (c.kk k) (OkAt G c k Df0)

variable {Φ : State → ℕ → MPot} {cper : ℝ}

theorem to13 [FHGR.U.Item3] {rk : RankRule} {X : Fixd} {Cp : ℝ} (hK : 0 < P₀.K)
    (hk : KOk P₀ c c.k₀) (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16) (hμ : 0 ≤ c.cμ)
    (p : Per (AFu rk X Cp) G P₀ c Φ cper)
    {cp : ℝ} (hcp : 0 ≤ cp) (sup : ∀ k Df0, ∃ D₁ : ℝ, ∀ S D, StateOk P₀ (c.kk k) S →
      OkAt G c k Df0 S D ∧ D₁ ≤ D → (∃ Φ, KQ.Sup S Φ) ∧ FH.F4.PTie S.P cp)
    {δ : ℝ} (crit : DT.D9Criterion P₀ c.cμ cp δ)
    (ta : DT.D9Tail (AFu rk X Cp) G P₀ c δ) : K.Rec_13 (AFu rk X Cp) G P₀ c := by
  obtain ⟨D₁, hs⟩ := sup c.k₀ 1
  have pr : DT.D9Price (AFu rk X Cp) G P₀ c cp :=
    ⟨D₁, fun S D hS hpri ht hd => hs S D hS.toStateOk ⟨⟨hS.pres, hS.meas, hpri.df, ht⟩, hd⟩⟩
  have d2f : D2Full (AFu rk X Cp) G P₀ c (DT.tor Φ) :=
    d2_full h0 h16 hμ KQ.p4_AFu p.pfx ⟨cp,hcp,pr⟩ (fun _ _ hS ht => ⟨ht, hS.pres, hS.meas⟩)
  have d2 := d2f.restrict
  have meas : DT.Meas10 (AFu rk X Cp) G P₀ c (DT.tor Φ) := by
    obtain ⟨C, m₀, hf⟩ := p.pfx
    refine ⟨m₀, fun S D κ m a ho hm => ?_⟩
    exact DT.tor_meas (hf S D ho.ok.toStateOk ⟨ho.tori, ho.ok.pres, ho.ok.meas⟩ m hm ho.dvd ho.le).1.toPotOkM
  have ip : KQ.In13 (AFu rk X Cp) G P₀ c (fun _ => True) (DT.tor Φ) cper 1 :=
    ⟨hk, p.gp, d2.1, one_pos, meas, DT.d103 hK p.gp d2.2 meas
      (DT.d9 (rk := rk) (X := X) (Cp := Cp) crit h0 h16 KQ.p4_AFu hK p.pfx
        (fun _ _ hS ht => ⟨ht, hS.pres, hS.meas⟩) (fun _ _ h => h) pr d2f ta),
      DT.d11 _ p.pfx (fun _ _ _ _ _ ho => ⟨ho.tori, ho.ok.pres, ho.ok.meas⟩) (fun _ h => h.supp.1)⟩
  exact KQ.rec13_of ip

theorem to17 [FHGR.U.Item3] {rk : RankRule} {X : Fixd} {Cp : ℝ}
    (fit : Pal.Fits P₀.B) (slots : 2 * (P₀.B^2 + 16) ≤ Pal.N)
    (hk : KOk P₀ c c.k₀) (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16) (hμ : 0 ≤ c.cμ)
    (p : Per (AFu rk X Cp) G P₀ c Φ cper)
    {cp : ℝ} (hcp : 0 ≤ cp) (sup : ∀ k Df0, ∃ D₁ : ℝ, ∀ S D, StateOk P₀ (c.kk k) S →
      OkAt G c k Df0 S D ∧ D₁ ≤ D → (∃ Φ, KQ.Sup S Φ) ∧ FH.F4.PTie S.P cp)
    (d : D17 (AFu rk X Cp) G P₀ c Pal) : K.K17 (AFu rk X Cp) G P₀ c Pal := by
  refine ⟨FH.QG.SH.field17, fun k Df0 _ _ => ?_, d.d17',
    fun k Df0 _ => FH.C8.shell17 fit slots (fun _ _ h => h.meas)⟩
  obtain ⟨D₁, hs⟩ := sup k Df0
  obtain ⟨Cb, -, hf⟩ := FH.F4.f8_of (P₀ := P₀)
  let ok := fun S D => OkAt G c k Df0 S D ∧ D₁ ≤ D
  have pot : ∀ S D, StateOk P₀ (c.kk k) S → ok S D → ∃ Φ, KQ.Sup S Φ :=
    fun S D hS ho => (hs S D hS ho).1
  have hf' := hf (c.kk k) ok cp hμ hcp pot (fun S D hS ho => (hs S D hS ho).2) Cb le_rfl
  have hi : KQ.In16 (AFu rk X Cp) P₀ (c.kk k) ok (KQ.GPr G c) Φ cper X.C₁ (|X.C₂| + 129 ^ 2 * |Cp| + 1) Cb := by
    refine ⟨pot, fun _ _ ho => ho.1.meas, ?_, KQ.p4_AFu, hf', ?_, ?_⟩
    · exact fun _ _ _ ho m hd hm hl => ⟨ho.1.g14 m hd hm hl, ho.1.pres⟩
    · exact fun S m hS => gp16_of p.gp S m (fun n => base_ok hk (hS n))
    · obtain ⟨C, m₀, h⟩ := p.pfx
      exact ⟨C, m₀, fun S D hS ho => h S D (base_ok hk hS) ⟨ho.1.g14, ho.1.pres, ho.1.meas⟩⟩
  exact ⟨cper, p.gp.1, max X.C₁ Cb, KQ.j16_tail (D₀ := D₁) (KQ.j16_of h0 h16 p.gp.1.le hi)⟩

/-- The direct shell construction consumes the selected record theorem.
    The earlier all-record D.8′ assertion is unnecessary. -/
theorem joint (fit : Pal.Fits P₀.B) (slots : 2 * (P₀.B^2 + 16) ≤ Pal.N)
    (hc : QG.SH.A.large ≤ c.Cra) (ht : c.hstar ≤ 1/1024)
    (hσ : 0 < P₀.σ) (hcP : ∃ qP, CPis c qP) (rec13 : K.Rec_13 A G P₀ c)
    (d : K.K17 A G P₀ c Pal) : JointD A G P₀ c Pal := by
  obtain ⟨k,hk,Df0,h14,h20,rest⟩ := QG.SH.partD_direct fit slots hc ht hσ hcP rec13
  obtain ⟨cper,hp,Cq,hj⟩ := d.j16 k Df0 hk h14
  obtain ⟨hpp,h17⟩ := rest cper hp Cq hj (d.d17' k Df0 hk h14) (d.shell17 k Df0 hk)
  have h17g := h17 d.field
  have hm : ∀ S D, OkAt G c k Df0 S D → DR.MeasOk S.Φ := fun _ _ h => h.meas
  have h16 := K.d16_of hm hp hj
  have a := K.asm19 P₀ c
  exact ⟨k,hk,Df0,h14,hpp,h17g,D_19g_of_citations hp hm h16 a.e157
    (a.d18 k hk) h17g (a.place k hk),h20⟩

/-- The remaining exposed-core estimate and palette must use a common threshold.
    The caller may supply a lower threshold on the parameters before t is chosen. -/
def PartK8 [FHGR.U.Item3] (T : Tl) (M : Model) (rk : RankRule) : Prop :=
  ∀ h : HC, ∃ e2D > 0, ∀ e2s, 0 < e2s → e2s ≤ e2D → ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, StdAt M Cs ps →
    ∃ (Pal : Palette) (Cp Csep str : ℝ), Pal.Fits F.X.P₀.B ∧ 2 * (F.X.P₀.B ^ 2 + 16) ≤ Pal.N ∧ 0 ≤ Cp ∧ 10 ≤ Csep ∧ 0 ≤ str ∧ str ≤ 16 ∧
      ∀ (s₀ : ℝ) (t₀ : Thr), ∃ t : Thr, ∀ d0 : ℝ,
        let X := XF F Cs ps
        let G := G14Exact rk M F h e2s (t₀.sup t) s₀ d0
        let A := AFu rk X Cp
        let c := dcK T F Cs ps Cp Csep str
        D17 A G X.P₀ c Pal

/-- D.13 (all residue classes) and D.16 (on a tail of each run) use a common
    marked potential. The output uses the proved shell and grid constructions. -/
theorem partK_of8 [FHGR.U.Item3] {T : Tl} {M : Model} {rk₀ : FH.B.RankRule}
    (model : Physical M) (ord : DT.Mirror.ModelChron M) (hT : T.Ok) (raw : QG.SH.A.large ≤ T.Cra) (star : ∀ x, T.hs x ≤ 1 / 1024)
    (it : ∀ F, FHGR.U.Adm3 F → R5.Itm T F)
    (bc : FHGR.U.W.PartBC rk₀ M) (r : FHGR.U.X.RestG9 (pull (FH.W.rkF rk₀)) M)
    (core : FHGR.U.X.CoreX (pull (FH.W.rkF rk₀)) M)
    (p : PartK8 T M (FH.W.rkF rk₀)) :
    ∀ h : HC, ∃ e2D > 0, ∀ e2s, 0 < e2s → e2s ≤ e2D → ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0, StdAt M Cs ps →
      ∃ (dc : DConst) (Pal : Palette) (Cp : ℝ), Fit T F dc ∧ FH.T.U.X.DIn (FH.W.rkF rk₀) M h e2s F Cs ps dc Pal Cp := by
  intro h
  let rk := FH.W.rkF rk₀
  obtain ⟨cp, hcp, e2, he2, h28⟩ := g28l_of (g14_core bc r core) h
  obtain ⟨e, he, H⟩ := p h
  refine ⟨min e e2, lt_min he he2, fun e2s h1 h2 F hF hτ Cs hCs ps hps hst => ?_⟩
  obtain ⟨Pal, Cp, Csep, str, p1, p2, c0, c10, s0, s16, hasm⟩ :=
    H e2s h1 (h2.trans (min_le_left _ _)) F hF hτ Cs hCs ps hps hst
  have hsame : SameQ rk M F (XF F Cs ps) Cp str :=
    Q.sameQ hT (it _ hF) hCs hps c0 c10 s0 s16 core.holZ
  obtain ⟨ts, hp⟩ := bc.pfx F hF hτ
  let c := dcK T F Cs ps Cp Csep str
  obtain ⟨a1,a2,a3,a4,a5,a6⟩ := K.dcK_ok hT (it F hF) Cs ps Cp c10 str
  refine ⟨c,Pal,Cp,a1,c0,a3,a4,a5,a2,hsame,
    fun _ => ⟨ts, fun q L μ m hL hq _ _ _ => model.direct hF hτ c0 hq.1 μ m L str hL⟩,
    fun s₀ => ?_⟩
  let X := XF F Cs ps
  obtain ⟨cb, hcb, htie⟩ := model.tie
  obtain ⟨tc, tie⟩ := htie F hF hτ
  obtain ⟨tp, pfx⟩ := selected_pfx bc r.ok r.pbd hF hτ s₀
  obtain ⟨tg, gp⟩ := selected_gp (c := c) h28 hcp (h2.trans (min_le_right _ _)) r.ok hF hτ
    (FHGR.U.W.c11_forms bc r.ok r.pbd).2.1
  obtain ⟨δ,hδ,crit⟩ := DT.d9_ready X.P₀ (show 0 ≤ c.cμ from hCs.le) hcb
  let t₀ := (ts.sup tc).sup (tp.sup (tg.sup (FH.T.tDf (1/δ))))
  obtain ⟨t, ht⟩ := hasm s₀ t₀
  refine ⟨t₀.sup t, fun d0 => ?_⟩
  have d17 := ht d0
  let G := G14Exact rk M F h e2s (t₀.sup t) s₀ d0
  have pd : Per (AFu rk X Cp) G X.P₀ c (selected rk M F h e2s (t₀.sup t) s₀) cp :=
    ⟨gp _ (fun _ hq => hq.left.right.right.left) d0,
      pfx _ (fun _ hq => hq.left.right.left) d0 e2s h X.P₀ c⟩
  have ta : DT.D9Tail (AFu rk X Cp) G X.P₀ c δ := by
    have bound : 1/δ ≤ (t₀.sup t).Df0 := (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    obtain ⟨D₁,tiny⟩ := eventual_small (P₀:=X.P₀) (c:=c) (F:=F)
      (rk:=rk) (M:=M) (h:=h) (e2s:=e2s) (s₀:=s₀) (d0:=d0) (Y:=DT.Mirror.Chron)
      hδ bound ord
    exact ⟨D₁,fun S D hs _ ht => tiny S D hs.toStateOk ht⟩
  have hk : KOk X.P₀ c c.k₀ := le_rfl
  have hK : 0 < X.P₀.K := (show 0 < (256 : ℕ) by decide).trans_le hF.x.kk.2.1
  refine joint p1 p2 raw (star _) (show 0 < X.P₀.σ from hF.x.g11.1) a6
    (to13 hK hk s0 s16 hCs.le pd hcb ?_ crit ta) (to17 p1 p2 hk s0 s16 hCs.le pd hcb ?_ d17)
  all_goals intro k Df0
  all_goals
    exact eventual_sup (t := t₀)
      (fun q hq μ L hL hi => (hp q hq.left.left μ L hL hi).2 _ le_rfl)
      (fun q hq => tie q hq.left.right)

end FH.R8
#print axioms FH.R8.joint
#print axioms FH.R8.partK_of8
