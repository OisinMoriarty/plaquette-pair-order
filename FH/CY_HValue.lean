/-
(C22) for the exact trace at real fields, with separation of marks and flags in the majorant.
FH.CN_Stages.stages_CN has the clause c22 only from TopC, which allows crossed flags and
is therefore not available; here the hypothesis is FH.HY.Maj on the lists of primitives.
The setup of the proof is that of FH.CN_Stages.
-/
import FH.CY_HTilt
import FH.CN_Stages
import FH.HY_S1
open MeasureTheory FH.C FH.PA  FH.HI
open FH.R6 hiding B1 C14 C40 C_10_6 Cv48 D0pos D0top D_hol D_ratio Dl Dl0 Dwt E0_le E0m E19 E19_le E19_le' E19_pos El GA_hol GA_le GA_marks GA_meas GA_meas0 GA_reads GA_real GAi_hol GAi_le GAi_meas GAi_reads GAi_real GAsum_meas I_reads KKtop Km NDle NI_le N_hol N_inner N_le Pre5 R50 S32 S_in4 V17 Vok Von al al0 book0 c19 c20 cV cV_ok card_le cells_in clus_ok clus_val conn32 conn_union dp dp0 dp_inr dum_ok e13 el_near elig_near eps0 expo fail_ok fail_reads gPow_ok' gp half hol_prod intK kE_union lam0 lamW lam_eq lam_succ lam_tail lam_up log2 mr4 mr5 near_sum new_B new_lab new_ok nums ofR_mul ofR_mul3 on_le part_ok plainQ pre6 res_hol res_le res_meas res_reads res_real s1Q side3 single_le sup_in tS_card tS_ne thr tr_ok tru_ok tt0 u_le un_meas wt wt_norm wum ze ze0
open FH.R6.CN
open FH.PB hiding stB prefTB prefB
open FHG hiding Fld C17
open FHGR.U FHGR.U.W
open FH.PF
open scoped ENNReal NNReal
set_option linter.all false
noncomputable section
namespace FH.CY.GT
open FH.PF.CN

theorem real_integral {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {E : Ω → ℂ}
    (hm : Measurable E) (he : ∀ ω, E ω = ((‖E ω‖ : ℝ) : ℂ)) {Z : ℝ≥0∞}
    (h : ∫⁻ ω, ‖E ω‖ₑ ∂ν = Z) : ∫ ω, E ω ∂ν = ((Z.toReal : ℝ) : ℂ) := by
  rw [integral_congr_ae (Filter.Eventually.of_forall he), integral_complex_ofReal,
    integral_norm_eq_lintegral_enorm hm.aestronglyMeasurable, h]

theorem real_bound {a t : ℝ} {Z : ℝ≥0∞} (hZ : Z ≠ ⊤)
    (h : Z + ‖(a : ℂ) - ((Z.toReal : ℝ) : ℂ)‖ₑ ≤ Z * FHG.er (Real.exp t)) :
    |a - Z.toReal| ≤ Z.toReal * (Real.exp t - 1) := by
  lift Z to ℝ≥0 using hZ
  rw [← Complex.ofReal_sub, ← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs] at h
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (Real.exp_pos _).le] at h'
  linarith

theorem slice_meas {M : PM} {mG : MeasurableSpace (ML M)} {g : ℝ} {E : M.Hist → ML M → ℂ}
    {K : ℝ≥0} (h : EO mG g E K) : Measurable fun ω => E ω ∅ :=
  h.meas.comp (measurable_id.prodMk measurable_const)

section weight
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool} {y : FHG.Fld}
  {U : Pot (pmC d J P hor)}

theorem real_expr (hy : y.hor = hor) (hs : |y.s| ≤ 1 / 2) {ω : HB d J}
    (h : (U.tot (FH.W.cx y) ω ∅).im = 0) :
    expr P hor y U ω ∅ = ((‖expr P hor y U ω ∅‖ : ℝ) : ℂ) := by
  have h0 : 0 ≤ FH.PD.wR P d J y ω.1 := mul_nonneg
    (Finset.prod_nonneg fun _ _ => FH.PD.taR_nn P d y hs _) (Real.exp_pos _).le
  have t : U.tot (FH.W.cx y) ω ∅ = (((U.tot (FH.W.cx y) ω ∅).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simpa using h)
  unfold expr
  rw [FH.PD.wT_wR P hor d J y hy, t, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_of_nonneg (mul_nonneg h0 (Real.exp_pos _).le)]

omit [NeZero d] in
theorem factor_pos (hs : |y.s| ≤ 1 / 8) (a : Ac d) : 0 < FH.PD.taR d y a := by
  cases a with
  | inr p => exact one_pos
  | inl e =>
    have hk : |FHG.skw y.hor e.1| ≤ 2 := by
      have h := (evo_mem.mp e.2)
      cases he : e.1 with
      | move x h' a b a' b' =>
        rw [he] at h
        exact FHG.skw_le y.hor x h' a b a' b' h.2
      | pin x a a' => simp [FHG.skw]
    have hm : |y.s * FHG.skw y.hor e.1| ≤ 1 / 4 := by
      rw [abs_mul]
      nlinarith [abs_nonneg y.s, abs_nonneg (FHG.skw y.hor e.1)]
    exact mul_pos (Real.exp_pos _) (by linarith [(abs_le.mp hm).1])

theorem positive (hy : y.hor = hor) (hs : |y.s| ≤ 1 / 8) {g : ℝ}
    (hm : Measurable fun ω => expr P hor y U ω ∅) {Z : ℝ≥0∞}
    (h : ∫⁻ ω, ‖expr P hor y U ω ∅‖ₑ ∂muB P J g ∅ = Z) : 0 < Z := by
  rw [pos_iff_ne_zero, ← h]
  intro h0
  rw [lintegral_eq_zero_iff hm.enorm] at h0
  have ne : ∀ ω : HB d J, ‖expr P hor y U ω ∅‖ₑ ≠ 0 := fun ω => by
    rw [Ne, enorm_eq_zero]
    unfold expr
    rw [FH.PD.wT_wR P hor d J y hy]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt ?_)) (Complex.exp_ne_zero _)
    exact mul_pos (Finset.prod_pos fun _ _ => factor_pos hs _) (Real.exp_pos _)
  have e : (muB P J g ∅ : Measure (HB d J)) Set.univ = 0 := by
    have := ae_iff.mp h0
    rwa [show {ω : HB d J | ¬ ‖expr P hor y U ω ∅‖ₑ = (0 : HB d J → ℝ≥0∞) ω} = Set.univ from
      Set.eq_univ_of_forall ne] at this
  have := FH.HY.static_low (d := d) (J := J) P g
  rw [e] at this
  exact absurd this (by norm_num)
end weight

set_option maxHeartbeats 3000000 in
/-- (C22) at a real field, from the majorant with separated marks and flags. -/
theorem value_of : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t4 : Fix3 → Thr},
    CstB6 Cf D cst t1 → FH.CN.CstLC D cst t1 → FH.CN.LCbrS D b cst rk t4 → ∀ Clow > 0, ∃ t : Fix3 → Thr, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) →
    ∀ (μ m S : ℝ) (i : ℕ) (g : ℝ), 1 ≤ S → InI (FH.P.modelP0 D) F q S μ → FHG.Sub (FH.P.modelP0 D) q.ε μ m → 0 ≤ g → g ≤ 1 → ∀ (d J : ℕ) [NeZero d] [NeZero J], Even d → Even J → 200 * FHG.Rj F q i ≤ d → 200 * FHG.Rj F q i ≤ J →
    (∀ k ≤ i, LC2 rk (FH.P.modelP D (prefB D b cst)) F q μ m k g (q.Λ + 1) 1 Clow) →
    ∀ k ≤ i + 1, ∀ y : FHG.Fld, ‖FH.W.cx y‖ ≤ (cq cst F q).del q.R₀ k →
    ∀ Zb : ℝ≥0∞, FH.HY.Maj (pmC d J (Pm' D F q μ m) y.hor)
      (Spn (famC (F0B b q.ε (Pm' D F q μ m) y.hor d J (cq cst F q).κ g))) g
      (FH.CY.GT.expr (Pm' D F q μ m) y.hor y (stB D b cst F q μ m d J y.hor g k).1) Zb
      (cq cst F q).r₀ ((cq cst F q).Rj q.R₀ (k - 1)) (cq cst F q).Ccl (cq cst F q).ccl →
    (∫⁻ ω, ‖FH.CY.GT.expr (Pm' D F q μ m) y.hor y (stB D b cst F q μ m d J y.hor g k).1 ω ∅‖ₑ
      ∂muB (Pm' D F q μ m) J g ∅) = Zb →
    0 < Zb ∧ Zb ≠ ⊤ ∧ |FH.P.ZexP D q.ε μ (2 * m) d J y g - Zb.toReal| ≤
      Zb.toReal * (Real.exp (Fintype.card (RC d J) *
        Real.exp (-((cq cst F q).lam q.R₀ k * 2 ^ k))) - 1) := by
  classical
  have A : ∀ Cv : ℝ, ∃ C₄₀ : ℝ, 1 ≤ Cv → _ := fun Cv => by
    by_cases hv : 1 ≤ Cv
    · obtain ⟨a, h⟩ := FH.R6.CN.pre6 Cv hv; exact ⟨a, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose Cf A using A
  refine ⟨fun Cv => max (Cf Cv) (69984 * Cv ^ 2), fun {_ D} hD {b cst rk t1 t4} h1 hLC h4 Clow hCl => ?_⟩
  obtain ⟨t2, h2⟩ := inpC hD h1 FH.SY.kerJ FH.SY.admJ
  obtain ⟨Cv, hv8, h1⟩ := h1
  have H := A Cv (by linarith)
  let lw : FH.C.Cst → FH.C.Cst := fun c => { c with Clow := Clow + 1 }
  let G : FH.C.Cst → Prop := fun c => c.Ok ∧ c.Cv = Cv ∧ Cf Cv ≤ c.C4
  let R : FH.C.Cst → ℝ := fun c => if h : G (lw c) then (H (lw c) c5 14 h.1 h.2.1 h.2.2).choose else 0
  let T : FH.C.Cst → ℝ := fun c => max (2 * c.C4) (max (2 * |c5|) (3 * (8 * |c5| * (Csh (lw c) + 1) + 16 * c.Cv)))
  refine ⟨fun F => ((t1 F).sup (t2 F)).sup ((t4 F).sup ⟨0, fun a b r e => max (R (cst F a b r e)) (T (cst F a b r e)), 1, one_pos⟩), fun F hF hτ q hq μ m S i g hS hi hs g0 g1 d J _ _ ed eJ hd hJ hl k hki y hy Zb hMaj hInt => ?_⟩
  obtain ⟨C4, h4', h1⟩ := h1 F hF hτ
  obtain ⟨⟨⟨c1, c2, c3⟩, e1, e2, -, -, -⟩, -⟩ := h1 q hq.left.left
  set c := cq cst F q with hcdef
  have hG : G (lw c) := ⟨⟨c1.c0, c1.k, c1.v, c1.K1, c1.r, c1.n, c1.P, c1.s, ⟨c1.pos.1, by positivity, c1.pos.2.2⟩⟩, c2, by show Cf Cv ≤ c.C4; rw [c3]; exact (le_max_left _ _).trans h4'⟩
  have hRT : max (R c) (T c) ≤ q.R₀ := hq.right.right.R.2
  have hR : R c ≤ q.R₀ := (le_max_left _ _).trans hRT
  have hT := (le_max_right _ _).trans hRT
  have hR' : R c = (H (lw c) c5 14 hG.1 hG.2.1 hG.2.2).choose := dif_pos hG
  obtain ⟨r1, H⟩ := (H (lw c) c5 14 hG.1 hG.2.1 hG.2.2).choose_spec
  rw [hR'] at hR
  have R1 : 1 ≤ q.R₀ := r1.trans hR
  have eR : ∀ k, c.Rj q.R₀ k = FHG.Rj F q k := fun k => by unfold FH.C.Cst.Rj FHG.Rj; rw [e1]
  have th : Th (lw c) c5 q.R₀ := ⟨R1, (le_max_left _ _).trans hT, (le_max_left _ _).trans ((le_max_right _ _).trans hT), (le_max_right _ _).trans ((le_max_right _ _).trans hT)⟩
  obtain ⟨md, inp⟩ := h2 F hF hτ q hq.left.left hq.left.right μ m S i g hS hi hs g0 g1 d J y.hor ed eJ hd hJ
  have lcp := h4 Clow hCl F hF hτ q hq.right.left (hLC F hF hτ q hq.left.left) μ m S i g hS hi hs g0 g1 d J y.hor ed eJ hd hJ hl
  have ne0 : ∀ a, ((famC (F0B b q.ε (Pm' D F q μ m) y.hor d J c.κ g)).lab a).S.Nonempty := fun a => (inp.ok a).conn.1
  have per : 200 * (lw c).Rj q.R₀ i ≤ (pmC d J (Pm' D F q μ m) y.hor).per := by
    show 200 * c.Rj q.R₀ i ≤ min (d : ℝ) (J : ℝ)
    rw [eR]; exact le_min hd hJ
  have LL : ∀ k ≤ i, LCrS (pmC d J (Pm' D F q μ m) y.hor) (Spn (famC (F0B b q.ε (Pm' D F q μ m) y.hor d J c.κ g))) g ((lw c).Rj q.R₀ k) (stage (lw c) q.R₀ (famC (F0B b q.ε (Pm' D F q μ m) y.hor d J c.κ g)) k).1 (lw c).r₀ (lw c).K (lw c).Ccl (lw c).ccl (lw c).Clow :=
    fun k hk => by rw [stage_low]; exact lcp k hk
  have pre := H q.R₀ hR (pmC d J (Pm' D F q μ m) y.hor) (mGB d J) KiB g agB (famC (F0B b q.ε (Pm' D F q μ m) y.hor d J c.κ g)) (Spn (famC (F0B b q.ε (Pm' D F q μ m) y.hor d J c.κ g))) i (md.lw (Clow + 1)) (spn_ok _ ne0) (inp.lw (Clow + 1)) (fun a => FH.CN.spn_lokS _ (fun a => inp.flag a) a) per LL
  have pr : Pre5 (mGB d J) (Spn (famC (F0B b q.ε (Pm' D F q μ m) y.hor d J c.κ g))) agB c q.R₀ k (stB D b cst F q μ m d J y.hor g k).1 (stB D b cst F q μ m d J y.hor g k).2 := by
    have := pre k hki; rw [stage_low] at this
    exact ⟨this.lab, this.pot, this.c17, this.B, this.okm⟩
  have ri : 1 ≤ FHG.Rj F q i := by rw [← eR]; exact one_le_mul_of_one_le_of_one_le R1 (one_le_pow₀ (by linarith [c1.r.1]))
  have d4 : 4 ≤ d := by have : (4:ℝ) ≤ d := by linarith
                        exact_mod_cast this
  have h69 : 69984 * (lw c).Cv ^ 2 ≤ (lw c).C4 := by show 69984 * c.Cv ^ 2 ≤ c.C4; rw [c2, c3]; exact (le_max_right _ _).trans h4'
  have tr := FH.PF.CN.trace_all hD b hq.left.left.e.1 (Pm' D F q μ m) hτ y.hor ed d4 hG.1 th h69 (md.lw (Clow + 1)) (spn_ok _ ne0) i per LL (fun k hk => pre k (hk.trans (Nat.le_succ i))) hki (y := y) rfl hy
  have hN : ∀ a, ((stB D b cst F q μ m d J y.hor g k).1.sup a).Nonempty := FH.PF.CN.stage_ne md c1 R1 _ k
  have m5 := md5C (P := Pm' D F q μ m) (d := d) (J := J) (hτ ▸ hD.τpos.le : 0 ≤ F.X.P₀.τ) y.hor g0 g1 c1.s.2.2
  have h2C : 2 * c.C4 ≤ q.R₀ := th.h2
  obtain ⟨⟨K, hE⟩, hS'⟩ := FH.PF.CN.abs_pre md c1 R1 h2C pr hN m5 hy
  have tr' : Zrep (stB D b cst F q μ m d J y.hor g k).1 (stB D b cst F q μ m d J y.hor g k).2 (FH.W.cx y) = ((FH.P.ZexP D q.ε μ (2 * m) d J y g : ℝ) : ℂ) := by
    have e := tr; rw [stage_low] at e; exact e
  have hs8 : |y.s| ≤ 1 / 8 := by
    have h : ‖FH.W.cx y 3‖ ≤ 1 / 8 := (norm_le_pi_norm _ 3).trans (hy.trans ((FH.PF.CN.dl0 c1 R1 k).trans c1.s.2.2))
    have e : FH.W.cx y 3 = ((y.s : ℝ) : ℂ) := rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs] at h; exact h
  have hs' : |y.s| ≤ 1 / 2 := by linarith
  have fin : Zb ≠ ⊤ := by
    rw [← hInt]
    exact ((hE.bd ∅).trans_lt ENNReal.coe_lt_top).ne
  rw [FH.CY.GT.eq_expr] at hMaj
  have k1 : c.Ccl ≤ c.κ := by linarith [c1.k, le_max_left c.Ccl 0]
  have k2 : c.c₀ ≤ c.ccl := by linarith [c1.c0.1, c1.c0.2]
  have hs := FH.HY.sum_le md (spn_ok _ ne0) c1 R1 h2C pr hN m5 hy k1 k2 hMaj
  have hE' := hE
  rw [← FH.CY.GT.eq_expr] at hE'
  have m1 := slice_meas hE'
  have ez : FH.C.Zper (pmC d J (Pm' D F q μ m) y.hor) g
      (stB D b cst F q μ m d J y.hor g k).1 (FH.W.cx y) = ((Zb.toReal : ℝ) : ℂ) := by
    refine real_integral m1 (fun ω => real_expr (P := Pm' D F q μ m) rfl hs' ?_) hInt
    have s := (FH.PF.CN.val_sum c1 R1 pr.c17 pr.pot hN hy ω ∅).of_norm
    have ey : (fun i => ((![y.b1, y.b2, y.v, y.s] i : ℝ) : ℂ) : FH.C.Fld) = FH.W.cx y := by
      funext i; fin_cases i <;> rfl
    show (∑' a, (stB D b cst F q μ m d J y.hor g k).1.val a ω ∅ _).im = 0
    rw [Complex.im_tsum s, ← ey]
    simp only [(pr.pot _).2.2.2.2.1]
    exact tsum_zero
  refine ⟨positive rfl hs8 m1 hInt, fin, ?_⟩
  rw [tr', ez] at hs
  exact real_bound fin hs
#print axioms value_of
end FH.CY.GT
