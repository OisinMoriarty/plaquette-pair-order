/-
FH.W13L_RestT. The nonempty lists in the localized norm, on the RETAINED histories T = NP.General.chosen 0 d J (simple
clocks, no free pin; full measure for every law at rate zero). The input is the stage OUTPUT at N (`TopT`), every clause
for the histories in T only; `Earlier` does not occur. `TopT.of_inv` obtains it from the induction of W13L_Stages on
the retained model. CONDITIONAL on `Pre5` on the retained model (`NP.Part.Cover.prior` gives it from (LC_j), j < N) and
on (C25) at N (`FH.HY.TopR`, Theorem G.10).
-/
import FH.W13L_Rest
import FH.W13L_Keep
import FH.Clip_NP_Spin_Start
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W13.L.Phys
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C
open FH.C86Z FH.C86Z.Physical FH.W13.Phys
open FH.B86A (liftA lifted)
open FH.RiskH.NP.Part (keep pot fam agrees Cover)
open FH.RiskH.NP.General (chosen good)
local notation "er" => ENNReal.ofReal
attribute [local instance] Wt.loc

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {P : Params}
  {d J : ℕ} [NeZero d] [NeZero J] {U T E : Type} [Fintype U] [Nonempty U] [Fintype T] [Fintype E]
  {c : Cst} {A R₀ : ℝ} {r : Readout J (U × T)} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {B : ℝ}
  {h : ℕ → ℝ} {N : ℕ}

/-- the model on the retained histories -/
abbrev Mt (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] : PM := keep (pmC d J P hor) (chosen 0 d J)
/-- the marks that occur -/
abbrev okF (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) :=
  Spn (M := pmC d J P hor) (famC (F0B b ε P hor d J c.κ 0))

/-- the output of the recursion at the top stage N, on the retained histories -/
structure TopT (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
    (c : Cst) (A R₀ : ℝ) (r : Readout J (U × T)) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)
    (h : ℕ → ℝ) (N : ℕ) : Prop where
  mod : ∃ C₅, Mod6 (Mt P hor d J) (mGB d J) (FH.RiskH.NP.Part.moves (pmC d J P hor) (chosen 0 d J) KiB) (okF b ε P hor d J c) 0
    (agrees (pmC d J P hor) (chosen 0 d J) agB) (CN.thin c A) C₅ R₀ ∧ CN.ThU (CN.thin c A) C₅ R₀
  okc : OkC (M := pmC d J P hor) (okF b ε P hor d J c)
  decay : c.Rj R₀ N ^ c.ν ≤ (c.lam R₀ N - h N) * 2^N
  pot : ∀ γ ∈ chosen 0 d J, ∀ G, ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ G).nm ≤ vol d J
  bound : ∀ a, 0 ≤ (liftA (h N) ((stage c R₀ (init b ε P hor d J c.κ) N).2.lab a)).A ∧
    ∀ᵐ θ ∂((stage c R₀ (init b ε P hor d J c.κ) N).2.lab a).π₀, ∀ s : ((stage c R₀ (init b ε P hor d J c.κ) N).2.lab a).Smp,
      (∀ i, FH.R5.TCl (((stage c R₀ (init b ε P hor d J c.κ) N).2.lab a).x i) (((stage c R₀ (init b ε P hor d J c.κ) N).2.lab a).r i) (s i)) →
      ∀ γ ∈ chosen 0 d J, ∀ G, (((Junction.famJN b ε P hor d J c R₀ r ρ τ N).lab a).val γ G θ s).nm ≤
        (liftA (h N) ((stage c R₀ (init b ε P hor d J c.κ) N).2.lab a)).A *
          Real.exp (-((c.κ-1/2) * (pmC d J P hor).kE (((stage c R₀ (init b ε P hor d J c.κ) N).2.lab a).marks θ))) *
          ((stage c R₀ (init b ε P hor d J c.κ) N).2.lab a).ind γ G s
  legal : ∀ a, ∀ γ ∈ chosen 0 d J, ∀ G θ s, ((Junction.famJN b ε P hor d J c R₀ r ρ τ N).lab a).val γ G θ s ≠ 0 →
    okF b ε P hor d J c ((stage c R₀ (init b ε P hor d J c.κ) N).2.lab a).S (((stage c R₀ (init b ε P hor d J c.κ) N).2.lab a).marks θ) ∧
    CN.MSep (pmC d J P hor) (((stage c R₀ (init b ε P hor d J c.κ) N).2.lab a).marks θ) ((stage c R₀ (init b ε P hor d J c.κ) N).2.lab a).x
      ((stage c R₀ (init b ε P hor d J c.κ) N).2.lab a).r

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
/-- **The nonempty lists, on the retained histories.** -/
theorem restT (hc : c.Ok) (hA : 0 ≤ A) (hτ : 0 ≤ P.τ) (hμ : |P.μ| ≤ 1) (hp : LProbes b ε hor d J r ρ τ B)
    (o : TopT b ε P hor d J c A R₀ r ρ τ h N)
    (p : FH.R6.CN.Pre5 (M := Mt P hor d J) (mGB d J) (okF b ε P hor d J c) (agrees (pmC d J P hor) (chosen 0 d J) agB) (CN.thin c A) R₀ N
      (pot (chosen 0 d J) (stage c R₀ (init b ε P hor d J c.κ) N).1) (fam (chosen 0 d J) (stage c R₀ (init b ε P hor d J c.κ) N).2))
    (top : FH.HY.TopR (pmC d J P hor) (okF b ε P hor d J c) 0 (stage c R₀ (init b ε P hor d J c.κ) N).1
      c.r₀ (c.Rj R₀ (N-1)) c.Ccl c.ccl) :
    (Junction.allJ b ε P hor d J c R₀ r ρ τ N - Interface.effJ b ε P hor d J c R₀ r ρ τ N).nm ≤
      KR B (vol d J) * Real.exp (FH.HY.Cm P.τ + 2) * (Real.exp (vol d J * Real.exp (-((c.lam R₀ N - h N) * 2^N))) - 1) *
        Interface.Zeff b ε P hor d J c R₀ N := by
  obtain ⟨C₅,hMt,hth⟩ := o.mod
  have cov : Cover (pmC d J P hor) 0 (chosen 0 d J) (good 0) := FH.RiskH.NP.General.cover 0 d J P hor
  let M := Mt P hor d J
  letI mG : MeasurableSpace (ML M) := mGB d J
  let ok := okF b ε P hor d J c
  let c' := CN.thin c A
  have hc' : c'.Ok := CN.thin_ok hc hA
  let Φ₀ := (stage c R₀ (init b ε P hor d J c.κ) N).1
  let Φ : Pot M := pot (chosen 0 d J) Φ₀
  let F : Fam M 0 := fam (chosen 0 d J) (stage c R₀ (init b ε P hor d J c.κ) N).2
  let V : ℝ := vol d J
  have V4 : 4 ≤ V := vol4
  have V0 : 0 < V := by linarith
  have h1 := hth.h1
  have h2 : 2 * c'.C4 ≤ R₀ := hth.h2
  have md : FH.PF.Md5 M mG 0 (agrees (pmC d J P hor) (chosen 0 d J) agB) c'.ys :=
    FH.RiskH.NP.Part.md cov.ms (FH.PF.md5C hτ hor le_rfl zero_le_one hc'.s.2.2) (FH.RiskH.NP.General.cut le_rfl)
  have hN : ∀ a, (Φ.sup a).Nonempty := by
    have := FH.PF.CN.stage_ne hMt hc' h1 (fam (chosen 0 d J) (init b ε P hor d J c.κ)) N
    rw [cov.stage, stage_thin] at this
    exact this
  have n0 : ‖(0:FH.C.Fld)‖ ≤ c'.del R₀ N := by rw [norm_zero]; exact (FH.PF.del_pos hc' h1 N).le
  have tb : ∀ ω G, |(Φ.tot 0 ω G).re| ≤ V := fun ω G =>
    (Complex.abs_re_le_norm _).trans (FH.PF.CN.tot_bd hc' h1 h2 p.c17 p.pot hN n0 ω G)
  have tu : ∀ ω G, Φ.tot 0 ω G = Φ.on Finset.univ 0 ω G := fun ω G => FH.PF.CN.tot_on hN 0 ω G
  let E0 : M.Hist → ML M → ℂ := fun ω G => M.w 0 ω * Complex.exp (Φ.tot 0 ω G)
  have w0 : ∀ ω, M.w 0 ω = 1 := fun ω => FH.HY.w_0 (J := J) P hor ω.1.1
  have en : ∀ ω G, ‖E0 ω G‖ₑ = er (Real.exp (Φ.tot 0 ω G).re) := fun ω G => by
    show ‖M.w 0 ω * _‖ₑ = _
    rw [w0, one_mul, ← ofReal_norm, Complex.norm_exp]
  obtain ⟨⟨K0,hE0⟩,-⟩ := FH.PF.CN.abs_pre hMt hc' h1 h2 p hN md n0
  have mE : ∀ G, Measurable fun ω => ‖E0 ω G‖ₑ := fun G => (hE0.meas.comp (measurable_id.prodMk measurable_const)).enorm
  have Zlow : er (Real.exp (-V)) ≤ FH.HY.Z00 M 0 Φ := by
    calc er (Real.exp (-V)) ≤ er (Real.exp (-V)) * M.mu 0 ∅ Set.univ := le_mul_of_one_le_right' (FH.RiskH.NP.Spin.full cov (FH.HY.static_low (d := d) (J := J) P 0))
      _ = ∫⁻ ω, er (Real.exp (-V)) ∂M.mu 0 ∅ := (lintegral_const _).symm
      _ ≤ _ := lintegral_mono fun ω => by
        show _ ≤ ‖E0 ω ∅‖ₑ
        rw [en]; exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [(abs_le.1 (tb ω ∅)).1]))
  have Zt : FH.HY.Z00 M 0 Φ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hE0.bd ∅)
  let Cm := FH.HY.Cm P.τ
  have Cm0 : 0 ≤ Cm := by show 0 ≤ FH.HY.Cm P.τ; unfold FH.HY.Cm; positivity
  have cV : (d:ℝ)^2 * J ≤ V := by
    have e : (Fintype.card (Pl d) : ℝ) = d^2 := by
      simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]; push_cast; ring
    have := vol_eq (d := d) (J := J)
    rw [e] at this
    have q : (0:ℝ) ≤ d^2 * J := by positivity
    show _ ≤ vol d J
    linarith
  have mom : ∀ G, (∃ X, ok X G) → ∫⁻ ω, ‖E0 ω G‖ₑ * er (Real.exp (FH.HY.KK ω.1.1)) ∂M.mu 0 G ≤ FH.HY.Z00 M 0 Φ * er (Real.exp ((Cm + 2) * V)) := fun G _ => by
    calc _ ≤ ∫⁻ ω, er (Real.exp V) * er (Real.exp (FH.HY.KK ω.1.1)) ∂M.mu 0 G := lintegral_mono fun ω => by
          dsimp only; rw [en]; exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (abs_le.1 (tb ω G)).2)) _
      _ = er (Real.exp V) * ∫⁻ ω, er (Real.exp (FH.HY.KK ω.1.1)) ∂M.mu 0 G := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ er (Real.exp V) * er (Real.exp (Cm * V)) := by
          refine mul_le_mul_left' (((FH.RiskH.Part.lint_le cov.ms ((pmC d J P hor).mu 0 G) (fun ω => er (Real.exp (FH.HY.KK ω.1)))).trans (FH.HY.mom_all (d := d) (J := J) hτ hμ le_rfl zero_le_one G)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))) _
          exact mul_le_mul_of_nonneg_left cV Cm0
      _ = er (Real.exp (-V)) * er (Real.exp ((Cm + 2) * V)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := mul_le_mul_right' Zlow _
  have KR0 : 0 < KR B V := by have := hp.one; unfold KR; positivity
  let E1 : M.Hist → ML M → ℂ := fun ω G => ((KR B V * Real.exp (FH.HY.KK ω.1.1 / V) * Real.exp (Φ.tot 0 ω G).re : ℝ) : ℂ)
  have e1 : ∀ ω G, ‖E1 ω G‖ₑ = er (KR B V * Real.exp (FH.HY.KK ω.1.1 / V) * Real.exp (Φ.tot 0 ω G).re) := fun ω G => by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have cc := hc.c0
  have H1 := FH.HY.holder_maj hMt (E₀ := E0) (E := E1) (a := Real.log (KR B V)) (ϑ := 1/V) (by linarith [hc.pos.2.2.1]) (FH.RiskH.NP.Spin.top cov top)
    (by linarith [cc.1,cc.2]) mE (K := fun ω => FH.HY.KK ω.1.1) (FH.HY.KK_m.comp (measurable_subtype_coe.comp measurable_subtype_coe)) mom (by positivity)
    (by rw [div_le_div_iff₀ V0 (by norm_num)]; linarith) fun ω G => by
      rw [e1, en, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_log KR0]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [one_div, inv_mul_eq_div]; ring
  have H2 := Maj.tilt (s := 1/2) H1
  let Zb := FH.HY.Z00 M 0 Φ * er (Real.exp (Real.log (KR B V) + 1/V * ((Cm+2)*V)))
  have Zbt : Zb ≠ ⊤ := ENNReal.mul_ne_top Zt ENNReal.ofReal_ne_top
  have sl := (FH.B86S.slack_ok hc).2
  have hr : ∀ a i, c.r₀ ≤ (F.lab a).r i ∧ (F.lab a).r i ≤ c.Rj R₀ (N - 1) := fun a i => by
    obtain ⟨r1, r2⟩ := (p.lab a).2.2.2.2.2 i
    refine ⟨r1, r2.trans ?_⟩
    have ϱ := hc'.r.2.2.1
    show c'.Rj R₀ N / c'.ϱ ≤ c'.Rj R₀ (N-1)
    cases N with
    | zero => exact div_le_self (Rj0 hc' h1 0).le (by linarith)
    | succ n => rw [Nat.add_sub_cancel, div_le_iff₀ (by linarith)]; unfold Cst.Rj; rw [pow_succ]; linarith
  have κ0 : 0 ≤ c'.κ := by linarith [hc'.k, le_max_right c'.Ccl 0]
  have tl := fun a => FH.PF.TL.of5 κ0 (p.lab a).1 (hr a) n0
  let AA : F.ι → ℝ := fun a => (liftA (h N) (F.lab a)).A
  have bb := FH.PF.bk_sum (F := lifted (h N) F) (c := c) (lam := c.lam R₀ N - h N) (by
      have hd := o.decay
      have q : (0:ℝ) < 2^N := by positivity
      exact nonneg_of_mul_nonneg_left ((Real.rpow_nonneg (Rj0 hc' h1 N).le _).trans hd) q) (FH.B86A.siteBound (h N) p.B)
    (m₀ := 2^N) (fun a => by exact_mod_cast (p.lab a).2.1) (fun a => (o.bound a).1) fun a => (p.lab a).1.conn.1
  let l : ∀ n : ℕ, (Fin n → F.ι) → Jet (Coord (U × T) (Pl d) E) := fun n => Junction.listJ b ε P hor d J c R₀ r ρ τ N
  have one : ∀ n X, er (l n X).nm ≤ Zb * ∏ i, er ((liftA (h N) (F.lab (X i))).book c.c₀) := by
    intro n X
    show er (Junction.listJ b ε P hor d J c R₀ r ρ τ N X).nm ≤ _
    unfold Junction.listJ
    split_ifs with hd
    · refine (er_intJ _ _).trans ((lintegral_mono fun θ => er_intJ _ _).trans ?_)
      refine list_keep (M := pmC d J P hor) cov hMt o.okc (y := 0) (κ := c'.κ) (κ' := c.κ - 1/2) (c₀ := c.c₀) H2 (fun G => ?_) md.ev.fin
        (by linarith [hc.pos.2.2.1]) (by linarith) cc.2 (fun i => tl (X i)) (fun i k hik => hd hik)
        (fun i => ((Junction.famJN b ε P hor d J c R₀ r ρ τ N).lab (X i)).val) (fun i => AA (X i)) (fun i => (o.bound (X i)).1)
        (fun i => (o.bound (X i)).2) (fun i k => ?_) (fun i => o.legal (X i))
        (fun γ G => Interface.wholeJ d J r ρ γ * expJ ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ G)) (fun G hG => ?_)
      · refine measurable_const.mul ?_ |>.enorm
        refine Complex.measurable_ofReal.comp ((measurable_const.mul (Real.measurable_exp.comp ((FH.HY.KK_m.comp (measurable_subtype_coe.comp measurable_subtype_coe)).div_const _))).mul ?_)
        have m := mE G
        simp only [en] at m
        have m' := m.ennreal_toReal
        simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using m'
      · exact tri_keep (p.lab (X i)).1 k
      · obtain ⟨Y,hY⟩ := hG
        filter_upwards [RQ.ae_val cov.ms (weight_pt (P := P) (c := c) (R₀ := R₀) (τ := τ) (N := N) hp G (by exact_mod_cast spn_units hY)
          ((cov.mu G).mono fun γ hγ => o.pot γ hγ G))] with ω hω
        rw [enorm_mul, e1, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        have t : (Φ.tot 0 ω G).re = ((Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 ω.1 G).re := congrArg Complex.re (tu ω G)
        rw [t]
        exact ENNReal.ofReal_le_ofReal hω
    · rw [Jet.nm_zero, ENNReal.ofReal_zero]; exact zero_le _
  have fin := lists_nm l (fun a => er ((liftA (h N) (F.lab a)).book c.c₀)) Zbt (by positivity) bb one
  have e0 : sumJ (l 0) = Interface.effJ b ε P hor d J c R₀ r ρ τ N := by
    have q : ∀ X : Fin 0 → F.ι, l 0 X = Interface.effJ b ε P hor d J c R₀ r ρ τ N := by
      intro X
      show Junction.listJ b ε P hor d J c R₀ r ρ τ N X = _
      unfold Junction.listJ
      have hp0 : Pairwise fun i j : Fin 0 => Disjoint ((Junction.famN b ε P hor d J c R₀ N).lab (X i)).S ((Junction.famN b ε P hor d J c R₀ N).lab (X j)).S := fun i => i.elim0
      rw [if_pos hp0]
      ext u
      unfold intJ
      rw [Measure.pi_of_empty, integral_dirac]
      show ∫ γ, Junction.listF b ε P hor d J c R₀ r ρ τ N X _ γ u ∂_ = _
      unfold Junction.listF Interface.effJ intJ Junction.marksOf
      simp
    ext u
    show ∑' X, l 0 X u = _
    simp only [q]
    rw [tsum_eq_single default fun X hX => absurd (Subsingleton.elim X default) hX]
  have za : FH.HY.Z00 M 0 Φ = er (Interface.Zeff b ε P hor d J c R₀ N) := by
    have e2 : Interface.Zeff b ε P hor d J c R₀ N = ∫ ω : M.Hist, Real.exp (Φ.tot 0 ω ∅).re ∂M.mu 0 ∅ := by
      have q := (FH.RiskH.Part.int_val cov.ms (cov.mu ∅) fun ω : HB d J => ((Real.exp ((Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 ω ∅).re : ℝ) : ℂ)).symm
      have q1 := (integral_complex_ofReal (μ := (pmC d J P hor).mu 0 ∅) (f := fun ω : HB d J => Real.exp ((Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 ω ∅).re)).symm.trans
        (q.trans (integral_complex_ofReal (f := fun ω : M.Hist => Real.exp ((Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 ω.1 ∅).re)))
      refine (Complex.ofReal_injective q1).trans (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_))
      exact congrArg (fun z : ℂ => Real.exp z.re) (tu ω ∅).symm
    rw [e2]
    have m := mE ∅
    simp only [en] at m
    have m' : Measurable fun ω => Real.exp (Φ.tot 0 ω ∅).re := by
      have := m.ennreal_toReal
      simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using this
    have z : FH.HY.Z00 M 0 Φ = ∫⁻ ω, er (Real.exp (Φ.tot 0 ω ∅).re) ∂M.mu 0 ∅ := lintegral_congr fun ω => en ω ∅
    rw [z] at Zt ⊢
    refine (ofReal_integral_eq_lintegral_ofReal ⟨m'.aestronglyMeasurable,?_⟩ (ae_of_all _ fun ω => (Real.exp_pos _).le)).symm
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => (Real.exp_pos _).le)).2 (lt_top_iff_ne_top.2 Zt)
  have Ze0 : 0 ≤ Interface.Zeff b ε P hor d J c R₀ N := integral_nonneg fun _ => (Real.exp_pos _).le
  rw [e0] at fin
  change er (Junction.allJ b ε P hor d J c R₀ r ρ τ N - Interface.effJ b ε P hor d J c R₀ r ρ τ N).nm ≤ _ at fin
  have ex0 : 0 ≤ Real.exp (V * Real.exp (-((c.lam R₀ N - h N) * 2^N))) - 1 := by
    have := Real.add_one_le_exp (V * Real.exp (-((c.lam R₀ N - h N) * 2^N)))
    have : 0 ≤ V * Real.exp (-((c.lam R₀ N - h N) * 2^N)) := by positivity
    linarith
  have lg : Real.exp (Real.log (KR B V) + 1/V * ((Cm+2)*V)) = KR B V * Real.exp (Cm+2) := by
    rw [Real.exp_add, Real.exp_log KR0]; congr 2; field_simp
  have f2 : er (Junction.allJ b ε P hor d J c R₀ r ρ τ N - Interface.effJ b ε P hor d J c R₀ r ρ τ N).nm ≤
      er (KR B V * Real.exp (Cm+2) * (Real.exp (V * Real.exp (-((c.lam R₀ N - h N) * 2^N))) - 1) * Interface.Zeff b ε P hor d J c R₀ N) := by
    refine fin.trans (le_of_eq ?_)
    show FH.HY.Z00 M 0 Φ * er (Real.exp (Real.log (KR B V) + 1/V * ((Cm+2)*V))) *
      er (Real.exp (V * Real.exp (-((c.lam R₀ N - h N) * 2^N))) - 1) = _
    rw [za, lg, ← ENNReal.ofReal_mul Ze0, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 f2

#print axioms restT
end FH.W13.L.Phys
