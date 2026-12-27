/-
FH.W13L_Rest. The nonempty lists in the localized norm, for the actual torus model (v27 l. 2290). All lists minus the
empty one cost at most a power of the volume times (exp (V e^{-(λ_N - h_N) 2^N}) - 1) times Z_per. CONDITIONAL on
two scalar inputs at the top stage N: the comparison (C25) (`FH.HY.TopR`, Theorem G.10) and the class `Pre5` of the
state at N. The probe condition is asked for each readout alone, so the number of readouts does not enter.
-/
import FH.W13L_Count
import FH.W13_Junction
import FH.HY_S1
import FH.PF_Md
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W13.L.Phys
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C
open FH.C86Z FH.C86Z.Physical FH.W13.Phys
open FH.B86A (liftA lifted)
local notation "er" => ENNReal.ofReal
attribute [local instance] Wt.loc

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {P : Params}
  {d J : ℕ} [NeZero d] [NeZero J] {U T E : Type} [Fintype U] [Nonempty U] [Fintype T] [Fintype E]
  {c : Cst} {A R₀ : ℝ} {r : Readout J (U × T)} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {B : ℝ}
  {h : ℕ → ℝ} {N : ℕ}

/-- number of space-time cells -/
abbrev vol (d J : ℕ) [NeZero d] [NeZero J] : ℝ := Fintype.card (RC d J)

theorem vol_eq : vol d J = 4 * (Fintype.card (Pl d) * J) := by
  show ((Fintype.card ((Pl d × Fin J) × Option (Fin 3)) : ℕ) : ℝ) = _
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]; push_cast; ring

theorem vol4 : 4 ≤ vol d J := by
  rw [vol_eq]
  have a : (1:ℝ) ≤ Fintype.card (Pl d) := by exact_mod_cast Fintype.card_pos
  have b : (1:ℝ) ≤ J := by exact_mod_cast NeZero.one_le
  nlinarith

/-- the polynomial price -/
def KR (B V : ℝ) : ℝ := (3 * Real.exp 1)^2 * (8*B)^4 * (24 * Real.exp 1 * 768) * V^12

theorem four_le {x V : ℝ} (hx : 0 ≤ x) (hV : 1 ≤ V) : (1+x)^4 ≤ 24 * Real.exp 1 * V^4 * Real.exp (x/V) := by
  have v0 : 0 < V := by linarith
  have h1 : (1+x)^4 ≤ V^4 * (1 + x/V)^4 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    rw [mul_add, mul_div_cancel₀ _ v0.ne']; linarith
  have h2 : (1+x/V)^4 ≤ 24 * Real.exp (1+x/V) := by
    have := Real.pow_div_factorial_le_exp (1+x/V) (by positivity) 4
    rw [div_le_iff₀ (by positivity)] at this
    simpa [Nat.factorial, mul_comm] using this
  rw [Real.exp_add] at h2
  calc _ ≤ V^4 * (1+x/V)^4 := h1
    _ ≤ V^4 * (24 * (Real.exp 1 * Real.exp (x/V))) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

theorem exp4 : Real.exp 1 ≤ 4 := by
  have h := Real.one_sub_le_exp_neg (1/2)
  have e : Real.exp (-(1/2:ℝ)) * Real.exp (-(1/2)) * Real.exp 1 = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have k : (1/4:ℝ) ≤ Real.exp (-(1/2)) * Real.exp (-(1/2)) := by nlinarith
  nlinarith [Real.exp_pos 1]

theorem four_half {k : ℝ} (hk : 0 ≤ k) : (1+k)^4 ≤ 768 * Real.exp (1/2 * k) := by
  have h2 := Real.pow_div_factorial_le_exp ((1+k)/2) (by positivity) 4
  rw [div_le_iff₀ (by positivity)] at h2
  have e : Real.exp ((1+k)/2) ≤ 2 * Real.exp (1/2*k) := by
    rw [show (1+k)/2 = 1/2 + 1/2*k by ring, Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h1 : Real.exp (1/2) * Real.exp (1/2) ≤ 2*2 := by
      rw [← Real.exp_add]; norm_num; exact exp4
    nlinarith [Real.exp_pos (1/2 : ℝ)]
  have f : ((4:ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [f] at h2
  have : (1+k)^4 = 16 * ((1+k)/2)^4 := by ring
  rw [this]
  nlinarith

/-- the zero coefficient of the potential is the scalar potential, for all marks -/
theorem pot_zero (γ : HB d J) (G) :
    Jet.zeroProbe ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ G) =
      (Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ G := by
  unfold PotJ.on
  rw [FH.C86Z.zero_sumJ]
  unfold Pot.on
  refine tsum_congr fun a => ?_
  unfold PotJ.read
  split
  · exact map_zero _
  · exact (torus_proj b ε P hor d J c.κ r ρ τ c R₀ N).1 a γ G

theorem pot_nm (o : Output b ε P hor d J c A R₀ r ρ τ h N) (γ : HB d J) (G) :
    ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ G).nm ≤ vol d J := by
  obtain ⟨C₅,S⟩ := o.scal
  have s := (o.inv N le_rfl).site
  have h1 := (Site.on (M := pmC d J P hor) s Finset.univ γ G).1
  refine h1.trans ((mul_le_mul_of_nonneg_left (S.small N) (Nat.cast_nonneg _)).trans (le_of_eq ?_))
  rw [mul_one, Finset.card_univ]; rfl

/-- the jet of the whole weight, almost everywhere -/
theorem weight_pt (hp : LProbes b ε hor d J r ρ τ B)
    (G : Finset (MkB d J)) (hu : ((unB G).length : ℝ) ≤ (pmC d J P hor).kE G)
    (hb : ∀ᵐ γ : HB d J ∂muB P J 0 G, ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ G).nm ≤ vol d J) :
    ∀ᵐ γ : HB d J ∂muB P J 0 G,
      (Interface.wholeJ d J r ρ γ * expJ ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ G)).nm ≤
        Real.exp (1/2 * (pmC d J P hor).kE G) * (KR B (vol d J) * Real.exp (FH.HY.KK γ.1 / vol d J) *
          Real.exp ((Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ G).re) := by
  filter_upwards [moves P G,hb] with γ hγ hq
  obtain ⟨h1,h2⟩ := hγ
  have V4 := vol4 (d := d) (J := J)
  have B1 := hp.one
  have k0 : (0:ℝ) ≤ (pmC d J P hor).kE G := Nat.cast_nonneg _
  have K0 : 0 ≤ FH.HY.KK γ.1 := Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have n0 : (0:ℝ) ≤ nE γ.1 := Nat.cast_nonneg _
  have a1 := whole_nm hp h2
  have a2 := exp_nm (by linarith) hq
  rw [pot_zero] at a2
  have w : 2 * (J:ℝ) * Fintype.card (Pl d) + 4 ≤ 2 * vol d J := by
    have := vol_eq (d := d) (J := J); nlinarith
  have a3 : (1 + (nE γ.1:ℝ))^4 ≤ (24 * Real.exp 1 * vol d J^4 * Real.exp (FH.HY.KK γ.1 / vol d J)) * (768 * Real.exp (1/2 * (pmC d J P hor).kE G)) := by
    calc (1 + (nE γ.1:ℝ))^4 ≤ ((1+FH.HY.KK γ.1) * (1 + (pmC d J P hor).kE G))^4 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 4
          nlinarith
      _ = (1+FH.HY.KK γ.1)^4 * (1 + (pmC d J P hor).kE G)^4 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul (four_le K0 (by linarith)) (four_half k0) (by positivity) (by positivity)
  have a4 : (Interface.wholeJ d J r ρ γ).nm ≤ 3 * Real.exp 1 * ((8*B)^4 * vol d J^4 *
      ((24 * Real.exp 1 * vol d J^4 * Real.exp (FH.HY.KK γ.1 / vol d J)) * (768 * Real.exp (1/2 * (pmC d J P hor).kE G)))) := by
    refine a1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [mul_pow]
    refine mul_le_mul ?_ a3 (by positivity) (by positivity)
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    nlinarith
  refine (Jet.nm_mul _ _).trans ((mul_le_mul a4 a2 (Jet.nm_nn _) (by positivity)).trans (le_of_eq ?_))
  unfold KR
  ring

theorem weight_nm (hp : LProbes b ε hor d J r ρ τ B) (o : Output b ε P hor d J c A R₀ r ρ τ h N)
    (G : Finset (MkB d J)) (hu : ((unB G).length : ℝ) ≤ (pmC d J P hor).kE G) :
    ∀ᵐ γ : HB d J ∂muB P J 0 G,
      (Interface.wholeJ d J r ρ γ * expJ ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ G)).nm ≤
        Real.exp (1/2 * (pmC d J P hor).kE G) * (KR B (vol d J) * Real.exp (FH.HY.KK γ.1 / vol d J) *
          Real.exp ((Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ G).re) :=
  weight_pt hp G hu (Filter.Eventually.of_forall fun γ => pot_nm o γ G)

set_option maxHeartbeats 3000000 in
/-- **The nonempty lists.** -/
theorem rest (hc : c.Ok) (hA : 0 ≤ A) (hτ : 0 ≤ P.τ) (hμ : |P.μ| ≤ 1) (hp : LProbes b ε hor d J r ρ τ B)
    (o : Output b ε P hor d J c A R₀ r ρ τ h N)
    (p : FH.R6.CN.Pre5 (M := pmC d J P hor) (mGB d J) (Spn (famC (F0B b ε P hor d J c.κ 0))) agB (CN.thin c A) R₀ N
      (stage c R₀ (init b ε P hor d J c.κ) N).1 (stage c R₀ (init b ε P hor d J c.κ) N).2)
    (top : FH.HY.TopR (pmC d J P hor) (Spn (famC (F0B b ε P hor d J c.κ 0))) 0 (stage c R₀ (init b ε P hor d J c.κ) N).1
      c.r₀ (c.Rj R₀ (N-1)) c.Ccl c.ccl) :
    (Junction.allJ b ε P hor d J c R₀ r ρ τ N - Interface.effJ b ε P hor d J c R₀ r ρ τ N).nm ≤
      KR B (vol d J) * Real.exp (FH.HY.Cm P.τ + 2) * (Real.exp (vol d J * Real.exp (-((c.lam R₀ N - h N) * 2^N))) - 1) *
        Interface.Zeff b ε P hor d J c R₀ N := by
  obtain ⟨C₅,S⟩ := o.scal
  let M := pmC d J P hor
  letI mG : MeasurableSpace (ML M) := mGB d J
  let ok := Spn (famC (F0B b ε P hor d J c.κ 0))
  let c' := CN.thin c A
  have hc' : c'.Ok := CN.thin_ok hc hA
  let Φ : Pot M := (stage c R₀ (init b ε P hor d J c.κ) N).1
  let F : Fam M 0 := (stage c R₀ (init b ε P hor d J c.κ) N).2
  let V : ℝ := vol d J
  have V4 : 4 ≤ V := vol4
  have V0 : 0 < V := by linarith
  have h1 := S.th.h1
  have h2 : 2 * c'.C4 ≤ R₀ := S.th.h2
  have md : FH.PF.Md5 M mG 0 agB c'.ys := FH.PF.md5C hτ hor le_rfl zero_le_one hc'.s.2.2
  have hN : ∀ a, (Φ.sup a).Nonempty := by
    have := FH.PF.CN.stage_ne S.hM hc' h1 (init b ε P hor d J c.κ) N
    rw [stage_thin] at this
    exact this
  have n0 : ‖(0:FH.C.Fld)‖ ≤ c'.del R₀ N := by rw [norm_zero]; exact (FH.PF.del_pos hc' h1 N).le
  have tb : ∀ ω G, |(Φ.tot 0 ω G).re| ≤ V := fun ω G =>
    (Complex.abs_re_le_norm _).trans (FH.PF.CN.tot_bd hc' h1 h2 p.c17 p.pot hN n0 ω G)
  have tu : ∀ ω G, Φ.tot 0 ω G = Φ.on Finset.univ 0 ω G := fun ω G => FH.PF.CN.tot_on hN 0 ω G
  let E0 : M.Hist → ML M → ℂ := fun ω G => M.w 0 ω * Complex.exp (Φ.tot 0 ω G)
  have w0 : ∀ ω, M.w 0 ω = 1 := fun ω => FH.HY.w_0 (J := J) P hor ω.1
  have en : ∀ ω G, ‖E0 ω G‖ₑ = er (Real.exp (Φ.tot 0 ω G).re) := fun ω G => by
    show ‖M.w 0 ω * _‖ₑ = _
    rw [w0, one_mul, ← ofReal_norm, Complex.norm_exp]
  obtain ⟨⟨K0,hE0⟩,-⟩ := FH.PF.CN.abs_pre S.hM hc' h1 h2 p hN md n0
  have mE : ∀ G, Measurable fun ω => ‖E0 ω G‖ₑ := fun G => (hE0.meas.comp (measurable_id.prodMk measurable_const)).enorm
  have Zlow : er (Real.exp (-V)) ≤ FH.HY.Z00 M 0 Φ := by
    calc er (Real.exp (-V)) ≤ er (Real.exp (-V)) * M.mu 0 ∅ Set.univ := le_mul_of_one_le_right' (FH.HY.static_low (d := d) (J := J) P 0)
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
  have mom : ∀ G, (∃ X, ok X G) → ∫⁻ ω, ‖E0 ω G‖ₑ * er (Real.exp (FH.HY.KK ω.1)) ∂M.mu 0 G ≤ FH.HY.Z00 M 0 Φ * er (Real.exp ((Cm + 2) * V)) := fun G _ => by
    calc _ ≤ ∫⁻ ω, er (Real.exp V) * er (Real.exp (FH.HY.KK ω.1)) ∂M.mu 0 G := lintegral_mono fun ω => by
          dsimp only; rw [en]; exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (abs_le.1 (tb ω G)).2)) _
      _ = er (Real.exp V) * ∫⁻ ω, er (Real.exp (FH.HY.KK ω.1)) ∂M.mu 0 G := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ er (Real.exp V) * er (Real.exp (Cm * V)) := by
          refine mul_le_mul_left' ((FH.HY.mom_all (d := d) (J := J) hτ hμ le_rfl zero_le_one G).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))) _
          exact mul_le_mul_of_nonneg_left cV Cm0
      _ = er (Real.exp (-V)) * er (Real.exp ((Cm + 2) * V)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := mul_le_mul_right' Zlow _
  have KR0 : 0 < KR B V := by have := hp.one; unfold KR; positivity
  let E1 : M.Hist → ML M → ℂ := fun ω G => ((KR B V * Real.exp (FH.HY.KK ω.1 / V) * Real.exp (Φ.tot 0 ω G).re : ℝ) : ℂ)
  have e1 : ∀ ω G, ‖E1 ω G‖ₑ = er (KR B V * Real.exp (FH.HY.KK ω.1 / V) * Real.exp (Φ.tot 0 ω G).re) := fun ω G => by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have cc := hc.c0
  have H1 := FH.HY.holder_maj S.hM (E₀ := E0) (E := E1) (a := Real.log (KR B V)) (ϑ := 1/V) (by linarith [hc.pos.2.2.1]) top
    (by linarith [cc.1,cc.2]) mE (K := fun ω => FH.HY.KK ω.1) (FH.HY.KK_m.comp measurable_subtype_coe) mom (by positivity)
    (by rw [div_le_div_iff₀ V0 (by norm_num)]; linarith) fun ω G => by
      rw [e1, en, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_log KR0]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [one_div, inv_mul_eq_div]; ring
  have H2 := Maj.tilt (s := 1/2) H1
  let Zb := FH.HY.Z00 M 0 Φ * er (Real.exp (Real.log (KR B V) + 1/V * ((Cm+2)*V)))
  have Zbt : Zb ≠ ⊤ := ENNReal.mul_ne_top Zt ENNReal.ofReal_ne_top
  have sl := (FH.B86S.slack_ok hc).2
  have iv := o.inv N le_rfl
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
      have hd := S.decay N
      have q : (0:ℝ) < 2^N := by positivity
      exact nonneg_of_mul_nonneg_left ((Real.rpow_nonneg (Rj0 hc' h1 N).le _).trans hd) q) (FH.B86A.siteBound (h N) p.B)
    (m₀ := 2^N) (fun a => by exact_mod_cast (p.lab a).2.1) (fun a => (iv.bound a).1) fun a => (p.lab a).1.conn.1
  let l : ∀ n : ℕ, (Fin n → F.ι) → Jet (Coord (U × T) (Pl d) E) := fun n => Junction.listJ b ε P hor d J c R₀ r ρ τ N
  have one : ∀ n X, er (l n X).nm ≤ Zb * ∏ i, er ((liftA (h N) (F.lab (X i))).book c.c₀) := by
    intro n X
    show er (Junction.listJ b ε P hor d J c R₀ r ρ τ N X).nm ≤ _
    unfold Junction.listJ
    split_ifs with hd
    · refine (er_intJ _ _).trans ((lintegral_mono fun θ => er_intJ _ _).trans ?_)
      refine list_nm (M := M) S.hM S.hok (y := 0) (κ := c'.κ) (κ' := c.κ - 1/2) (c₀ := c.c₀) H2 (fun G => ?_) md.ev.fin
        (by linarith [hc.pos.2.2.1]) (by linarith) cc.2 (fun i => tl (X i)) (fun i k hik => hd hik)
        (fun i => ((Junction.famJN b ε P hor d J c R₀ r ρ τ N).lab (X i)).val) (fun i => AA (X i)) (fun i => (iv.bound (X i)).1)
        (fun i => ?_) (fun i => iv.legal (X i))
        (fun ω G => Interface.wholeJ d J r ρ ω * expJ ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ ω G)) (fun G hG => ?_)
      · refine measurable_const.mul ?_ |>.enorm
        refine Complex.measurable_ofReal.comp ((measurable_const.mul (Real.measurable_exp.comp ((FH.HY.KK_m.comp measurable_subtype_coe).div_const _))).mul ?_)
        have m := mE G
        simp only [en] at m
        have m' := m.ennreal_toReal
        simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using m'
      · haveI := (tl (X i)).p0
        haveI := (tl (X i)).tp
        have a1 : ∀ᵐ θ ∂(F.lab (X i)).π, ∀ s : (F.lab (X i)).Smp, (∀ k, FH.R5.TCl ((F.lab (X i)).x k) ((F.lab (X i)).r k) (s k)) →
            ∀ ω G, (((Junction.famJN b ε P hor d J c R₀ r ρ τ N).lab (X i)).val ω G θ.1 s).nm ≤
              AA (X i) * Real.exp (-((c.κ-1/2) * M.kE ((F.lab (X i)).marks θ.1))) * (F.lab (X i)).ind ω G s := by
          unfold Label.π; exact Measure.quasiMeasurePreserving_fst.ae (iv.bound (X i)).2
        have a2 : ∀ᵐ θ ∂(F.lab (X i)).π, ∀ k, FH.R5.TCl ((F.lab (X i)).x k) ((F.lab (X i)).r k) (θ.2 k) := by
          unfold Label.π
          exact Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.2 fun k => (Measure.quasiMeasurePreserving_eval (fun k => M.trLaw ((F.lab (X i)).x k) ((F.lab (X i)).r k) (M.nT 0 ((F.lab (X i)).r k))) k).ae (((p.lab (X i)).1.tri k).2))
        filter_upwards [a1,a2] with θ u v ω G using u θ.2 v ω G
      · obtain ⟨Y,hY⟩ := hG
        filter_upwards [weight_nm (P := P) hp o G (by exact_mod_cast spn_units hY)] with ω hω
        rw [enorm_mul, e1, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal (hω.trans (le_of_eq ?_))
        rw [tu]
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
    unfold Interface.Zeff
    have e : ∀ ω : HB d J, Real.exp ((Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 ω ∅).re = Real.exp (Φ.tot 0 ω ∅).re := fun ω => by rw [tu]
    simp only [e]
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

#print axioms weight_nm
#print axioms rest
end FH.W13.L.Phys
