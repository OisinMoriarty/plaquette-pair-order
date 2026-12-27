/-
`W13_Need`, `W13_EffInt`, `W13_Law`, `W13_Repairs.correction` from `EarlierT` (hence from `TestBridge`).

  KeepT, keepT       invariant and moments on the retained model, `OutT`, for one allowance h
  potO_sum, potO_meas, measuredO, scalO_meas   the cut potential: finite, measurable, at EVERY history
  effIntT, law_okT   integrability of the ORIGINAL effective jet; the ORIGINAL law is a probability
  requestsT, lane_bT, correctionT   the forms used by the groups
-/
import FH.RQ_Cons
import FH.W13_Law
open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RQ
open FH Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86Z.Physical FH.RiskH FH.RiskH.NP.Part
open FH.W13.Phys (stage_thin move_thin inv_thin mom_thin B0 cW int_whole effI_exp cut_probes sample_probes)
open FH.B86T (Books Book up size size_sum src src_lt src_val)

/-- invariant and moments on the retained model, and the outputs at the retained histories -/
structure KeepT {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
    {T E : Type} [Fintype T] [Fintype E] (c : Cst) (A R₀ : ℝ) (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ)
    (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (h : ℕ → ℝ) (N : ℕ) : Prop where
  out : OutT b ε P hor d J c A R₀ r ρ τ h N
  inv : ∀ j ≤ N, Inv (M := keep (pmC d J P hor) (Tq d J)) (mGB d J)
    (Spn (M := pmC d J P hor) (famC (F0B b ε P hor d J c.κ 0))) (agrees _ _ agB) c R₀ 67 h
    (resW (Tq d J) (inside P hor d J r ρ 0)) (resF (Tq d J) (primaryJ b ε P hor d J c.κ r τ 0)) j
  mom : MomK b ε P hor d J c R₀ r ρ τ N

set_option maxHeartbeats 3000000 in
theorem keepT {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A B : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∃ h : ℕ → ℝ,
      ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → Even d → 4 ≤ d →
      ∀ (T E : Type) [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
      Interface.Probes b ε hor d J r ρ τ B → ∀ N, 0 < N → EarlierT b ε P hor d J c R₀ A N →
      KeepT b ε P hor d J c A R₀ r ρ τ h N := by
  have hc' := CN.thin_ok hc hA
  obtain ⟨R₁,h1,H⟩ := scalars hc' 67 (B0 B) R6.c5 (le_max_left _ _)
  let C := max 1 (cW c.Cv B)
  refine ⟨max R₁ (absorb (CN.thin c A) (growth (C+8*c.Cv))),h1.trans (le_max_left _ _),fun R₀ hR => ?_⟩
  obtain ⟨h,h0,HS⟩ := H R₀ ((le_max_left _ _).trans hR)
  refine ⟨h,?_⟩
  intro ε b P hor d J _ _ e0 hσ hd h4 T E _ _ r ρ τ hp N hN he
  have v := he 0 hN
  have cov := NP.General.cover 0 d J P hor
  have S := HS (M := keep (pmC d J P hor) (NP.General.chosen 0 d J)) (mGB d J) (moves _ _ KiB)
    (Spn (M := pmC d J P hor) (famC (F0B b ε P hor d J c.κ 0))) (agrees _ _ agB) (fam _ (init b ε P hor d J c.κ)) N v.md v.hk
    fun j hj => by rw [stage_thin]; exact (he j hj).st
  have hw : ∀ j < N, Weights C (Cst.Rj (CN.thin c A) R₀ j) KiB (Spn (M := pmC d J P hor) (famC (F0B b ε P hor d J c.κ 0))) (inside P hor d J r ρ 0) :=
    fun j hj => FH.W13.Phys.weights hp hσ (by omega) (zero_le_one.trans hc.v) (fun a u hu => v.md.geo.ball_card a u hu)
      (FH.R6.Rj1 hc' v.th.h1 j) (le_max_right _ _)
  have st := FH.W13.Phys.start (P := P) (J := J) hD e0 hd h4 (FH.B86S.slack_ok hc).1 hp
  rw [← h0] at st
  have o := outputs cov S (le_max_left _ _) ((le_max_right R₁ _).trans hR) le_rfl
    (inside_proj P hor d J r ρ) (FH.W13.Phys.in_reg (P := P) hp) hw st
  have o' : ∀ j < N, ∀ a, Elig (2^j) ((stage c R₀ (init b ε P hor d J c.κ) j).2.lab a) →
      (∀ ω ∈ NP.General.chosen 0 d J, ∀ G, (correctionJ (inside P hor d J r ρ 0)
        (stageJ (inside P hor d J r ρ 0) c R₀ (primaryJ b ε P hor d J c.κ r τ 0) j).pot
        ((stageJ (inside P hor d J r ρ 0) c R₀ (primaryJ b ε P hor d J c.κ r τ 0) j).fam.lab a) (c.Rj R₀ j) ω G).mass ≤
        c.Rj R₀ j^67 * (FH.B86A.liftA (h j) ((stage c R₀ (init b ε P hor d J c.κ) j).2.lab a)).book c.c₀) ∧
      TrialT (NP.General.chosen 0 d J) (inside P hor d J r ρ 0)
        (stageJ (inside P hor d J r ρ 0) c R₀ (primaryJ b ε P hor d J c.κ r τ 0) j).pot
        ((stageJ (inside P hor d J r ρ 0) c R₀ (primaryJ b ε P hor d J c.κ r τ 0) j).fam.lab a) (c.Rj R₀ j) :=
    fun j hj => move_thin (W := inside P hor d J r ρ 0) (c := c) A (R₀ := R₀) (H := primaryJ b ε P hor d J c.κ r τ 0) (k := j) (fun s =>
      ∀ a, Elig (2^j) (s.1.2.lab a) →
        (∀ ω ∈ NP.General.chosen 0 d J, ∀ G, (correctionJ (inside P hor d J r ρ 0) s.2.pot (s.2.fam.lab a) (c.Rj R₀ j) ω G).mass ≤
          c.Rj R₀ j^67 * (FH.B86A.liftA (h j) (s.1.2.lab a)).book c.c₀) ∧
        TrialT (M := pmC d J P hor) (NP.General.chosen 0 d J) (inside P hor d J r ρ 0) s.2.pot (s.2.fam.lab a) (c.Rj R₀ j)) (o j hj)
  have w0 : (resW (Tq d J) (inside P hor d J r ρ 0)).Proj 0 := fun Q ω => inside_proj P hor d J r ρ Q ω.1
  have wr := in_reg (S := Tq d J) (FH.W13.Phys.in_reg (P := P) hp)
  have hw' := fun j hj => weights cov (hw j hj)
  have st' := start (S := Tq d J) st
  have hBR : absorb (CN.thin c A) (growth (C+8*(CN.thin c A).Cv)) ≤ R₀ := (le_max_right R₁ _).trans hR
  refine ⟨?_,fun j hj => inv_thin A (inv_all S (le_max_left _ _) hBR le_rfl w0 wr hw' st' j hj),
    mom_thin A (moments_all S (le_max_left _ _) hBR le_rfl w0 wr hw' st')⟩
  refine ⟨⟨_,S⟩,books_thin A (books_keep cov (FH.B86T.books S)),fun j hj a => (o' j hj a.1 a.2).1,
    fun j hj a => (o' j hj a.1 a.2).2,fun a ω hω G => ?_⟩
  have e := src_val (inside P hor d J r ρ 0) (primaryJ b ε P hor d J c.κ r τ 0) (c := c) (R₀ := R₀) (N := N) a ω G
  refine (congrArg Jet.mass e).trans_le ?_
  exact (o' _ (src_lt a) _ (src c R₀ _ N a).2.2).1 ω hω G

section torus
variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {P : Params}
  {d J : ℕ} [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
  {c : Cst} {A R₀ : ℝ} {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {h : ℕ → ℝ} {N : ℕ}

/-- a jet function which is measurable on the retained histories, extended by 0 -/
theorem coord_cut (P : Params) {F : HB d J → Jet (Coord T (Pl d) E)} (hF : Jet.Coord fun ω : Tq d J => F ω.1) :
    Jet.Coord fun γ => if γ ∈ Tq d J then F γ else 0 := by
  intro u
  change Measurable fun γ => (if γ ∈ Tq d J then F γ else 0) u
  refine measurable_of_restrict_of_restrict_compl (s := Tq d J) (Tq_meas P d J) ?_ ?_
  · have e : (Tq d J).restrict (fun γ => (if γ ∈ Tq d J then F γ else 0) u) = fun ω : Tq d J => F ω.1 u := by
      funext ω
      simp only [Set.restrict_apply, if_pos ω.2]
    rw [e]; exact hF u
  · have e : (Tq d J)ᶜ.restrict (fun γ => (if γ ∈ Tq d J then F γ else 0) u) = fun _ => 0 := by
      funext ω
      have hn : ω.1 ∉ Tq d J := ω.2
      simp only [Set.restrict_apply, if_neg hn]; rfl
    rw [e]; exact measurable_const

/-- size and measurability of the original potential on the retained histories -/
theorem KeepT.onT (o : KeepT b ε P hor d J c A R₀ r ρ τ h N) :
    (∀ (X : Finset (RC d J)) (ω : Tq d J) (G : ML (pmC d J P hor)),
      ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on X ω.1 G).mass ≤ X.card) ∧
    (∀ a, Jet.Coord fun ω : Tq d J => (Interface.potN b ε P hor d J c R₀ r ρ τ N).val a ω.1 ∅) ∧
    Jet.Coord fun ω : Tq d J => (Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ ω.1 ∅ := by
  letI : MeasurableSpace (ML (pmC d J P hor)) := mGB d J
  letI : MeasurableSpace (ML (keep (pmC d J P hor) (Tq d J))) := mGB d J
  obtain ⟨C₅,S⟩ := o.out.scal
  have i := o.inv N le_rfl
  let p : Pack (Coord T (Pl d) E) (keep (pmC d J P hor) (Tq d J)) → Prop := fun x =>
    (∀ (X : Finset (RC d J)) (ω : Tq d J) (G : ML (pmC d J P hor)), (x.2.pot.on X ω G).mass ≤ X.card) ∧
    (∀ a, Jet.Coord fun ω : Tq d J => x.2.pot.val a ω ∅) ∧ Jet.Coord fun ω : Tq d J => x.2.pot.on Finset.univ ω ∅
  refine carry (NP.General.cover 0 d J P hor) (inside P hor d J r ρ 0) (primaryJ b ε P hor d J c.κ r τ 0) c R₀ N p ⟨?_,?_,?_⟩
  · intro X ω G
    have h1 := (Site.on (M := keep (pmC d J P hor) (Tq d J)) i.site X ω G).1
    exact h1.trans ((mul_le_mul_of_nonneg_left (S.small N) (Nat.cast_nonneg _)).trans (le_of_eq (mul_one _)))
  · intro a
    exact (i.pr.meas a).comp (m := fun γ => (γ,∅)) (measurable_id.prodMk measurable_const)
  · exact (PotReg.on_meas S.hM i.pr Finset.univ).comp (m := fun γ => (γ,∅)) (measurable_id.prodMk measurable_const)

theorem potO_sum (o : KeepT b ε P hor d J c A R₀ r ρ τ h N) (X : Finset (RC d J)) (γ : HB d J) (G) :
    ((potO b ε P hor d J c R₀ r ρ τ N).on X γ G).mass ≤ X.card := by
  unfold potO
  rw [cutJ_on]
  split
  · next hγ => exact o.onT.1 X ⟨γ,hγ⟩ G
  · rw [Jet.mass_zero]; exact Nat.cast_nonneg _

theorem measuredO (o : KeepT b ε P hor d J c A R₀ r ρ τ h N) (a) :
    Jet.Coord fun γ : HB d J => (potO b ε P hor d J c R₀ r ρ τ N).val a γ ∅ := coord_cut P (o.onT.2.1 a)

theorem potO_meas (o : KeepT b ε P hor d J c A R₀ r ρ τ h N) :
    Jet.Coord fun γ : HB d J => (potO b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅ := by
  have e : (fun γ : HB d J => (potO b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅) =
      fun γ => if γ ∈ Tq d J then (Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅ else 0 :=
    funext fun γ => cutJ_on ..
  rw [e]
  exact coord_cut P o.onT.2.2

/-- **the integrand of the original `Interface.effJ` is integrable** -/
theorem eff_intT (hp : ∃ B, Interface.Probes b ε hor d J r ρ τ B) (hτ : 0 ≤ P.τ) (o : KeepT b ε P hor d J c A R₀ r ρ τ h N) :
    IntJ (muB P J 0 ∅) fun γ => Interface.wholeJ d J r ρ γ *
      FH.C86Z.expJ ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅) := by
  obtain ⟨B,hp⟩ := hp
  intro u
  refine (int_whole hp hτ (potO_meas o) (fun γ => potO_sum o _ γ ∅) u).congr ?_
  filter_upwards [Tq_ae P d J] with γ hγ
  unfold potO
  rw [cutJ_on, if_pos hγ]

theorem scalO_on (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (γ : HB d J) :
    Jet.zeroProbe ((potO b ε P hor d J c R₀ r ρ τ N).on Finset.univ γ ∅) = (scalO b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅ := by
  unfold PotJ.on
  rw [FH.C86Z.zero_sumJ]
  unfold Pot.on
  refine tsum_congr fun a => ?_
  unfold PotJ.read
  by_cases hd : Disjoint ((scalO b ε P hor d J c R₀ N).sup a) Finset.univ
  · rw [if_pos hd]
    exact (congrArg _ (if_pos hd)).trans (map_zero _)
  · rw [if_neg hd]
    exact (congrArg _ (if_neg hd)).trans (potO_proj b ε P hor d J c R₀ r ρ τ N a γ ∅)

/-- strict measurability, for the cut scalar potential -/
theorem scalO_meas (o : KeepT b ε P hor d J c A R₀ r ρ τ h N) :
    Measurable fun γ : HB d J => ((scalO b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re := by
  have m := (potO_meas o).zeroProbe
  simp only [scalO_on] at m
  exact Complex.measurable_re.comp m

/-- almost everywhere measurability, for the original scalar potential -/
theorem scalN_aemeas (o : KeepT b ε P hor d J c A R₀ r ρ τ h N) :
    AEMeasurable (fun γ : HB d J => ((Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re) (muB P J 0 ∅) := by
  refine ⟨_,scalO_meas o,?_⟩
  filter_upwards [Tq_ae P d J] with γ hγ
  unfold scalO
  rw [cutU_on, if_pos hγ]

theorem scalO_le (o : KeepT b ε P hor d J c A R₀ r ρ τ h N) (γ : HB d J) :
    |((scalO b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re| ≤ Fintype.card (RC d J) := by
  rw [← scalO_on r ρ τ]
  exact (Complex.abs_re_le_norm _).trans ((FH.V84Z.zero_le_mass _).trans (potO_sum o Finset.univ γ ∅))

/-- **the original normalization is positive and the original law is a probability** -/
theorem law_okT (hτ : 0 ≤ P.τ) (o : KeepT b ε P hor d J c A R₀ r ρ τ h N) :
    0 < Interface.Zeff b ε P hor d J c R₀ N ∧ IsProbabilityMeasure (Interface.law b ε P hor d J c R₀ N) := by
  haveI : IsFiniteMeasure (muB (d := d) P J 0 ∅) := FH.PF.finB hτ le_rfl zero_le_one ∅
  have m : Measurable fun γ : HB d J => Real.exp ((scalO b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re :=
    Real.measurable_exp.comp (scalO_meas o)
  have i : Integrable (fun γ : HB d J => Real.exp ((scalO b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re)
      (muB P J 0 ∅) := by
    refine Integrable.of_bound (C := Real.exp (Fintype.card (RC d J))) m.aestronglyMeasurable (ae_of_all _ fun γ => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (scalO_le o γ))
  have hz : muB (d := d) P J 0 ∅ ≠ 0 := by
    intro h0
    have := FH.HY.static_low (d := d) (J := J) P 0
    rw [h0] at this
    simp at this
  have z := Zeff_off b ε P hor d J c R₀ N
  have p : 0 < Interface.Zeff b ε P hor d J c R₀ N := by
    rw [← z]
    haveI : NeZero (muB (d := d) P J 0 ∅) := ⟨hz⟩
    exact integral_exp_pos i
  refine ⟨p,⟨?_⟩⟩
  rw [← law_off, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (i.div_const _)
    (ae_of_all _ fun γ => div_nonneg (Real.exp_pos _).le p.le), integral_div, z, div_self p.ne', ENNReal.ofReal_one]
end torus

theorem probes_up {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
    {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂)
    (q : Interface.Probes b ε hor d J r ρ τ B₁) : Interface.Probes b ε hor d J r ρ τ B₂ :=
  ⟨q.one.trans hB,fun k I a h1 h2 => (q.read k I a h1 h2).trans (mul_le_mul_of_nonneg_right hB (abs_nonneg _)),
    q.readm,fun s a => (q.ord s a).trans hB,q.ordm,
    fun s v => (q.vert s v).trans (mul_le_mul_of_nonneg_right hB (by positivity)),q.vertm⟩

/-- **`W13.Phys.requests` from `EarlierT`**; measurability in the two forms of `RQ_Off` -/
theorem requestsT {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A B : ℝ) (n : ℕ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → 0 ≤ P.τ → Even d → 4 ≤ d →
      ∀ N, 0 < N → EarlierT b ε P hor d J c R₀ A N →
      ∀ (T E : Type) [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
      Interface.Probes b ε hor d J r ρ τ B → Fintype.card T ≤ n →
      (0 < Interface.Zeff b ε P hor d J c R₀ N ∧ IsProbabilityMeasure (Interface.law b ε P hor d J c R₀ N)) ∧
      FH.V84Z.EffInt b ε P hor d J c R₀ r ρ τ N ∧
      (∀ a, Jet.Coord fun γ : HB d J => (potO b ε P hor d J c R₀ r ρ τ N).val a γ ∅) ∧
      (Measurable fun γ : HB d J => ((scalO b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re) ∧
      (AEMeasurable (fun γ : HB d J => ((Interface.scalN b ε P hor d J c R₀ N).on Finset.univ 0 γ ∅).re) (muB P J 0 ∅)) ∧
      ∀ (u : T → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), FH.V84Z.EffInt b ε P hor d J c R₀ (Readout.sample u hu) ρ τ N ∧
        ∀ (m : ℕ) (I : Fin m → Set ℝ), FH.Q84.Need.Bins J m I →
          FH.V84Z.EffInt b ε P hor d J c R₀ (Readout.sample u hu) (FH.Q84.Need.cutO d ρ I) (FH.Q84.Need.cutV b ε hor d τ I) N := by
  obtain ⟨R₁,h1,H⟩ := keepT hD c hc A B hA
  obtain ⟨R₂,h2,H'⟩ := keepT hD c hc A (max B n) hA
  refine ⟨max R₁ R₂,h1.trans (le_max_left _ _),?_⟩
  intro R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he T E _ _ r ρ τ hp hn
  obtain ⟨h,o⟩ := H R₀ ((le_max_left _ _).trans hR)
  obtain ⟨h',o'⟩ := H' R₀ ((le_max_right _ _).trans hR)
  have q := o ε b P hor d J e0 hσ hd h4 T E r ρ τ hp N hN he
  have hB : max B (Fintype.card T) ≤ max B n := max_le_max le_rfl (Nat.cast_le.2 hn)
  refine ⟨law_okT hτ q,effI_exp (eff_intT ⟨_,hp⟩ hτ q),measuredO q,scalO_meas q,scalN_aemeas q,fun u hu => ⟨?_,fun m I hI => ?_⟩⟩
  · have p := probes_up hB (sample_probes hp u hu)
    exact effI_exp (eff_intT ⟨_,p⟩ hτ (o' ε b P hor d J e0 hσ hd h4 T E _ ρ τ p N hN he))
  · have p := probes_up hB (cut_probes hp hI.meas hI.disj u hu)
    exact effI_exp (eff_intT ⟨_,p⟩ hτ (o' ε b P hor d J e0 hσ hd h4 T (Fin m × E) _ _ _ p N hN he))

/-- **`W13.Phys.lane_b` from `EarlierT`**, with the moments on the retained model, the pairs of (H11) and the law -/
theorem lane_bT {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → 0 ≤ P.τ → Even d → 4 ≤ d →
      ∀ N, 0 < N → EarlierT b ε P hor d J c R₀ A N →
      (∀ {T E : Type} [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
        Interface.Probes b ε hor d J r ρ τ 8 → MomK b ε P hor d J c R₀ r ρ τ N ∧
          ∀ a, Jet.Coord fun γ : HB d J => (potO b ε P hor d J c R₀ r ρ τ N).val a γ ∅) ∧
      (0 < Interface.Zeff b ε P hor d J c R₀ N ∧ IsProbabilityMeasure (Interface.law b ε P hor d J c R₀ N)) ∧
      ∀ (q : FH.C86Q.Couplings b ε hor d) (h₂ : 2 ≤ d) (E : Type) [Fintype E] (F : FH.C86Q.Wins d E) (k : ℕ),
        Interface.Probes b ε hor d J (FH.C86Q.noRead J) (F.O q h₂ k) (F.V q h₂ k) 8 →
        FH.C86Q.EffInt b ε hor d q h₂ P J c R₀ N F k := by
  obtain ⟨R₁,h1,H⟩ := keepT hD c hc A 8 hA
  refine ⟨R₁,h1,?_⟩
  intro R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he
  obtain ⟨h,o⟩ := H R₀ hR
  have q := fun (T E : Type) [Fintype T] [Fintype E] (r : Readout J T) ρ τ hp => o ε b P hor d J e0 hσ hd h4 T E r ρ τ hp N hN he
  exact ⟨fun r ρ τ hp => ⟨(q _ _ r ρ τ hp).mom,measuredO (q _ _ r ρ τ hp)⟩,
    law_okT hτ (q Empty Empty _ _ _ (FH.B86T.Phys.none_probes b ε hor d J (by norm_num))),
    fun q' h₂ E _ F k hp => eff_intT ⟨_,hp⟩ hτ (q _ _ _ _ _ hp)⟩

/-- **`Interface.Correction` at the retained histories**; h depends on R₀ only -/
theorem correctionT {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A B : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∃ h : ℕ → ℝ, ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → Even d → 4 ≤ d →
      ∀ (T E : Type) [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
      Interface.Probes b ε hor d J r ρ τ B → ∀ N, EarlierT b ε P hor d J c R₀ A N →
      ∀ j < N, ∀ a : {a // Elig (2^j) ((stage c R₀ (init b ε P hor d J c.κ) j).2.lab a)}, ∀ ω ∈ Tq d J, ∀ G,
        (correctionJ (inside P hor d J r ρ 0) (Interface.potN b ε P hor d J c R₀ r ρ τ j)
          ((torus b ε P hor d J c.κ r ρ τ c R₀ j 0).fam.lab a.1) (c.Rj R₀ j) ω G).mass ≤
        c.Rj R₀ j ^ 67 * (FH.B86A.liftA (h j) ((stage c R₀ (init b ε P hor d J c.κ) j).2.lab a.1)).book c.c₀ := by
  obtain ⟨R₁,h1,H⟩ := outT hD c hc A B hA
  refine ⟨R₁,h1,fun R₀ hR => ?_⟩
  obtain ⟨h,o⟩ := H R₀ hR
  exact ⟨h,fun ε b P hor d J _ _ e0 hσ hd h4 T E _ _ r ρ τ hp N he j hj =>
    (o ε b P hor d J e0 hσ hd h4 T E r ρ τ hp N (Nat.zero_lt_of_lt hj) he).correction j hj⟩

/-- the moments for (H11), from the probes of norm 8 -/
theorem pairT {D : Local} (hD : D.Good) {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
    {c : Cst} {R₀ : ℝ} {N : ℕ} (h₂ : 2 ≤ d) {k : ℕ} (hk : k < J)
    (h : ∀ {T E : Type} [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
      Interface.Probes b ε hor d J r ρ τ 8 → MomK b ε P hor d J c R₀ r ρ τ N) :
    PairK b ε P hor d J c R₀ N h₂ k hk (FH.C86.noOrd d) (FH.C86.noVer b ε hor d) :=
  fun _ _ hs hst ht => h _ _ _ (probes_up (by norm_num) (FH.C86.pair_probes hD b ε hor h₂ k hk (FH.C86P.Physical.two_mem hs hst ht)))

/-- **H.8(b) from `EarlierT` alone**: (H11) for the cut core, under every law absolutely continuous for muB at rate 0,
and for the first response of the original potential at every retained history -/
theorem h8bT {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → 0 ≤ P.τ → Even d → 4 ≤ d →
      ∀ N, 0 < N → EarlierT b ε P hor d J c R₀ A N → ∀ (h₂ : 2 ≤ d) (k : ℕ), k < J →
      (∀ pk, ∀ γ ∈ Tq d J, ∀ G, FH.C86P.Conserves Link.fst Link.snd (FH.C86P.Physical.part b ε P hor d J c.κ c R₀ N h₂ k pk γ G)) ∧
      ∀ ν : Measure (HB d J), ν ≪ muB P J 0 ∅ →
        ∀ᵐ γ ∂ν, FH.C86P.Conserves Link.fst Link.snd (coreO b ε P hor d J c R₀ N h₂ k γ) := by
  obtain ⟨R₁,h1,H⟩ := lane_bT hD c hc A hA
  refine ⟨R₁,h1,?_⟩
  intro R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he h₂ k hk
  have m := pairT (P := P) (c := c) (R₀ := R₀) (N := N) hD h₂ hk
    fun r ρ τ hp => ((H R₀ hR ε b P hor d J e0 hσ hτ hd h4 N hN he).1 r ρ τ hp).1
  exact ⟨fun pk γ hγ G => part_conservesT hD he m pk γ hγ G,fun ν hν => H8bT hD he m hν⟩

/-- **the input of H18 for the cut path**, from `EarlierT` alone -/
theorem time_pathO {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → 0 ≤ P.τ → Even d → 4 ≤ d →
      ∀ N, 0 < N → EarlierT b ε P hor d J c R₀ A N → ∀ (h₂ : 2 ≤ d) (q : FH.C86Q.Couplings b ε hor d) (k : ℕ), k < J →
      (∀ᵐ γ ∂Interface.law b ε P hor d J c R₀ N, ∀ e t, 0 ≤ t → t ≤ 1 →
        wchO P J c R₀ N h₂ q 1 e k t γ = (coreO b ε P hor d J c R₀ N h₂ k γ).2 e t) →
      FH.Q84M.TimeInput (pathO P J c R₀ N h₂ q) k := by
  obtain ⟨R₁,h1,H⟩ := lane_bT hD c hc A hA
  refine ⟨R₁,h1,?_⟩
  intro R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he h₂ q k hk hC
  have m := pairT (P := P) (c := c) (R₀ := R₀) (N := N) hD h₂ hk
    fun r ρ τ hp => ((H R₀ hR ε b P hor d J e0 hσ hτ hd h4 N hN he).1 r ρ τ hp).1
  exact time_inputT (Q := pathO P J c R₀ N h₂ q) hD he m id (Measure.QuasiMeasurePreserving.id _)
    (ae_of_all _ fun γ x t _ _ => rfl) hC
end RQ
#print axioms RQ.h8bT
#print axioms RQ.time_pathO
#print axioms RQ.keepT
#print axioms RQ.requestsT
#print axioms RQ.lane_bT
#print axioms RQ.law_okT
#print axioms RQ.correctionT
