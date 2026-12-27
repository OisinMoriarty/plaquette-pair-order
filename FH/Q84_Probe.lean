/-
Q84_Probe. The two field identities of Q84_Assembly.Field are reduced to
statements that compare ordered matrix traces at positive mollifier width
with effective expectations. The exact limits of the traces are proved
(V84T, V84J); only the effective side is left in `FieldP`.
-/
import FH.Q84_Assembly
import FH.V84J_Four

open MeasureTheory Filter Topology FH.HI FH.HR FH.Q84M FH.J86 FH.J86D.Join
noncomputable section
namespace FH.Q84

/-- l_i at time t, two densities averaged with width h, on the circle;
summed over bonds, divided by the periodic normalization Z. -/
def ex3 (D : Local) (p : Pt) (f : Link p.L → HI.Site p.L → ℝ) (d : Link p.L → ℝ) (Z h : ℝ) : ℝ :=
  ∑ i, (∫ t in (0:ℝ)..p.β, V84T.avg2 h fun s r => V84T.circ p.β (two (Hmu D p.L p.ε p.μ))
    ![Wfld f d i, Wfld f d i, D84G.rate D i] ![t+s, t+r, t]).re / Z

/-- two currents, each with its own averaged density -/
def ex4 (D : Local) (p : Pt) (f : Link p.L → HI.Site p.L → ℝ) (d : Link p.L → ℝ) (Z h : ℝ) : ℝ :=
  (∑ i, ∑ j, ∫ t' in (0:ℝ)..p.β, ∫ t in (0:ℝ)..p.β,
    V84T.avg2 h fun s r => V84T.circ p.β (two (Hmu D p.L p.ε p.μ))
      ![Wfld f d i, Je D.bF i, Wfld f d j, Je D.bF j] ![t+s, t, t'+r, t']).re / Z

theorem ex3_limit (D : Local) (p : Pt) (hβ : 0 < p.β) (f : Link p.L → HI.Site p.L → ℝ)
    (d : Link p.L → ℝ) (Z : ℝ) :
    Tendsto (ex3 D p f d Z) (𝓝[>] 0)
      (𝓝 (pf p.β (two (Hmu D p.L p.ε p.μ)) / Z * V84.third D p f d)) := by
  have hY := two_herm (Hmu_herm D p.L p.ε p.μ)
  have hp := pf_pos hY p.β
  have e : pf p.β (two (Hmu D p.L p.ε p.μ)) / Z * V84.third D p f d =
      ∑ i, ((p.β : ℂ) * (gexp p.β (two (Hmu D p.L p.ε p.μ)) *
        V84.tri (Wfld f d i) (D84G.rate D i)).trace).re / Z := by
    unfold V84.third
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold HI.gib
    rw [Complex.div_ofReal_re, Complex.re_ofReal_mul]
    field_simp
  rw [e]
  exact tendsto_finset_sum _ fun i _ =>
    ((Complex.continuous_re.tendsto _).comp (V84T.three_circle hY hβ _ _)).div_const Z

theorem ex4_limit (D : Local) (p : Pt) (hβ : 0 < p.β) (f : Link p.L → HI.Site p.L → ℝ)
    (d : Link p.L → ℝ) (Z : ℝ) :
    Tendsto (ex4 D p f d Z) (𝓝[>] 0) (𝓝 (pf p.β (two (Hmu D p.L p.ε p.μ)) / Z *
      (p.β * chiF p.β (two (Hmu D p.L p.ε p.μ)) (FW D (Wfld f d))))) := by
  have hY := two_herm (Hmu_herm D p.L p.ε p.μ)
  have hp := (pf_pos hY p.β).ne'
  refine ((V84J.h22_exact D p.ε p.μ hβ f d).const_mul
    (pf p.β (two (Hmu D p.L p.ε p.μ)) / Z)).congr fun h => ?_
  unfold ex4
  field_simp

/-- What is left at one field: density moment, and the EFFECTIVE sides
(E3, E4) of the third and fourth derivative at width h > 0, with their
residual bounds and limits. No matrix limit and no matrix bound occurs. -/
structure FieldP (D : Local) (p : Pt) (Q : HR.Path p.L) {α ι : Type} [Countable α]
    (B : Book p.L Q.J α) (U : E.Shifts Q.J) (ev : J86S.Events Q ι)
    (f : Link p.L → HI.Site p.L → ℝ) (d : Link p.L → ℝ) (c : Costs) (Z : ℝ) : Prop where
  density : ∃ s : J86S.DensityMoment Q f d (J86S.exactMoment D p f d) c.sample,
    s.Admitted B c.density U
  third : ∃ (E3 : ℝ → ℝ) (Y : J86S.Third Q α) (R : J86S.Rates Q α),
    (∀ᶠ h in 𝓝[>] (0:ℝ), |ex3 D p f d Z h - E3 h| ≤ Nn p.L * p.β) ∧
    Y.Valid (.series inferInstance) B B f c.density c.current U ∧
    R.Valid B f d c.linked ∧
    Tendsto E3 (𝓝[>] 0) (𝓝 (ev.A f d + R.one B (.series inferInstance) +
      R.two B (.series inferInstance) f + Y.mean (.series inferInstance) +
      R.four B (.series inferInstance) f))
  fourth : ∃ (E4 : ℝ → ℝ) (S : Q.Ω → ℂ) (T : Fin 11 → ℝ),
    (∀ᶠ h in 𝓝[>] (0:ℝ), |ex4 D p f d Z h - E4 h| ≤ Nn p.L * p.β) ∧
    (∀ᵐ ω ∂Q.ℙ, (S ω).re = 0) ∧ Parts Q B U ev f d c T ∧
    Tendsto E4 (𝓝[>] 0) (𝓝 ((∫ ω, (S ω * S ω).re ∂Q.ℙ) + ∑ k, T k))

theorem FieldP.field {D : Local} {p : Pt} (hβ : 0 < p.β) {Q : HR.Path p.L} {α ι : Type}
    [Countable α] {B : Book p.L Q.J α} {U : E.Shifts Q.J} {ev : J86S.Events Q ι}
    {f : Link p.L → HI.Site p.L → ℝ} {d : Link p.L → ℝ} {c : Costs} {Z : ℝ}
    (h : FieldP D p Q B U ev f d c Z) :
    Field D p Q B U ev f d c (pf p.β (two (Hmu D p.L p.ε p.μ)) / Z) := by
  refine ⟨h.density, ?_, ?_⟩
  · obtain ⟨E3, Y, R, hr, hY, hR, hl⟩ := h.third
    refine ⟨Y, R, hY, hR, ?_⟩
    have := le_of_tendsto ((ex3_limit D p hβ f d Z).sub hl).abs hr
    linarith [(abs_le.mp this).1]
  · obtain ⟨E4, S, T, hr, hS, hT, hl⟩ := h.fourth
    refine ⟨S, T, hS, hT, ?_⟩
    have := le_of_tendsto ((ex4_limit D p hβ f d Z).sub hl).abs hr
    exact (abs_le.mp this).2

/-- The inputs with the exact operator side discharged. `Z` is Z_per. -/
def InputsP [FHGR.U.Item3] (rk : FHG.RankRule) (D : Local) (hD : D.Good) (Mo : FHG.Model) : Prop :=
  ∀ c Cβ : ℝ, 0 < c → c < Cβ → ∃ (M : ℝ) (hM : 0 ≤ M),
    ∀ F : FHG.Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = Mo.τ →
      ∃ (r : ℝ → ℝ → ℝ → ℝ → Rates) (δ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : FHG.Thr),
        (∀ Df Λ r₀ ε₀, Tendsto (δ Df Λ r₀ ε₀) atTop (𝓝 0)) ∧
        (∀ Df Λ r₀ ε₀ R₀, 0 ≤ δ Df Λ r₀ ε₀ R₀) ∧
        ∀ q : FHG.Par, ∃ L1 : ℕ, ∀ ε, FHG.Par.Ok F t { q with ε := ε } →
          ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ μ, FH.HX.SupH rk Mo F q ε μ L →
            ∀ β, Allowed D.τ L β → (BLow L β ∨ BHigh c Cβ L β) →
              ∃ (Q : HR.Path L) (α ι : Type) (_ : Countable α) (B : Book L Q.J α)
                (U : E.Shifts Q.J) (ev : J86S.Events Q ι) (η Z : ℝ),
                1/2 ≤ pf β (two (Hmu D L ε μ)) / Z ∧ pf β (two (Hmu D L ε μ)) / Z ≤ 2 ∧
                Law D ⟨q.R₀, ε, L, β, μ⟩ Q B U M F.νt (δ q.Df q.Λ q.r₀ q.ε₀ q.R₀) η
                  (r q.Df q.Λ q.r₀ q.ε₀) ∧
                ∀ (a : HI.Site L) (u : ℝ), PU a u → ∀ f : Link L → HI.Site L → ℝ,
                  PartOf HY.prof a u f → ∀ d : Link L → ℝ, (∀ e, |d e| ≤ (Nn L)^5) →
                    FieldP D ⟨q.R₀, ε, L, β, μ⟩ Q B U ev f d (costs D hD hM F.νt (r q.Df q.Λ q.r₀ q.ε₀)) Z

theorem InputsP.inputs [FHGR.U.Item3] {rk : FHG.RankRule} {D : Local} {hD : D.Good}
    {Mo : FHG.Model} (h : InputsP rk D hD Mo) : Inputs rk D hD Mo := by
  intro c Cβ hc hcC
  obtain ⟨M, hM, h⟩ := h c Cβ hc hcC
  refine ⟨M, hM, fun F hF hτ => ?_⟩
  obtain ⟨r, δ, t, h1, h2, h⟩ := h F hF hτ
  refine ⟨r, δ, t, h1, h2, fun q => ?_⟩
  obtain ⟨L1, h⟩ := h q
  refine ⟨L1, fun ε ok L nz ev hL μ hS β hA hr => ?_⟩
  obtain ⟨Q, α, ι, hα, B, U, evs, η, Z, r1, r2, hl, hf⟩ := h ε ok L nz ev hL μ hS β hA hr
  have hβ : 0 < β := by
    obtain ⟨m, hm, rfl⟩ := hA
    have hL' : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero nz.out
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have := hD.τpos
    positivity
  exact ⟨Q, α, ι, hα, B, U, evs, η, _, r1, r2, hl, fun a u hu f hp d hd =>
    (hf a u hu f hp d hd).field hβ⟩

/-- **The exact field `h13`** from the effective side only. Conditional. -/
theorem h13_of_inputsP [FHGR.U.Item3] {D : Local} (hD : D.Good) {rk₀ : FH.B.RankRule}
    {b : FH.PA.SBas D} {cst : FH.PA.CstF}
    (h : InputsP (FH.T.pull (FH.W.rkF rk₀)) D hD (FH.P.modelP D (FH.R6.prefB D b cst))) :
    FH.HX.Pe.H13x (FH.T.pull (FH.W.rkF rk₀)) D (FH.P.modelP D (FH.R6.prefB D b cst)) FH.HY.prof :=
  h13_of_inputs hD h.inputs

/-- Check against the field itself. -/
example [FHGR.U.Item3] {T : FH.R5.Tl} {D : Local} {rk₀ : FH.B.RankRule} {b : FH.PA.SBas D}
    {cst : FH.PA.CstF} (a : FH.R8.Assertions8 T D rk₀ b cst) :
    FH.HX.Pe.H13x (FH.T.pull (FH.W.rkF rk₀)) D (FH.P.modelP D (FH.R6.prefB D b cst)) FH.HY.prof :=
  a.h13

end FH.Q84
#print axioms FH.Q84.ex3_limit
#print axioms FH.Q84.ex4_limit
#print axioms FH.Q84.FieldP.field
#print axioms FH.Q84.h13_of_inputsP
