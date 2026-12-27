/-
Q84_Assembly. The field `h13` of FH.R8.Assertions8 from explicitly named
inputs, in the order of parameters used by AtAl:

  D, c, Cβ  >  M (microscopic)  >  F (exponents)  >  Rates(Df,Λ,r₀,ε₀)
    >  δ(Df,Λ,r₀,ε₀,·) with limit 0  >  thresholds  >  L₁  >  ε, L, μ, β
    >  one path law  >  p, u, f, d.

Discharged here: H.11 (Q84), H.10 (D84), H18, H20 and all sums of
H.12 and H.13 (J86), and the exact side of the third derivative (V84).
NOT discharged, and only assumed in `Law` and `Field`: the probed path law
itself. The theorem below is conditional on `Inputs`.
-/
import FH.V84_Third
import FH.J86D_Budget
import FH.J86D_Path
import FH.D84G_LocalCell
import FH.Q84K_H18
import FH.R8_All

open MeasureTheory FH.HI FH.HR FH.Q84M FH.J86 FH.J86D.Join
noncomputable section
namespace FH.Q84

/-- Constants C_* that may depend on the exponents and on (Df,Λ,r₀,ε₀), as
the actual `cq cst F q` does, but not on R₀, ε, L, β, μ.
(Cs, cs) are those of (H12). -/
structure Rates where
  Cs : ℝ
  cs : ℝ
  shifts : ℝ
  density : ℝ
  current : ℝ
  product : ℝ
  primitive : ℝ
  linked : ℝ
  sample : ℝ
  Cs_pos : 0 < Cs
  cs_pos : 0 < cs
  shifts_nn : 0 ≤ shifts
  density_nn : 0 ≤ density
  current_nn : 0 ≤ current
  product_nn : 0 ≤ product
  primitive_nn : 0 ≤ primitive
  linked_nn : 0 ≤ linked
  sample_nn : 0 ≤ sample

/-- Inputs on the law alone, at one point. No field f or offset d occurs.
* `probes`: H.6, H.7 at orders one and two in a, z, l (group A);
* `modulus`: H.9, almost surely at each fixed pair of times (group A);
* `h8`: (H8) with ten powers of the diameter (group A);
* `time`: H.8(b) (group B). -/
structure Law (D : Local) (p : Pt) (Q : HR.Path p.L) {α : Type} (B : Book p.L Q.J α)
    (U : E.Shifts Q.J) (M νt δ η : ℝ) (r : Rates) : Prop where
  clock : p.β = D.τ * (Q.J : ℝ)
  wf : ∀ k < Q.J, D84G.LocalWf Q k
  nonneg : ∀ i k ω, 0 ≤ E.count Q i k ω
  left : J86S.LeftVersion Q
  eta : η ≤ (Nn p.L ^ 40)⁻¹
  probes : ∀ k < Q.J, D84P.Probes Q k M η δ
  modulus : ∀ k < Q.J, ∀ i s t, 0 ≤ s → s < t → t ≤ 1 → t - s ≤ 1/2 →
    ∀ᵐ ω ∂Q.ℙ, Q.inc Q.Dl i k s t ω ≤ varpi r.Cs r.cs νt δ p.R₀ (t - s)
  h8 : B.H8 10 δ
  card : (U.card : ℝ) ≤ r.shifts
  time : ∀ k < Q.J, TimeInput Q k

/-! ## H.10 and H18 from the law -/
section law
variable {D : Local} {p : Pt} {Q : HR.Path p.L} {α : Type} {B : Book p.L Q.J α}
  {U : E.Shifts Q.J} {M νt δ η : ℝ} {r : Rates}

/-- coefficient of (H16) for supports of size 50ρ² -/
def maxC (M νt : ℝ) (r : Rates) : ℝ := D84G.rowPrice M 50 r.Cs r.cs νt

theorem maxC_nn (M νt : ℝ) (r : Rates) : 0 ≤ maxC M νt r :=
  mul_nonneg (Real.sqrt_nonneg _) (D84C.depthCost_pos _ _ _).le

theorem Law.maxOn (h : Law D p Q B U M νt δ η r) (hM : 0 ≤ M) (hν : 0 < νt) (hd : δ ≤ 1)
    {k : ℕ} (hk : k < Q.J) {F : Link p.L → ℕ → ℝ → Q.Ω → ℝ} (hF : F = Q.A ∨ F = Q.C) :
    MaxOn Q F k 1 50 (maxC M νt r) (1 + 4/νt) := by
  intro w ρ hρ _ hw
  refine D84G.H16_local (R₀ := p.R₀) (h.wf k hk) hF hM (by norm_num) r.Cs_pos r.cs_pos hν h.eta hd
    (h.probes k hk) w hρ hw ?_
  intro j i m hm
  have hhalf := (D84G.clock_mesh r.Cs_pos r.cs_pos hν hρ).1
  have hs := D84G.tick_step j m
  have hp : (0:ℝ) < ((2:ℝ)^j)⁻¹ := by positivity
  have := h.modulus k hk i (D84G.tick j m) (D84G.tick j (m+1)) (D84G.tick_nonneg j m)
    (by linarith) (D84G.tick_le_one hm) (hs.le.trans hhalf)
  rwa [hs] at this

/-- H.10(a) with genuine integrability. -/
theorem Law.counts (h : Law D p Q B U M νt δ η r) (hM : 0 ≤ M) (hd : δ ≤ 1) (hJ : 0 < Q.J) :
    E.Counts Q (3*M) := by
  have key (k : Fin Q.J) (i : Link p.L) : Integrable (E.count Q i k) Q.ℙ ∧
      (∫ ω, E.count Q i k ω ∂Q.ℙ) ≤ 3*M := by
    obtain ⟨G, hg, hP⟩ := (h.wf k k.isLt).realize
    obtain ⟨hi, hm⟩ := D84P.first_mean hP hM (D84G.eta_one h.eta) hd
      (D84G.keep_probes hg (h.probes k k.isLt))
    have he : (D84G.localPath Q k G).inc (D84G.localPath Q k G).K i k 0 1 =ᵐ[Q.ℙ] E.count Q i k := by
      filter_upwards [hg] with ω hω
      exact D84G.keep_inc Q.K i k 0 1 hω
    exact ⟨(hi i).congr he, (integral_congr_ae he).symm.le.trans (hm i)⟩
  exact ⟨(h.wf 0 hJ).prob, by positivity, h.nonneg, fun i k => (key k i).1, fun i k => (key k i).2⟩

end law

/-- (H18) for all laws. The constant depends on M, νt and (C_*, c_*) of (H12). -/
theorem osc_exists (M νt : ℝ) (r : Rates) : ∃ o : ℝ, 0 < o ∧ ∀ (L : ℕ) [NeZero L], Even L →
    ∀ (a : HI.Site L) (u : ℝ), PU a u → ∀ (f : Link L → HI.Site L → ℝ),
      PartOf HY.prof a u f → ∀ (d : Link L → ℝ) (Q : HR.Path L) (k : ℕ),
      MaxOn Q Q.A k 1 50 (maxC M νt r) (1 + 4/νt) → MaxOn Q Q.C k 1 50 (maxC M νt r) (1 + 4/νt) →
      TimeInput Q k → H18Cell Q f d k o :=
  H18_prof (1 + 4/νt) (maxC_nn M νt r)

def osc (M νt : ℝ) (r : Rates) : ℝ := (osc_exists M νt r).choose

/-- All normalizations of the summation part, fixed before R₀. -/
def costs (D : Local) (hD : D.Good) {M : ℝ} (hM : 0 ≤ M) (νt : ℝ) (r : Rates) : Costs where
  clock := D.τ⁻¹
  shifts := r.shifts
  density := r.density
  current := r.current
  count := 3*M
  product := r.product
  primitive := r.primitive
  linked := r.linked
  osc := osc M νt r
  sample := r.sample
  clock_nn := (inv_pos.mpr hD.τpos).le
  shifts_nn := r.shifts_nn
  density_nn := r.density_nn
  current_nn := r.current_nn
  count_nn := by positivity
  product_nn := r.product_nn
  primitive_nn := r.primitive_nn
  linked_nn := r.linked_nn
  osc_nn := (osc_exists M νt r).choose_spec.1.le
  sample_nn := r.sample_nn

/-- The inputs of the summation part that concern the law only. -/
theorem Law.core {D : Local} (hD : D.Good) {p : Pt} {Q : HR.Path p.L} {α : Type}
    {B : Book p.L Q.J α} {U : E.Shifts Q.J} {M νt δ η : ℝ} {r : Rates}
    (h : Law D p Q B U M νt δ η r) (hM : 0 ≤ M) (hν : 0 < νt) (h0 : 0 ≤ δ) (hd : δ ≤ 1)
    (hβ : 0 < p.β) (he : Even p.L) {a : HI.Site p.L} {u : ℝ} (hu : PU a u)
    {f : Link p.L → HI.Site p.L → ℝ} (hf : PartOf HY.prof a u f) (d : Link p.L → ℝ) :
    Core Q B U f d (costs D hD hM νt r) δ p.β := by
  have hJ : 0 < Q.J := by
    rcases Nat.eq_zero_or_pos Q.J with hz | hz
    · have := h.clock
      rw [hz, Nat.cast_zero, mul_zero] at this
      exact (hβ.ne' this).elim
    · exact hz
  refine ⟨h.h8, h.counts hM hd hJ, h.left, fun k => ?_, ?_, h.card, hβ.le, h0, hd⟩
  · exact (osc_exists M νt r).choose_spec.2 p.L he a u hu f hf d Q k
      (h.maxOn hM hν hd k.isLt (Or.inl rfl)) (h.maxOn hM hν hd k.isLt (Or.inr rfl))
      (h.time k k.isLt)
  · exact (clock_eq hD.τpos h.clock).le

/-! ## The field identities -/

/-- Inputs at one field f and offset d, on the same law (group A together
with the exact side of (H22)). `ρ` stands for the normalization
pf² / Zper of H.7; only 1/2 ≤ ρ ≤ 2 is used.
* `density`: second derivative in v, v at one deterministic time per cell;
* `third`: the limit of the l, v, v derivative; its exact value is the
  matrix quantity V84.third, not a free number;
* `fourth`: (H22) with the expansion of the fourth derivative. S is the
  part of the four partitions that do not join the two pairs. -/
structure Field (D : Local) (p : Pt) (Q : HR.Path p.L) {α ι : Type} [Countable α]
    (B : Book p.L Q.J α) (U : E.Shifts Q.J) (ev : J86S.Events Q ι)
    (f : Link p.L → HI.Site p.L → ℝ) (d : Link p.L → ℝ) (c : Costs) (ρ : ℝ) : Prop where
  density : ∃ s : J86S.DensityMoment Q f d (J86S.exactMoment D p f d) c.sample,
    s.Admitted B c.density U
  third : ∃ (Y : J86S.Third Q α) (R : J86S.Rates Q α),
    Y.Valid (.series inferInstance) B B f c.density c.current U ∧
    R.Valid B f d c.linked ∧
    ev.A f d + R.one B (.series inferInstance) + R.two B (.series inferInstance) f +
      Y.mean (.series inferInstance) + R.four B (.series inferInstance) f -
      ρ * V84.third D p f d ≤ Nn p.L * p.β
  fourth : ∃ (S : Q.Ω → ℂ) (T : Fin 11 → ℝ), (∀ᵐ ω ∂Q.ℙ, (S ω).re = 0) ∧
    Parts Q B U ev f d c T ∧
    ρ * (p.β * chiF p.β (two (Hmu D p.L p.ε p.μ)) (FW D (Wfld f d))) -
      ((∫ ω, (S ω * S ω).re ∂Q.ℙ) + ∑ k, T k) ≤ Nn p.L * p.β

/-- **(H21) at one point** from the law and the field identities. -/
theorem h21_at {D : Local} (hD : D.Good) {p : Pt} {Q : HR.Path p.L} {α ι : Type} [Countable α]
    {B : Book p.L Q.J α} {U : E.Shifts Q.J} {ev : J86S.Events Q ι} {M νt δ η ρ : ℝ} {r : Rates}
    (h : Law D p Q B U M νt δ η r) (hM : 0 ≤ M) (hν : 0 < νt) (h0 : 0 ≤ δ)
    (hβ : 0 < p.β) (he : Even p.L) {a : HI.Site p.L} {u : ℝ} (hu : PU a u)
    {f : Link p.L → HI.Site p.L → ℝ} (hf : PartOf HY.prof a u f) {d : Link p.L → ℝ}
    {C F : ℝ} (k : Kernel f C F)
    (hs : (costs D hD hM νt r).total C F ^ 2 * δ ≤ 1) (h1 : 1/2 ≤ ρ) (h2 : ρ ≤ 2)
    (hfd : Field D p Q B U ev f d (costs D hD hM νt r) ρ) :
    chiF p.β (two (Hmu D p.L p.ε p.μ)) (FW D (Wfld f d)) ≤
      (16 * V84.triC F + 60) *
        (Nn p.L + ∑ e, (HI.gib p.β (two (Hmu D p.L p.ε p.μ)) (Wfld f d e * Wfld f d e)).re) := by
  set c := costs D hD hM νt r with hc
  obtain ⟨hd1, hs1⟩ := Costs.small h0 hs
  have core := h.core hD hM hν h0 hd1 hβ he hu hf d
  have hw : 0 ≤ ∑ i, J86S.exactMoment D p f d i := Finset.sum_nonneg fun i _ => by
    have := FH.HX.gib_sq (two_herm (Hmu_herm D p.L p.ε p.μ)) p.β (Wfld f d i)
    rwa [HY.Wfld_he] at this
  have hN : 0 ≤ Nn p.L := by unfold Nn; positivity
  have h3 := V84.third_le hD p hβ.le k.sup k.point d
  have hC3 := V84.triC_nn k.sup
  have mom : Moments D p Q B U ev f d c (2 * V84.triC F) 1 := by
    obtain ⟨Y, R, hY, hR, hi⟩ := hfd.third
    refine ⟨hw, zero_le_one, hfd.density, Y, R, ρ * V84.third D p f d, Nn p.L * p.β, hY, hR, hi,
      ?_, (one_mul _).ge⟩
    have : ρ * V84.third D p f d ≤ 2 * |V84.third D p f d| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans
        (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    linarith
  have mm := mom.mm hβ.le
  obtain ⟨g, hg, hb, hA⟩ := mom.budget core k
  obtain ⟨S, T, hS, hT, hid⟩ := hfd.fourth
  obtain ⟨t0, tk⟩ := hT.bounds core k hg
  set t := c.total C F with ht
  set X := MM D p f d with hX
  set b := J86S.budget Q g with hbdef
  have b0 : 0 ≤ b := J86S.budget_nonneg Q g
  have tp : 0 < t := c.pos C F
  have hj : c.join C F ≤ t := c.join_le C F
  have NM : Nn p.L * p.β ≤ X := le_add_of_nonneg_right (mul_nonneg hβ.le hw)
  have cb : t * δ * b ≤ X := by
    calc t * δ * b ≤ t * δ * (t * X) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = t^2 * δ * X := by ring
      _ ≤ 1 * X := mul_le_mul_of_nonneg_right hs mm
      _ = X := one_mul _
  have cn : t * δ * (Nn p.L * p.β) ≤ X :=
    (mul_le_mul_of_nonneg_right hs1 (by positivity)).trans (by rw [one_mul]; exact NM)
  have ca : ev.A f d ≤ (2 * V84.triC F + 2) * X :=
    hA.trans (mul_le_mul_of_nonneg_right (by linarith) mm)
  have jb : c.join C F * δ * b ≤ X :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj h0) b0).trans cb
  have tk' (j : Fin 11) (hj0 : j ≠ 0) : T j ≤ 2 * X := by
    refine (tk j hj0).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj h0)
      (by positivity)).trans ?_)
    rw [mul_add]; linarith
  have ts : ∑ j : Fin 11, T j ≤ (4 * ev.A f d + X) + 10 * (2 * X) := by
    rw [Fin.sum_univ_succ]
    have : ∑ j : Fin 10, T j.succ ≤ ∑ _j : Fin 10, 2 * X :=
      Finset.sum_le_sum fun j _ => tk' _ (Fin.succ_ne_zero j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this; linarith
  have sq : (∫ ω, (S ω * S ω).re ∂Q.ℙ) ≤ 0 := integral_nonpos_of_ae (hS.mono fun _ hω => HY.sq_im hω)
  set χ := chiF p.β (two (Hmu D p.L p.ε p.μ)) (FW D (Wfld f d)) with hχ
  have fin : ρ * (p.β * χ) ≤ (8 * V84.triC F + 30) * X := by linarith
  have fin' : p.β * χ ≤ 2 * ((8 * V84.triC F + 30) * X) := by
    rcases le_total 0 (p.β * χ) with hp | hp
    · nlinarith
    · exact hp.trans (by positivity)
  refine le_of_mul_le_mul_left ?_ hβ
  refine fin'.trans (le_of_eq ?_)
  rw [hX]; unfold MM; ring

/-! ## Order of the parameters and both temperature windows -/

/-- **The remaining inputs of h13.** `δ` may use the constants chosen before
R₀; for fixed values of those it must tend to 0. The law may depend on every
parameter of the point; the field identities are required on that one law. -/
def Inputs [FHGR.U.Item3] (rk : FHG.RankRule) (D : Local) (hD : D.Good) (Mo : FHG.Model) : Prop :=
  ∀ c Cβ : ℝ, 0 < c → c < Cβ → ∃ (M : ℝ) (hM : 0 ≤ M),
    ∀ F : FHG.Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = Mo.τ →
      ∃ (r : ℝ → ℝ → ℝ → ℝ → Rates) (δ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : FHG.Thr),
        (∀ Df Λ r₀ ε₀, Filter.Tendsto (δ Df Λ r₀ ε₀) Filter.atTop (nhds 0)) ∧
        (∀ Df Λ r₀ ε₀ R₀, 0 ≤ δ Df Λ r₀ ε₀ R₀) ∧
        ∀ q : FHG.Par, ∃ L1 : ℕ, ∀ ε, FHG.Par.Ok F t { q with ε := ε } →
          ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ μ, FH.HX.SupH rk Mo F q ε μ L →
            ∀ β, Allowed D.τ L β → (BLow L β ∨ BHigh c Cβ L β) →
              ∃ (Q : HR.Path L) (α ι : Type) (_ : Countable α) (B : Book L Q.J α)
                (U : E.Shifts Q.J) (ev : J86S.Events Q ι) (η ρ : ℝ),
                1/2 ≤ ρ ∧ ρ ≤ 2 ∧
                Law D ⟨q.R₀, ε, L, β, μ⟩ Q B U M F.νt (δ q.Df q.Λ q.r₀ q.ε₀ q.R₀) η
                  (r q.Df q.Λ q.r₀ q.ε₀) ∧
                ∀ (a : HI.Site L) (u : ℝ), PU a u → ∀ f : Link L → HI.Site L → ℝ,
                  PartOf HY.prof a u f → ∀ d : Link L → ℝ, (∀ e, |d e| ≤ (Nn L)^5) →
                    Field D ⟨q.R₀, ε, L, β, μ⟩ Q B U ev f d (costs D hD hM F.νt (r q.Df q.Λ q.r₀ q.ε₀)) ρ

/-- The cutoff R₀ is large enough once the finitely many constants above it
are known. -/
theorem cutoff {δ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : ∀ Df Λ r₀ ε₀, Filter.Tendsto (δ Df Λ r₀ ε₀) Filter.atTop (nhds 0))
    (A : ℝ → ℝ → ℝ → ℝ → ℝ) :
    ∃ R : ℝ → ℝ → ℝ → ℝ → ℝ, ∀ Df Λ r₀ ε₀ R₀, R Df Λ r₀ ε₀ ≤ R₀ →
      A Df Λ r₀ ε₀ * δ Df Λ r₀ ε₀ R₀ ≤ 1 := by
  have key (Df Λ r₀ ε₀ : ℝ) : ∃ R : ℝ, ∀ R₀, R ≤ R₀ →
      A Df Λ r₀ ε₀ * δ Df Λ r₀ ε₀ R₀ ≤ 1 := by
    have ht := (h Df Λ r₀ ε₀).const_mul (A Df Λ r₀ ε₀)
    rw [mul_zero] at ht
    exact Filter.eventually_atTop.mp ((ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ => le_of_lt)
  choose R hR using key
  exact ⟨R, hR⟩

theorem h13x_of_inputs [FHGR.U.Item3] {rk : FHG.RankRule} {D : Local} (hD : D.Good)
    {Mo : FHG.Model} (h : Inputs rk D hD Mo) : FH.HX.Pe.H13x rk D Mo HY.prof := by
  obtain ⟨C, G, hC, hG, hk⟩ := of_H11 H_11_prof
  intro c Cβ hc hcC
  obtain ⟨M, hM, h⟩ := h c Cβ hc hcC
  refine ⟨16 * V84.triC G + 60, by have := V84.triC_nn hG; linarith, fun F hF hτ => ?_⟩
  obtain ⟨r, δ, t, hlim, hδ, h⟩ := h F hF hτ
  obtain ⟨R, hR⟩ := cutoff hlim fun a b e g => (costs D hD hM F.νt (r a b e g)).total C G ^ 2
  refine ⟨⟨t.Df0, fun a b e g => max (t.Rmin a b e g) (R a b e g), t.em, t.pos⟩, fun q => ?_⟩
  obtain ⟨L1, h⟩ := h q
  refine ⟨L1, fun ε ok L nz ev hL μ hS β hA hr a u hu f hf d hd => ?_⟩
  have ok' : FHG.Par.Ok F t { q with ε := ε } :=
    FH.HX.Pe.Ok_mono ok le_rfl (fun _ _ _ _ => le_max_left _ _) le_rfl
  obtain ⟨Q, α, ι, hα, B, U, evs, η, ρ, h1, h2, hl, hfd⟩ := h ε ok' L nz ev hL μ hS β hA hr
  have hβ : 0 < β := by
    obtain ⟨m, hm, rfl⟩ := hA
    have hL' : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero nz.out
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have := hD.τpos
    positivity
  have hs := hR q.Df q.Λ q.r₀ q.ε₀ q.R₀ ((le_max_right _ _).trans ok.R.2)
  exact h21_at hD (p := ⟨q.R₀, ε, L, β, μ⟩) hl hM hF.ok.s.1 (hδ _ _ _ _ _) hβ ev hu hf
    (hk L ev a u hu f hf) hs h1 h2 (hfd a u hu f hf d hd)

/-- **The exact field `h13`** of FH.R8.Assertions8 for the actual rank rule
and prefix, conditional on `Inputs`. -/
theorem h13_of_inputs [FHGR.U.Item3] {D : Local} (hD : D.Good) {rk₀ : FH.B.RankRule}
    {b : FH.PA.SBas D} {cst : FH.PA.CstF}
    (h : Inputs (FH.T.pull (FH.W.rkF rk₀)) D hD (FH.P.modelP D (FH.R6.prefB D b cst))) :
    FH.HX.Pe.H13x (FH.T.pull (FH.W.rkF rk₀)) D (FH.P.modelP D (FH.R6.prefB D b cst)) FH.HY.prof :=
  h13x_of_inputs hD h

end FH.Q84
#print axioms FH.Q84.Law.maxOn
#print axioms FH.Q84.Law.core
#print axioms FH.Q84.h21_at
#print axioms FH.Q84.h13_of_inputs
