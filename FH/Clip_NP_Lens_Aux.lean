/-
At y=0 select a jointly measurable representative for each eligible
coefficient and retain the pointwise read and size properties off its
usual exceptional set. The representative is used only under integrals.
-/
import FH.Clip_NP_Lens_Total
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Lens
open FH.RiskH.Lens
open Classical
open FH.R5 (TC TCl)
open FHG (er)

variable {M : PM} {g : ℝ}
  {A : Finset M.Cell → M.Hist → M.Hist → Prop}
  {U : Pot M} {F : Fam M g} {L : Label M g} {j : ℕ} {x : M.Pt}
  {G : ML M} {Q : M.Cb} {n : ℕ} {q : Tr M n}
  (f : Basis A j U F)
local notation "Rj" => f.c.Rj f.R₀ j

structure Test (f : Basis A j U F) (L : Label M g) where
  fit : f.Fit L
  gd : L.Θ₀ → Prop
  h : (M.Hist × ML M) × L.Θ → ℂ
  ae : ∀ᵐ θ ∂L.π₀, gd θ
  mh : letI := f.mG; Measurable h
  eq : ∀ θ, gd θ → ∀ s : L.Smp, (∀ i, TCl (L.x i) (L.r i) (s i)) →
    ∀ ω G, L.f ω G θ s 0 = h ((ω, G), (θ, s))
  rd : ∀ θ, Gd L gd θ → ∀ ω ω' G, A L.S ω ω' →
    h ((ω,G),θ) = h ((ω',G),θ)
  bd : ∀ θ, Gd L gd θ → ∀ ω G, ‖h ((ω,G),θ)‖ ≤ L.A

theorem has_test (e : f.Fit L) : Nonempty (Test f L) := by
  obtain ⟨gd,ae,funh,good⟩ := e.o.gd
  obtain ⟨h,mh,eq⟩ := funh 0
  refine ⟨⟨e,gd,h,ae,mh,eq,?_,?_⟩⟩
  · rintro ⟨θ,s⟩ ⟨t,hs⟩ ω ω' G a
    rw [← eq _ t _ hs,← eq _ t _ hs]
    exact (good _ t _ hs).1 (ω,G) (ω',G) 0 ⟨a,rfl⟩
  · rintro ⟨θ,s⟩ ⟨t,hs⟩ ω G
    rw [← eq _ t _ hs]
    have hk : 0 ≤ f.c.κ := by linarith [f.hc.k,le_max_right f.c.Ccl 0]
    refine ((good _ t _ hs).2.1 ω G 0 (f.dy _)).trans ?_
    exact (mul_le_of_le_one_right (mul_nonneg e.o.A0 (Real.exp_pos _).le)
      (ind01 L ω G s).2).trans (mul_le_of_le_one_right e.o.A0
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hk (Nat.cast_nonneg _)))))

abbrev Basis.E := Real.exp (8 * f.c.Cv * Rj^3)
theorem Basis.ebd (hx : TC M x Rj Q) (ω : M.Hist) (G : ML M) :
    ‖Complex.exp (U.on (M.cells Q) 0 ω G)‖ ≤ f.E := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
    (CN.on_le f.md f.hc f.th f.st hx (f.dy j) ω G))

variable {f} (t : Test f L)
theorem Test.valid : ∀ᵐ θ ∂L.π, Gd L t.gd θ := Gd_ae t.fit.o t.ae

include t in
theorem Test.deep (hq : TC M L.anchor Rj Q) (θ : L.Θ) :
    ∀ z ∈ L.marks θ.1, 0 < M.depth Q (M.mcell z) :=
  fun z hz => f.positive hq (t.fit.S (t.fit.o.inside _ z hz))

private theorem at_second {E W : Type} [MeasurableSpace E] [MeasurableSpace W]
    {Z : E → W → ℂ} (m : Measurable fun p : E × W => Z p.1 p.2) (x : E) :
    Measurable (Z x) := m.comp (measurable_const.prodMk measurable_id)

theorem Test.meas (q : Tr M n) (i : Fin n) (e : M.Ext) (θ : L.Θ) :
    Measurable (NIh U L t.h 0 q i θ) := by
  exact at_second (Z := fun p : (Tr M n × M.Ext) × L.Θ => NIh U L t.h 0 p.1.1 i p.2)
    (NIm f.md f.st.pot t.fit.o t.mh 0 i) ((q,e),θ)

abbrev Test.r (q : Tr M n) (i : Fin n) (e : M.Ext) (θ : L.Θ) : ℂ :=
  ∫ ω, NIh U L t.h 0 q i θ ω ∂M.ker g (q.2 i) (L.marks θ.1) e

theorem Test.meas2 (q : Tr M n) (i : Fin n) (e : M.Ext) :
    Measurable (t.r q i e) :=
  (NIm2 f.md f.st.pot t.fit.o t.mh 0 i).comp
    (measurable_const (a:=(q,e)) |>.prodMk measurable_id)

theorem Test.int (q : Tr M n) (i : Fin n) (e : M.Ext) :
    Nint U L 0 q i e = ∫ θ, t.r q i e θ ∂L.π :=
  Nint_eq f.md f.st.pot t.fit.o t.ae t.eq q i e

theorem Test.size (hq : TCl L.anchor Rj q) (i : Fin n) {θ : L.Θ} (ht : Gd L t.gd θ)
    (ω : M.Hist) : ‖NIh U L t.h 0 q i θ ω‖ ≤ f.E * L.A := by
  simp only [NIh, f.md.balg.wi0, one_mul, norm_mul]
  refine (mul_le_of_le_one_right (by positivity) (prodI _ q i _ _)).trans ?_
  exact mul_le_mul (f.ebd (hq i) ω _) (t.bd _ ht _ _) (norm_nonneg _) (Real.exp_pos _).le
end FH.RiskH.NP.Lens
#print axioms FH.RiskH.NP.Lens.Test.size
#print axioms FH.RiskH.NP.Lens.has_test
