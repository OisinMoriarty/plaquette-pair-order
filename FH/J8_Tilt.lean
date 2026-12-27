/- D.17' from a tilted lower bound on the mass of good records. Taking
   the same finite family at a nearby tilt makes the estimate uniform in
   the number and location of the chosen records. -/
import FH.J8_Near
import FH.J8_Interp
import FH.X_D17pp
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J8
open FH FH.DR FH.T.U FH.R8 FH.R8.Q
variable {P₀ : Params} {c : DConst} {A : PriorPreds}
    {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ}

variable {Ok : State → ℝ → Prop} {R : Run A P₀ c} {cper Cq : ℝ}

structure Cells (P : Params) (a ω : ℝ) (v : V3_D) (V : Box) (k : ℕ) (hk : 5 ≤ k)
    (F : Finset ℕ) (d : ℕ → CoreDatum) (G : ∀ i, Set (Fin (d i).n → ℝ))
    : Prop extends Family (coreBox V k hk) F d G where
  good : ∀ i ∈ F, ∀ ts ∈ G i, X.CoreRec P a ω v V k hk ((d i).rcd ts)

def Tilt (A : PriorPreds) (P₀ : Params) (c : DConst) (Ok : State → ℝ → Prop) : Prop :=
  ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) →
    ∀ (g : ℕ → V3_D → ℝ) (q : V3_D → ℝ), Density R g q →
  ∀ cp : ℕ, (cp : ℝ) = c.cP → b₀ ∣ cp →
  ∀ z v, HasGrad q z v → ∀ (k : ℕ) (hk : 5 ≤ k), ∀ ω > 0, ∀ δ > 0,
  ∃ c₁ > 0, ∃ j₁, ∀ j ≥ j₁, ∀ᶠ n in atTop,
  ∀ o : Site, ∃ Θ : Set ℝ, MeasurableSet Θ ∧ Θ ⊆ Set.Ico 0 1 ∧ ENNReal.ofReal c₁ ≤ volume Θ ∧
  ∀ θ ∈ Θ, ∃ V : Box, V.IsNearCube 0 ∧ V.s = dj (R.D n) j ∧
    (cp : ℤ) ∣ V.x1 - o.1 ∧ (cp : ℤ) ∣ V.x2 - o.2 ∧ (∃ i : ℤ, V.t0 = θ + i) ∧
    ∃ (F : Finset ℕ) (d : ℕ → CoreDatum) (G : ∀ i, Set (Fin (d i).n → ℝ)),
      Cells (R.S n).P (aR (R.S n).P (R.D n)) ω v V k hk F d G ∧
      lower ((R.S n).P.p * (coreBox V k hk).vol +
        aR (R.S n).P (R.D n)^2 * (coreBox V k hk).vol * (q z - δ))
        (mass (R.S n) (aR (R.S n).P (R.D n) • z) (coreBox V k hk) F d G)

theorem d17_of_tilt [FHGR.U.Item3] {C₁ C₂ : ℝ}
    (h0 : 0 ≤ c.str) (pos : 0 ≤ c.cμ)
    (p4 : KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (sup : ∀ R : Run A P₀ c, (∀ n, Ok (R.S n) (R.D n)) →
      ∀ᶠ n in atTop, ∃ Φ, KQ.Sup (R.S n) Φ)
    (hc : 0 < cper) (j16 : K.J16 A P₀ c Ok cper Cq)
    (h : Tilt A P₀ c Ok) : X.D_17'c A P₀ c Ok := by
  intro R ok g q lim cp cp' dv z v hg k hk ω hw
  obtain ⟨j₀,jl⟩ := j16 R ok g q lim
  have hq : ∀ w, cper * V3_D.sq w ≤ q w := fun w => ge_of_tendsto (lim.2 w)
    ((eventually_ge_atTop j₀).mono fun j hj => (jl j hj w).1)
  have fen := fenchel hc hq z v
  obtain ⟨t,ht,ex⟩ := ray hg z (half_pos hw)
  have hd : 0 < tolerance t ω := by unfold tolerance; positivity
  obtain ⟨c₁,hc₁,j₁,hh⟩ := h R ok g q lim cp cp' dv z v hg k hk ω hw _ hd
  refine ⟨c₁,hc₁,j₁,fun j hj => ?_⟩
  have r := rect16 h0 pos p4 (sup R ok) lim
  filter_upwards [hh j hj, near r (ratio_pos j) (z + t • z) hd, at_core R k hk j,
    sup R ok] with n H u c0 pot
  intro o
  obtain ⟨Θ,m,s,l,p⟩ := H o
  obtain ⟨Φ,hΦ⟩ := pot
  refine ⟨Θ,m,s,l,fun θ hθ => ?_⟩
  obtain ⟨V,hV,e,x,y,b,F,d,G,good,mass₁⟩ := p θ hθ
  refine ⟨V,hV,e,x,y,b,F,d,G,good.inj,fun i hi =>
    ⟨good.ok i hi,good.meas i hi,fun ts hts => ⟨good.times i hi ts hts,
      (good.good i hi ts hts).2⟩⟩,?_⟩
  have sp := c0 V hV e
  have hp := zero_lt_one.trans_le (R.one n)
  have hv := lt_of_lt_of_le (by have := ratio_pos j; positivity) (vol_low sp (ratio_pos j) hp)
  exact combine hΦ ht hw (mul_pos (by unfold aR; positivity) hv) ex fen mass₁
    (u _ sp good.toFamily)

end FH.J8
#print axioms FH.J8.d17_of_tilt
