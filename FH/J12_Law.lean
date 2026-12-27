/- Cost of failure in a rigid translation of the core is sufficient
   even when each prescribed exterior is almost maximising. -/
import FH.J12_Average
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J12
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params}
  {lam : Record} {b z v : V3_D} {n k cp : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ : ℝ}

variable {P₀ : Params} {c : DConst} {A : PriorPreds}
    {g : ℕ → V3_D → ℝ} {q : V3_D → ℝ} {Ok : State → ℝ → Prop}
    {R : Run A P₀ c} {cper Cq : ℝ} {j : ℕ}


def Law (R : Run A P₀ c) (cp : ℕ) (z v : V3_D) (k : ℕ) (hk : 5 ≤ k) (ω : ℝ) :=
  ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    let S := R.S n; let D := R.D n; let Q := Qj D j; let a := aR S.P D
    ∀ lam, Best S c.str Q (a • z) lam → ∀ o : Site, cheap S Q lam a ω z v k hk cp o

lemma average (h0 : 0 ≤ c.str)
    (sn : ∀ᶠ n in atTop, ∃ Φ, FH.KQ.Sup (R.S n) Φ)
    (cp' : (cp:ℝ) = c.cP) (p : Law R cp z v k hk ω) :
    ∃ j₁, ∀ j ≥ j₁, ∀ᶠ n in atTop,
    let S := R.S n; let D := R.D n; let Q := Qj D j; let a := aR S.P D
    ∀ lam, Best S c.str Q (a • z) lam →
    ∀ o : Site, ∃ V : ℝ → Box,
      (∀ θ ∈ phases, Eligible Q (dj D j) cp o k hk θ (V θ)) ∧
      er (1/2) ≤ ∫⁻ θ in phases, prob S Q lam a ω z v (V θ) k hk := by
  obtain ⟨j₀,t⟩ := eventually_atTop.1 p
  refine ⟨j₀,fun j hj => ?_⟩
  filter_upwards [t j hj,J8.side_est R j z 0 one_pos,room R k j cp',sn] with n low sz rm sup
  intro S D Q a lam h o
  obtain ⟨Φ,hs⟩ := sup
  refine select (exact_Q D j) rm hs ?_ ?_ (low lam h o)
  · exact (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (Real.exp_pos _)) (FH.KQ.low_iff.1 h.near)).ne'
  · have f := J8.fixed (R.ok n) h0 hs
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (FH.KQ.crude hs f.mu f.nu sz.2.2.2 (FH.R8.cube_long _) lam)

theorem d17_of_law [FHGR.U.Item3] {C₁ C₂ : ℝ}
    (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16) (pos : 0 ≤ c.cμ)
    (p4 : FH.KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (sup : ∀ R : Run A P₀ c, (∀ n, Ok (R.S n) (R.D n)) →
      ∀ᶠ n in atTop, ∃ Φ, FH.KQ.Sup (R.S n) Φ)
    (hc : 0 < cper) (j16 : K.J16 A P₀ c Ok cper Cq)
    (law : ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) →
      ∀ (g : ℕ → V3_D → ℝ) (q : V3_D → ℝ), Density R g q →
      ∀ cp : ℕ, (cp : ℝ) = c.cP → b₀ ∣ cp →
      ∀ z v, HasGrad q z v → ∀ (k : ℕ) (hk : 5 ≤ k), ∀ ω > 0,
        Law R cp z v k hk ω) : X.D_17'c A P₀ c Ok :=
  d17_of_average h0 h16 pos p4 sup hc j16 fun R ok g q lim cp cp' dv z v hg k hk ω hw =>
    average h0 (sup R ok) cp' (law R ok g q lim cp cp' dv z v hg k hk ω hw)

end FH.J12
#print axioms FH.J12.d17_of_law
