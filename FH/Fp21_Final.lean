/-
FH.Fp21_Final. Dyadic marked pressure at every sufficiently small fixed fraction.
-/
import FH.Fp21_Iterate
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Fp21
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.BR FH.HX.Cu FH.RiskF FH.V22
open Classical
local notation "er" => ENNReal.ofReal
variable {X : FHG.Fix3} {Y : Fixd} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b z : Fin 3 → ℝ} {i j : ℕ}
variable {D d : ℝ} {R A : Box} {W : Wit}
variable {P : Params} {a t r ε η e ρ κ v L M : ℝ} {ph : Phase}
variable {cs : ℕ → Case} {q : (Fin 3 → ℝ) → ℝ} {cq Cq : ℝ}
variable {α β σ x m y : ℝ} {ss uu : ℕ → ℝ}

theorem tiny (hy : FixOk Y) (z : Fin 3 → ℝ) :
    ∀ᶠ j : ℕ in atTop, Small Y z (1/2^j) := by
  have hγ := (θ_pos hy).trans hy.g12.2.2
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  have hu := ht.const_mul_atTop (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [ht.eventually_ge_atTop 2,((tendsto_rpow_atTop hγ).comp hu).eventually_ge_atTop
    (n3 z)] with j hj h
  have hp : 0 < (2:ℝ)^j := by positivity
  refine ⟨by positivity,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ hp];linarith
  rw [show 2*((1:ℝ)/2^j) = ((1/2)*2^j:ℝ)⁻¹ by field_simp,
    Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv]
  exact h

theorem mark (d : Data rk X Cs ps Cb C₀ K t) (h : FH.U.Sqv rk (XF X Cs ps) t cs)
    (hq : QOk q cq Cq) (g : FH.U.GAt (XF X Cs ps) cs q) :
    MarkedAt rk (XF X Cs ps) cs q := by
  intro z
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (tiny d.good z)
  refine ⟨j₀,?_⟩
  intro j hj ε he
  have pos := (mul_nonneg hq.1.le (sq_nonneg (n3 z))).trans (hq.2.2 z).1
  let ss := fun n => V22.dyadic (cs n) j
  have f : Fraction cs (1/2^j) ss := by
    refine Eventually.of_forall fun n => ?_
    rw [show ss n = 1/2^j * (cs n).D by unfold ss V22.dyadic;ring,sub_self,abs_zero]
    norm_num
  filter_upwards [prepare d h (h₀ j hj) f,sharp d h g z pos he _ (h₀ j hj) ss f,
    h.old.top.eventually_ge_atTop 1]
    with n p k hd Q lam G Fl a b l g₀ ch flags
  rw [b] at ch flags
  have m := k Q a b G (p.setup.safe p.res.D g₀ p.res.unit ch) Fl flags lam .open_ l trivial
  let c := sub (XF X Cs ps) (cs n) (ss n)
  rw [fixed_mass rk c .open_ Q (show plain lam from fun _ y => (l _ y).1)] at m
  have h₁ := FH.K.up_iff.mpr m
  rw [show c.g = Real.exp (-(lifted (XF X Cs ps) (cs n))) from
    sub_g (zero_le_one.trans hd)] at h₁
  exact h₁.trans (EReal.coe_le_coe_iff.mpr (le_of_eq (by unfold volumeRate;ring)))

theorem fixed_fraction (d : Data rk X Cs ps Cb C₀ K t) (cq Cq : ℝ) :
    V22.Fixed rk (XF X Cs ps) cq Cq :=
  ⟨t,fun _ h _ hq g => mark d h hq g⟩

#print axioms fixed_fraction
end FH.Fp21
