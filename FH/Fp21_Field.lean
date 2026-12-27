/-
FH.Fp21_Field. The B10 constraint at a fixed fraction, for the field normalized at the parent.
-/
import FH.Fp21_Parent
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

theorem strength (hy : FixOk Y) (hm : SameP Y.P₀ c.P)
    (hs : 1 ≤ s) (hu : s ≤ c.D) :
    c.D^(-(Y.κ₁*Y.P₀.p₁ + Y.P₀.δ)) ≤ s^(-c.P.δ) * amp c.P (er (lifted Y c)) s := by
  have hd := hs.trans hu
  have hp := zero_lt_one.trans_le hs
  have hd' := hp.trans_le hu
  have hθ := (div_lt_iff₀ hy.g12.1).1 hy.g5.1
  have ha : c.D^(-(Y.κ₁*Y.P₀.p₁)) ≤ amp c.P (er (lifted Y c)) s := by
    refine le_trans ?_ (le_max_right _ _)
    refine le_min ?_ ?_
    · rw [hm.2.2.2.2.1]
      exact (Real.rpow_le_rpow_of_exponent_le hd (neg_le_neg hθ.le)).trans
        (Real.rpow_le_rpow_of_nonpos hp hu (neg_nonpos.mpr (θ_pos hy).le))
    · rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal
        (show 0 ≤ lifted Y c from Real.rpow_nonneg hd'.le _),hm.2.2.2.2.2.1,
        lifted,← Real.rpow_mul hd'.le,mul_neg]
  rw [same_δ hm,neg_add_rev,Real.rpow_add hd']
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hp hu
    (neg_nonpos.mpr (by unfold Params.δ; linarith [hy.g11.1]))) ha
    (Real.rpow_nonneg hd'.le _) (Real.rpow_nonneg hp.le _)

theorem field (hy : FixOk Y) (sm : Small Y z a) :
    ∀ᶠ D : ℝ in atTop, ∀ c : Case, c.D = D → SameP Y.P₀ c.P →
      ∀ s : ℝ, 1 ≤ s → s ≤ 2*a*D →
      B10 c.P s (er (lifted Y c)) (V22.scale c z) := by
  filter_upwards [FH.small_pow (neg_lt_neg hy.g6) (n3 z) one_pos,eventually_ge_atTop 1]
    with D k one c eq hm s lo hi
  subst D
  rw [B10,n3_scale (by linarith),hm.2.1]
  have hn : 0 ≤ Y.P₀.γ := (θ_pos hy).le.trans hy.g12.2.2.le
  refine le_min ?_ ?_
  · have h := mul_le_mul_of_nonneg_left sm.2.2
      (Real.rpow_nonneg (by linarith : 0 ≤ c.D) (-Y.P₀.γ))
    rw [mul_comm (c.D^(-Y.P₀.γ)) ((2*a)^(-Y.P₀.γ)),
      ← Real.mul_rpow (by linarith [sm.1]) (by linarith)] at h
    exact h.trans (Real.rpow_le_rpow_of_nonpos (by linarith) hi (neg_nonpos.mpr hn))
  · rw [mul_comm,one_mul] at k
    exact k.trans (strength hy hm lo
      (hi.trans (mul_le_of_le_one_left (by linarith) sm.2.1)))

#print axioms field
end FH.Fp21
