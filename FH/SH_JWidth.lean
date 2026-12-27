/-
  Choice of the available mesh at every tested scale, including counts bigger than the side of the parent.
-/
import FH.SH_JDisjoint
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Avg
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12
local notation "er" => ENNReal.ofReal
open FH.QG.SH.MF
open FH.QG.SH.MF.Tr hiding Patch
variable {B : Patch} {V Q : Box} {P P₀ : Params} {c : DConst} {S : State} {lam : Record}
variable {d r s a C t D θ ξ Cb Ca Cp : ℝ} {b : V3_D} {x y : Site}
variable {p z : Pos} {n k cp m : ℕ} {fl : FreeList} {H : Observer} {μ : Mean} {o : Fin 3}
variable {Φ : MPot}
variable {α ε A J L : ℝ}

open FH.F8
variable {F : Tilt Graph.empty} {rk : RankRule} {w : ℝ} {ι : Type}

variable {σ : ℝ}

structure Width (w n σ : ℝ) : Prop where
  min : (mesh 0:ℝ) ≤ w
  nn : 0 ≤ w
  fit : w ≤ 256*n
  charge : w^σ ≤ 256*n^σ
  cost : w^(-1+σ) ≤ 4*n^(σ-1)

theorem width (hd : 256 ≤ d) (hn : 1 ≤ s) (hu : s ≤ 4*d) (hs : 0 < σ) (hh : σ ≤ 1) :
    ∃ w, w ≤ d ∧ Width w s σ := by
  let w := min d (max 256 s)
  have hl : 256 ≤ w := le_min hd (le_max_left _ _)
  have hw : 0 < w := by linarith
  have hf : w ≤ 256 * s := (min_le_right _ _).trans (max_le (by linarith) (by linarith))
  have h4 : s ≤ 4 * w := by
    have h₁ : s / 4 ≤ w := le_min (by linarith) (le_trans (by linarith : s/4 ≤ s) (le_max_right _ _))
    linarith
  refine ⟨w,min_le_left _ _,by norm_num [mesh,b₀];exact hl,hw.le,hf,?_,?_⟩
  · refine (Real.rpow_le_rpow hw.le hf hs.le).trans ?_
    rw [Real.mul_rpow (by norm_num) (by linarith)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) hh) (by positivity)
  · rw [show -1+σ = σ-1 by ring]
    have h1 := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hn) h4 (sub_nonpos.mpr hh)
    rw [Real.mul_rpow (by norm_num) hw.le] at h1
    have h2 : (4:ℝ)^(-1:ℝ) ≤ (4:ℝ)^(σ-1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_neg_one] at h2
    linarith only [h1,mul_le_mul_of_nonneg_right h2
      (Real.rpow_nonneg hw.le (σ-1))]

theorem interfaces_nn (P₀ : Params) (c : DConst) (hp : 0 ≤ Cp) (hs : 0 < P₀.σ) :
    0 ≤ interfaces P₀ c Cp := by
  have h₁ := zero_le_one.trans (series_le hs)
  exact mul_nonneg (cuts_nn _ _ hp) (mul_nonneg (by norm_num) h₁)

theorem border_nn (P₀ : Params) (hp : 0 ≤ Cp) : 0 ≤ border P₀ Cp :=
  add_nonneg (toll_nn _) hp

def rateA (Cb Ca Cp : ℝ) := 1 + Ca + Cp + 2*Cp*Cb^2

def rateB (P₀ : Params) (Cp : ℝ) := 1 + 8*border P₀ Cp

theorem rates (P₀ : Params) (ha : 0 ≤ Ca) (hp : 0 ≤ Cp) (Cb : ℝ) :
    1 ≤ rateA Cb Ca Cp ∧ 1 ≤ rateB P₀ Cp := by
  have := border_nn P₀ hp
  unfold rateA rateB
  constructor
  · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_right ha) hp) (by positivity)
  · exact le_add_of_nonneg_right (by positivity)

#print axioms width
#print axioms rates
end FH.QG.SH.Avg
