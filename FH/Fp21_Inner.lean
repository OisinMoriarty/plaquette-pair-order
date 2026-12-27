/-
FH.Fp21_Inner. Uniform central price for all placements, including spatial rounding and the parent field.
-/
import FH.Fp21_Ready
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

theorem inner (h : FH.U.Sq rk Y cs) (g : FH.U.GAt Y cs q)
    (sm : Small Y z a) (f : Fraction cs a ss) (he : 0 < η) :
    ∀ᶠ n in atTop, ∀ R : Box, R.IsCube → R.s = ss n/16 →
       Inner (sub Y (cs n) (ss n)) (V22.scale (cs n) z) R
         (((cs n).P.p + volumeRate (cs n)*(q z+η/2))*R.vol) := by
  have ha := sm.1
  have hl := sm.2.1
  have hx := g (fun _ => a/16) (fun _ => ⟨by positivity,by linarith⟩) z (η/2) (by positivity)
  filter_upwards [hx,h.top.eventually_ge_atTop 1024,f] with n k hd side R cube len lam E hw hu
  rw [abs_le] at side
  obtain ⟨base,eq,l₁,l₂⟩ := cube
  rw [len] at l₁
  have hm := (h.pri n).same
  rw [abs_le] at l₁
  norm_num [b₀] at l₁
  have lo := mul_le_mul_of_nonneg_right hl (show 0 ≤ (cs n).D by linarith)
  have w : |(R.L1:ℝ) - a/16*(cs n).D| ≤ b₀ := by
    norm_num [abs_le,b₀];constructor <;> linarith
  have u : (R.L1:ℝ) ≤ (cs n).D := by linarith
  have z₀ := Real.exp_pos (-(lifted Y (cs n)))
  have hh := k R lam E _ base w (by rw [←eq];exact w)
    (by rw [l₂,len];norm_num [b₀,abs_le];constructor <;> linarith)
    (by rw [l₂,len];linarith) u (by rw [←eq];exact u) hw hu z₀.le le_rfl
  rw [sub_g (by linarith : 0 ≤ (cs n).D)]
  unfold V22.scale volumeRate
  rw [hm.2.1]
  exact hh.trans (EReal.coe_le_coe_iff.mpr (le_of_eq (by ring)))

#print axioms inner
end FH.Fp21
