import FH.H22_Price
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {x y : Site} {a u : Node}
    {C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

theorem no_charge (h : V22.Selected rk cs ws es n U) :
    ∀ᶠ v in (U : Filter V22.Trial), (cs v.1).Hact = ⊤ → ((ws v.1).h v.2).M = 0 := by
  filter_upwards [h.support] with v s y
  obtain ⟨_,p⟩ := s
  have u : value (cs v.1) (ws v.1) (cs v.1).g v.2 ≠ 0 :=
    left_ne_zero_of_mul (right_ne_zero_of_mul p.2)
  rw [show (cs v.1).g = 0 by simp [Case.g,gOf,y]] at u
  exact inactive u

theorem debt_zero (h : Genuine rk c w fl) (a : (w.h fl).M = 0) (Y : Fixd) :
    debt Y c w fl = 0 := by
  have m := h.absM
  rw [a,Nat.cast_zero,abs_nonpos_iff] at m
  simp [debt,a,m]

theorem dues_nn (h : V22.Selected rk cs ws es n U)
    (r : V22.Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg)
    (f : V22.Regular cs) (u : FixOk Y) :
    ∀ᶠ v in (U : Filter V22.Trial), 0 ≤ dues Y cs ws v := by
  obtain ⟨ε,_,p,e⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_of_ne_zero r.nonzero)
  have t := price_away r f u le_rfl (ENNReal.ofReal_pos.mp p) (by rwa [zero_add])
  filter_upwards [genuine h r,no_charge h,h.top.eventually t] with v g a b
  rcases b with z|z
  · exact (debt_zero g (a z) Y).symm.le
  have d := one_pos.trans (f.large v.1)
  have k : 0 < (cs v.1).a := amp_pos _ _ d
  rw [mul_zero,radius,le_div_iff₀ k,zero_mul] at z
  rw [dues,debt,M22.time_eq]
  exact div_nonneg (mul_nonneg z (sub_nonneg.mpr g.absM)) (by positivity)

#print axioms dues_nn
end FH.H22
