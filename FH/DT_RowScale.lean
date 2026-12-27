/-
Uniform choice of the bottom level of the spatial tree, and absorption of the deterministic parts of its charge.
-/
import FH.DT_RowExtra
import FH.DT_Three
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Rows
open Classical
variable {P : Params} {Q : Box} {lam : Record} {T : Tile} {m j n : ℕ} {r H C : ℝ} {hm : 0 < m}
  {y : Site × ℝ} {h : THist} {p : ℝ → Bool} {θ : ℝ}

variable {d A' C' : ℝ}

structure Shape (P : Params) (d : ℝ) : Prop where
  σ : 0 < P.σ
  h : 0 < P.h₀
  c : 0 < P.C₀
  B : (1024:ℝ) ≤ P.B
  side : (P.B:ℝ) ≤ d
  growth : 16*(P.B:ℝ)*P.C₀ ≤ P.h₀*d^P.σ
  thr : Real.exp 1 ≤ threshold P d

theorem shape_uniform (P₀ : Params) (c : DConst) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ S, StateOk P₀ c S → Shape S.P m := by
  by_cases h : ∃ S, StateOk P₀ c S
  swap
  · exact ⟨0,fun _ _ S u => False.elim (h ⟨S,u⟩)⟩
  obtain ⟨S,hs⟩ := h
  obtain ⟨N,hN⟩ := Charge.rates_uniform P₀ c
  have s : 0 < P₀.σ := hs.same.σ ▸ hs.exp.σpos
  have t : 0 < P₀.h₀ := hs.same.h₀ ▸ hs.d1.h0pos
  have u : ∀ᶠ m : ℕ in atTop, ∀ S, StateOk P₀ c S → Shape S.P m := by
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop P₀.B,
      tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1)),
      tendsto_natCast_atTop_atTop.eventually (ev_power s (16*(P₀.B:ℝ)*P₀.C₀) t)]
      with m hm hB hL hG T hT
    refine ⟨hT.exp.σpos,hT.d1.h0pos,hT.d1.C0pos,?_,?_,?_,hL.trans (hN m hm T hT).ln⟩
    · have q := hT.d1.cPb
      norm_num [b₀] at q
      linarith [hT.d1.BcP]
    · rw [hT.same.B]
      exact_mod_cast hB
    · rw [hT.same.B,hT.same.C₀,hT.same.h₀,hT.same.σ]
      simpa only [Real.rpow_zero,mul_one] using hG
  exact eventually_atTop.1 u

def depth (P : Params) (d : ℝ) (j : ℕ) := min (lastLevel P.B d - j) (lastLevel 1 (d^(3*P.σ)))
def scale (P : Params) (n : ℕ) : ℝ := 4*((n:ℝ)+1)/P.h₀
def cap (P : Params) (d : ℝ) : ℝ := P.C₀*d^(2*P.σ)
def L : ℝ := 1 + (Real.log 2)⁻¹

theorem Shape.one (a : Shape P d) : 1 ≤ d := by linarith [a.B,a.side]
theorem Shape.pos (a : Shape P d) : 0 < d := by linarith [a.one]
theorem Shape.third (a : Shape P d) : 1 ≤ d^(3*P.σ) :=
  Real.one_le_rpow a.one (by linarith [a.σ])

theorem scale_pos (a : Shape P d) (n : ℕ) : 0 < scale P n := by
  have hh := a.h
  unfold scale
  positivity

theorem depth_last (hj : j ≤ lastLevel P.B d) :
    j + depth P d j ≤ lastLevel P.B d := by
  unfold depth
  omega

theorem depth_cap (a : Shape P d) (j : ℕ) : (2:ℝ)^depth P d j ≤ d^(3*P.σ) :=
  le_trans (pow_le_pow_right₀ (by norm_num) (min_le_right _ _)) (last_pow a.third 1)

theorem levels (a : Shape P d) (hj : j ≤ lastLevel P.B d) :
    (depth P d j:ℝ)+1 ≤ L*(1+Real.log d) := by
  have h := Real.log_le_log (by positivity) (last_pow a.one P.B)
  rw [Real.log_pow] at h
  have t : (depth P d j:ℝ) ≤ lastLevel P.B d := by
    exact_mod_cast (show depth P d j ≤ lastLevel P.B d by have := depth_last hj; omega)
  have l := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have k := (le_div_iff₀ l).2 h
  rw [div_eq_mul_inv] at k
  unfold L
  linarith [Real.log_nonneg a.one,inv_pos.mpr l]

theorem depth_lower (a : Shape P d) (hj : j ≤ lastLevel P.B d)
    (hr : d^(3*P.σ) ≤ rj d j) : d^(3*P.σ) ≤ 2*P.B*2^depth P d j := by
  have b : 1 ≤ (P.B:ℝ) := by linarith [a.B]
  have b0 : 0 < P.B := by exact_mod_cast b
  unfold depth
  rcases le_total (lastLevel P.B d - j) (lastLevel 1 (d^(3*P.σ))) with h|h
  · rw [min_eq_left h]
    have h' := (FH.Fin.lastLevel_spec _ _ b0 a.side).2
    rw [← Nat.add_sub_of_le hj,pow_add,← div_div] at h'
    exact hr.trans ((div_lt_iff₀ (by positivity)).1 h').le
  · rw [min_eq_right h]
    have h' := (FH.Fin.lastLevel_spec 1 (d^(3*P.σ)) (by norm_num) (by simpa using a.third)).2
    push_cast at h'
    exact le_trans ((div_lt_iff₀ (by positivity)).1 h').le (by gcongr)


theorem depth_rest (a : Shape P d) (hj : j ≤ lastLevel P.B d)
    (hr : d^(3*P.σ) ≤ rj d j) :
    rest (rj d j) (scale P (depth P d j)) (cap P d) (depth P d j) (rj d j)
      ≤ P.h₀*(rj d j)^3/2 := by
  have b : 0 < (P.B:ℝ) := by linarith [a.B]
  have e : d^P.σ*d^(2*P.σ) = d^(3*P.σ) := by
    rw [← Real.rpow_add a.pos]; ring_nf
  have h : 8 * cap P d ≤ P.h₀*2^depth P d j := by
    have hd := a.pos
    have p := mul_le_mul_of_nonneg_right a.growth (Real.rpow_nonneg hd.le (2*P.σ))
    rw [mul_assoc P.h₀,e] at p
    have q := mul_le_mul_of_nonneg_left (depth_lower a hj hr) a.h.le
    unfold cap
    apply le_of_mul_le_mul_left _ b
    linarith
  have v : 0 < rj d j := lt_of_lt_of_le (by linarith [a.third]) hr
  have r (x : ℝ) (x0 : 0 < x) (n : ℕ) (h : 8 * cap P d ≤ P.h₀*2^n) :
      rest x (scale P n) (cap P d) n x ≤ P.h₀*x^3/2 := by
    have h0 := a.h
    unfold rest scale
    refine le_trans (b:=P.h₀*x^3/4 + P.h₀*x^3/4) (add_le_add ?_ ?_) (by linarith)
    · field_simp
      nlinarith [show 0 < P.h₀*x^3 by positivity]
    · rw [div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right h (pow_nonneg x0.le 3)]
  exact r _ v _ h

theorem small (a : Shape P d) (hr : rj d j ≤ d^(3*P.σ)) (Q : Box) (lam : Record) :
    bsL P (rj d j) j Q lam ≤ 6*d^(2+5*P.σ) := by
  have d0 := a.pos
  refine (bs_small (by unfold rj; positivity) _ _ _ _).trans ?_
  rw [Real.rpow_add d0,Real.rpow_two]
  refine le_trans (b:=6*(d^2*rj d j)) (le_of_eq ?_) (by
    gcongr
    exact hr.trans (Real.rpow_le_rpow_of_exponent_le a.one (by linarith [a.σ])))
  unfold rj
  rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,mul_comm 2 j,pow_mul]
  field_simp

end Rows
end FH.DT
#print axioms FH.DT.Rows.shape_uniform
#print axioms FH.DT.Rows.depth_rest
#print axioms FH.DT.Rows.small

