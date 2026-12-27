/-
Size of the common torus and bound on the accumulated amplification.
-/
import FH.CY_Compare
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.HI FH.C13
open FH.CN (LCbrS CstLC)
open FH.R6.CN (thin)
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI)
variable {D₀ : Local} {b : SBas D₀} {cst : CstF} {rk : FHG.RankRule}
  {F : Fix3} {q : Par} {Cl μ m S g H u χ t p : ℝ} {i j n : ℕ}
  {t1 t4 : Fix3 → Thr} {f : FHG.Fld}

theorem Bridge.window (r : Bridge rk b cst Cl F q) (hρ : 0 ≤ F.rh)
    (hk : stop F q u ≠ 0) :
    let k := stop F q u
    let n : ℝ := sid (FHG.Rj F q k)
    1 ≤ n ∧ (k:ℝ) ≤ n ∧ n ≤ 211 * F.rh * Real.log (2+u)^F.M₀ := by
  intro k n
  have kn : 200 * FHG.Rj F q k ≤ n := (sid_ge _).1
  have kr := r.r2 k
  have kk : (k:ℝ) < 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k))
  have kw : (2:ℝ)^k ≤ FHG.Rj F q k := by
    rw [←r.radius]
    exact r.ready.ctl.weight _
  refine ⟨by linarith,by linarith,?_⟩
  have s : n ≤ 211 * FHG.Rj F q k := by
    dsimp only [n,sid]
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 100 * FHG.Rj F q k by linarith)]
  refine s.trans ?_
  have h : k-1 < stop F q u := Nat.sub_lt (Nat.pos_of_ne_zero hk) (by norm_num)
  have hs : FHG.Rj F q k = F.rh * FHG.Rj F q (k-1) := by
    have hk' : 0 < k := Nat.pos_of_ne_zero hk
    unfold FHG.Rj
    rw [show F.rh^k = F.rh^((k-1)+1) by rw [Nat.sub_add_cancel hk'],pow_succ]
    ring
  rw [hs,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (stop_small h) (by positivity)

theorem growth (h : 1 ≤ H) (k : ℕ) (hk : (k:ℝ) ≤ H)
    (g0 : 0 ≤ g) (hg : g ≤ Real.exp (-(t*u^χ))) :
    H*H*H*fee (envelope H) g (16*k) ≤ Real.exp (257*H^7 - t*u^χ) := by
  have h0 : 0 ≤ H := zero_le_one.trans h
  have e : H*H*H ≤ Real.exp (H^7) := by
    rw [show H*H*H = H^3 by ring]
    exact (pow_le_pow_right₀ h (show 3 ≤ 7 by norm_num)).trans
      (by linarith [Real.add_one_le_exp (H^7)])
  have ef : (envelope H)^(16*k) ≤ Real.exp (256*H^7) := by
    unfold envelope
    rw [← Real.exp_nat_mul]
    push_cast
    exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hk (pow_nonneg h0 6)])
  unfold fee
  refine (mul_le_mul e (mul_le_mul hg ef (by unfold envelope;positivity)
    (Real.exp_pos _).le) (by unfold envelope;positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add]
  exact le_of_eq (by congr 1;ring)

#print axioms Bridge.window
#print axioms growth
end FH.CY
