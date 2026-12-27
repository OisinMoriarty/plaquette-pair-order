/- Choose the activity reduction and the prefix threshold before all witness parameters. -/
import FH.I17_Crude
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {P : Params} {p M V : ℝ} {y : Ev} {ℓ : List Ev}
open FH.T

def dampCost (Y : Fixd) (Cs : ℝ) := 2 * Y.P₀.τ * Cs + 3 + Cs

def start (Y : Fixd) (Cs ps : ℝ) := max 256 (4 * dampCost Y Cs / ps)

def penalty (Y : Fixd) (ps : ℝ) := max 1 (Real.log (4 * (4224 * Y.P₀.τ) / ps))

def smallField (Cs ps : ℝ) := min 1 (ps / 8 / (4 + Cs))

theorem penalty_pos (Y : Fixd) (ps : ℝ) : 0 < penalty Y ps := lt_of_lt_of_le zero_lt_one (le_max_left ..)

theorem smallField_pos (hc : 0 < Cs) (hp : 0 < ps) : 0 < smallField Cs ps :=
  lt_min zero_lt_one (by positivity)

theorem penalty_le (Y : Fixd) (hp : 0 < ps) :
    Real.exp (-penalty Y ps) * (4224 * Y.P₀.τ) ≤ ps / 4 := by
  have ht := Y.P₀.hτ
  have h := Real.exp_le_exp.mpr (show Real.log (4 * (4224 * Y.P₀.τ) / ps) ≤ penalty Y ps from le_max_right ..)
  rw [Real.exp_log (by positivity),div_le_iff₀ hp] at h
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith only [h]

variable {Y : Fixd}
theorem small_eps (h : FH.U.SPrior rk Y c)
    (hs : start Y Cs ps ≤ c.Df) (hp : 0 < ps) :
    dampCost Y Cs * c.P.ε₀ ≤ ps / 4 := by
  have a := (div_le_iff₀ hp).mp ((le_max_right ..).trans hs)
  have e := mul_le_mul_of_nonneg_right a h.par.2.2.2.1
  linarith only [e,mul_le_mul_of_nonneg_right h.par.2.2.2.2.2 hp.le]

theorem cheap (h : FH.U.SPrior rk Y c) (hs : start Y Cs ps ≤ c.Df)
    (hp : 0 < ps) (hC : Y.Cst = Cs) (hps : Y.pst = ps) :
    cycle c.P (ps/4) + Real.exp (-penalty Y ps) * (4224 * c.P.τ) ≤ c.P.p := by
  have e := small_eps h hs hp
  have v := (abs_le.mp h.std.2.2).1
  have u := h.std.1
  rw [hC,hps] at v
  rw [hC] at u
  unfold cycle
  unfold dampCost at e
  rw [h.same.1]
  linarith only [hp,e,v,mul_le_mul_of_nonneg_left u Y.P₀.hτ.le,penalty_le Y hp]

theorem ceiling (h : FH.U.SPrior rk (XF X Cs ps) c) (hc : 0 ≤ Cs)
    (hp : 0 < ps) (hb : n3 b ≤ smallField Cs ps) :
    Ceiling (damp c.P G b A (ps/8) M) (ps/4) := by
  intro Q a l
  have hv := volume_nn Q
  have y := (le_div_iff₀ (by positivity : (0:ℝ)<4+Cs)).mp
    (hb.trans (min_le_right ..))
  have z := mul_le_mul (abs_le_n3 b 2) (mean_bound h hc)
    (show 0 ≤ 2 + |c.P.ν| by positivity) ((abs_nonneg _).trans (abs_le_n3 b 2))
  have e : |occupation Q a l - c.P.ν * Q.vol| ≤ (2 + |c.P.ν|)*Q.vol := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hv,add_mul]
    exact add_le_add (BR.occ_bounds Q a l) le_rfl
  have k := mul_le_mul_of_nonneg_left e (abs_nonneg (b 2))
  rw [← abs_mul] at k
  have u := mul_le_mul_of_nonneg_right (z.trans y) hv
  simp only [damp]
  linarith only [(le_abs_self _).trans k,u,
    mul_le_mul_of_nonneg_left (inside_le A Q) (show 0 ≤ ps/8 by positivity)]

#print axioms cheap
#print axioms ceiling
end FH.I17
