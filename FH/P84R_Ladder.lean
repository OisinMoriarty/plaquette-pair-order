/-
A finite ascending sequence of half-tests controls both kinds of exits.
For an edge the initial scale is the D.4 scale, and the subsequent tests
use the regular one-cube estimate. A flag keeps its original mode and law.
-/
import FH.P84R_Split
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH K Classical
variable {r u v K R gain : ℝ}

theorem expW_add (s t : ℝ) : expW s * expW t = expW (s+t) := by
  rw [expW,expW,expW,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem expW_le (h : u ≤ v) : expW u ≤ expW v :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)

theorem expW_zero : expW 0 = 1 := by simp [expW]

def discount (u : ℝ) := expW (-(u^2)/8)
def paid (u : ℝ) := expW (-(u^2))

theorem rates (hu : 1024 ≤ u) (hv : 2*u ≤ v) (B : ℝ≥0∞) :
    discount v * B + 2*(paid u * B) ≤ discount u * B := by
  have a : paid u ≤ expW (-(u^2)/2) := expW_le (by nlinarith [sq_nonneg u])
  have b : discount v ≤ expW (-(u^2)/2) :=
    expW_le (by nlinarith [pow_le_pow_left₀ (show 0 ≤ 2*u by linarith) hv 2])
  have c : (3:ℝ≥0∞) ≤ expW 2 := by
    rw [show (3:ℝ≥0∞) = ENNReal.ofReal (3:ℝ) by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp 2])
  rw [← mul_assoc,← add_mul]
  refine mul_le_mul' ((add_le_add b (mul_le_mul_left' a 2)).trans ?_) le_rfl
  rw [show ∀ x : ℝ≥0∞, x + 2*x = 3*x from fun x => by ring]
  refine (mul_le_mul' c le_rfl).trans ?_
  rw [expW_add]
  exact expW_le (by nlinarith)

theorem small_premium (hu : 1024 ≤ u) (h : gain ≤ 2*(u/2)^(3/2:ℝ)) :
    expW gain * discount u ≤ 1/8 := by
  have p : 0 < u/2 := by linarith
  have k : 8 ≤ (u/2)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) p.le).mpr (by linarith)
  have w := mul_le_mul_of_nonneg_right k (show 0 ≤ (u/2)^(3/2:ℝ) by positivity)
  rw [← Real.rpow_add p,show (1/2:ℝ)+3/2=2 by norm_num,Real.rpow_two] at w
  have z : gain + -(u^2)/8 + 8 ≤ 0 := by nlinarith
  have c : (8 : ℝ≥0∞) ≤ expW 8 := by
    rw [show (8:ℝ≥0∞) = ENNReal.ofReal (8:ℝ) by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp 8])
  rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))]
  refine (mul_le_mul' le_rfl c).trans ?_
  rw [discount,expW_add,expW_add]
  exact (expW_le z).trans_eq expW_zero

namespace Context
variable {c : Context} {e : Option FHG.Flag} {x : V3} {B : ℝ≥0∞}

def Exit (c : Context) (e : Option FHG.Flag) (x : V3) (u : ℝ) (B : ℝ≥0∞) : Prop :=
  ∀ᵐ v ∂volume.restrict (cubeS (1/8) u),
    c.single e (FHG.cand fixedPhase x u v) ≤ paid u * B

def Above (c : Context) (x : V3) (K u R : ℝ) (B : ℝ≥0∞) : Prop :=
  ∀ v, u ≤ v → K*v ≤ R → c.Exit (some (fresh x v)) x (K*v) B

theorem iterate (a : RkM c.rk) (m : PMeas c.Φ) (k : 2 ≤ K)
    (hu : 1024 ≤ u) (uR : u ≤ R) (first : c.Exit e x u B) (steps : c.Above x K u R B) :
    ∃ v, u ≤ v ∧ v ≤ R ∧ R < K*v ∧
      c.total e ≤ c.total (some (fresh x v)) + discount u * B := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (R/u) (show 1 < K by linarith)
  have last := (div_lt_iff₀ (show 0 < u by linarith)).mp hj
  clear hj
  induction j generalizing e u with
  | zero => rw [pow_zero,one_mul] at last; linarith
  | succ j ih =>
    have one := c.step a m e x (show 0 < u by linarith) first
    have km : 2*u ≤ K*u := by nlinarith
    rcases le_or_gt (K*u) R with h|h
    · have i : u ≤ K*u := by linarith
      obtain ⟨v,vl,vr,stop,w⟩ :=
        ih (show 1024 ≤ K*u by linarith) h (steps u le_rfl h)
          (fun y hy => steps y (i.trans hy)) (by rwa [← mul_assoc,← pow_succ])
      refine ⟨v,i.trans vl,vr,stop,one.trans ((add_le_add w le_rfl).trans ?_)⟩
      rw [add_assoc]
      exact add_le_add le_rfl (rates hu km B)
    refine ⟨u,le_rfl,uR,h,one.trans (add_le_add le_rfl ?_)⟩
    exact (le_add_left le_rfl).trans (rates hu le_rfl B)

theorem ladder (a : RkM c.rk) (m : PMeas c.Φ) (k : 2 ≤ K)
    (hu : 1024 ≤ u) (uR : u ≤ R) (first : c.Exit e x u B) (steps : c.Above x K u R B)
    (small : gain ≤ 2*(u/2)^(3/2:ℝ)) :
    ∃ v, u ≤ v ∧ v ≤ R ∧ R < K*v ∧
      expW gain * c.total e ≤ (1/8)*B + expW gain * c.total (some (fresh x v)) := by
  obtain ⟨v,l,r,t,w⟩ := iterate a m k hu uR first steps
  refine ⟨v,l,r,t,(mul_le_mul_left' w _).trans ?_⟩
  rw [mul_add,add_comm,← mul_assoc]
  exact add_le_add (mul_le_mul' (small_premium hu small) le_rfl) le_rfl

#print axioms rates
#print axioms small_premium
#print axioms iterate
#print axioms ladder
end Context
end FH.P84R
