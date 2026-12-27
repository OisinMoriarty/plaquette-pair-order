/-
From a single generation in the finite path model to the real potential
on the cover. Both field values use the same torus chart.
-/
import FH.Y7_Fibre
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Y7
open FH.R6
open FH.C FH.HI FH.PA
open FH.PB hiding AB AB_fin all_le fib_sum mem_shift mkS mrX mrX_shift NB new_sum old_sum pin_agr prefB prefB_empty prefB_nopin prefB_periods prefB_reads prefB_shape prefB_zero prefS_of prefTB stB SymT valB valB_diff VB
open FHG hiding Fld C17

open FH.E8 (A2 inc_num)

def align (y : FHG.Fld) : FHG.Fld := { hor := y.hor }

theorem cx_align (y : FHG.Fld) : FH.W.cx (align y) = 0 := by
  funext i; fin_cases i <;> simp [align,FH.W.cx]

def changeY (P : FHG.Fld → MPot) (y : FHG.Fld) (X : Finset Cell) (ω : History) (mk : FHG.Marks) :=
  P y X ω mk - P (align y) X ω mk

variable {D : Local} {b : SBas D} {cst : CstF} {F : Fix3} {q : Par} {μ m : ℝ} {n : ℕ} [NeZero n] {y : FHG.Fld} {g : ℝ} {i : ℕ}
variable {mG : MeasurableSpace (ML (pmC n n (Pm' D F q μ m) y.hor))} {ok : Finset (pmC n n (Pm' D F q μ m) y.hor).Cell → ML (pmC n n (Pm' D F q μ m) y.hor) → Prop}
local notation "𝐜" => cq cst F q
local notation "δ" => Cst.del 𝐜 q.R₀ (i+1)
set_option maxHeartbeats 1200000 in
theorem one (hc : 𝐜.Ok) (hR : 1 ≤ q.R₀) (p0 : Pre5 mG ok agB 𝐜 q.R₀ i (stB D b cst F q μ m n n y.hor g i).1 (stB D b cst F q μ m n n y.hor g i).2)
    (p1 : Pre5 mG ok agB 𝐜 q.R₀ (i + 1) (stB D b cst F q μ m n n y.hor g (i + 1)).1 (stB D b cst F q μ m n n y.hor g (i + 1)).2) 
    (hn : 1 + (n:ℝ) ≤ 211 * 𝐜.ϱ * 𝐜.Rj q.R₀ i)
    {ε : ℝ} (hε : 0 < ε) (ht : 2 * A2 𝐜 / ε ≤ q.R₀)
    (hy : y.nm ≤ δ / 2)
    (rep : ∀ k ≤ i+1, ∀ Z : FHG.Fld, ‖FH.W.cx Z‖ ≤ 𝐜.del q.R₀ k →
      prefB D b cst F q μ m k Z g = prefTB D b cst F q μ m n n k Z g)
    (ω : History) (mk : FHG.Marks) (z : Cell) (T : Finset (Finset Cell)) (hT : ∀ X ∈ T, z ∈ X) :
    ∑ X ∈ T, |changeY (fun Y => prefB D b cst F q μ m (i+1) Y g) y X ω mk -
         changeY (fun Y => prefB D b cst F q μ m i Y g) y X ω mk| ≤
      ε / 2 * (1/2)^i * y.nm := by
  classical
  have cy := (FHGR.U.R3.cx_le y).trans hy
  have dp := PF.del_pos hc hR (i+1)
  have py : ‖FH.W.cx y‖ ≤ δ := by linarith
  have zy : ‖FH.W.cx (align y)‖ ≤ δ := by rw [cx_align,norm_zero];exact dp.le
  have y0 : 0 ≤ y.nm := Real.sqrt_nonneg _
  have di := FH.BR.del_anti hc hR i
  have c4 := hc.pos.2.2.2.2
  have ri := FH.R6.Rj0 hc hR i
  have K0 : 0 ≤ 𝐜.C4 * 𝐜.Rj q.R₀ i ^ 9 * Real.exp (-(𝐜.lam q.R₀ i * 2 ^ i)) := by positivity
  have fs := fib_sum p1 K0 (n:=n) le_rfl le_rfl z T hT
  have A0 : 0 ≤ 16 / δ^2 * y.nm := by positivity
  have bb := inc_num hc hR i hn hε ht (b:=Real.sqrt y.nm)
  rw [Real.sq_sqrt y0] at bb
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left fs A0) bb)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ => ?_
  unfold changeY
  dsimp only
  rw [rep _ le_rfl _ py,rep _ le_rfl _ zy,rep i (Nat.le_succ i) _ (py.trans di),
      rep i (Nat.le_succ i) _ (zy.trans di)]
  unfold prefTB
  by_cases hz : g = 0 ∧ pinIn X ω
  · simp only [if_pos hz,sub_self,abs_zero]
    split_ifs <;> positivity
  simp only [if_neg hz]
  by_cases hf : fits n n X
  · simp only [if_pos hf]
    rw [cx_align]
    simp only [show (align y).hor = y.hor from rfl]
    have e := fibre (T := img n n X) hc hR p0 p1 cy ((hf.1.image _).image _) (Shw (d:=n) (J:=n) (FH.shiftCells (sA n X) (sT n X) X)
      (ω.shift (sA n X) (sT n X))) (mrX n n (FH.shiftCells (sA n X) (sT n X) X) (mkS (sA n X) (sT n X) mk))
    have ar : ∀ a b c d : ℝ, a-b-(c-d) = a-c-(b-d) := fun _ _ _ _ => by ring
    rw [ar]
    refine e.trans ?_
    have bh : ‖FH.W.cx y‖ ≤ y.nm := FHGR.U.R3.cx_le _
    have a1 : (1:ℝ) ≤ (1 + (FH.cdiam X:ℝ)) ^ 6 := one_le_pow₀ (by simp)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bh
      (by positivity)) ENNReal.toReal_nonneg).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right A0 a1) ENNReal.toReal_nonneg)
  · simp [hf]
end FH.Y7
#print axioms FH.Y7.one

