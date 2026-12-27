/-
Square difference for the unchanged ordinary prefix.
-/
import FH.Clip_NP_Track_Second
import FH.E8_One
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Track
open FH.R6
open FH.C FH.HI FH.PA
open FH.PB hiding AB AB_fin all_le fib_sum mem_shift mkS mrX mrX_shift NB new_sum old_sum pin_agr prefB prefB_empty prefB_nopin prefB_periods prefB_reads prefB_shape prefB_zero prefS_of prefTB stB SymT valB valB_diff VB 
open FHG hiding Fld C17
open FH.R5 (c10T_of2 Mx)
open FH.R6.CN (LCrS LokS StartS)
open FHGR.U (Adm3 LC2 C10T2)
open FH.CN (CstLC ChT canB6_of)
open FH.E8 
variable {D : Local} {b : SBas D} {cst : CstF} {F : Fix3} {q : Par} {μ m : ℝ} {n : ℕ} [NeZero n] {y h : FHG.Fld} {g : ℝ} {i : ℕ}
variable {a : ℝ} {rk : FHG.RankRule}
local notation "𝐜" => cq cst F q
local notation "δ" => Cst.del 𝐜 q.R₀ (i+1)
set_option maxHeartbeats 1200000 in
theorem square (hc : 𝐜.Ok) (hR : 1 ≤ q.R₀) 
    (r : Tower ⟨D,b,cst,F,q,μ,m,g,a,rk⟩ n n y.hor i)
    (hn : 1 + (n:ℝ) ≤ 211 * 𝐜.ϱ * 𝐜.Rj q.R₀ i)
    {ε : ℝ} (hε : 0 < ε) (ht : 2 * A2 𝐜 / ε ≤ q.R₀)
    (hy : y.nm ≤ δ / 2) (hh : h.nm ≤ δ / 2)
    (rep : ∀ k ≤ i+1, ∀ Z : FHG.Fld, ‖FH.W.cx Z‖ ≤ 𝐜.del q.R₀ k →
      prefB D b cst F q μ m k Z g = prefTB D b cst F q μ m n n k Z g)
    (ω : History) (mk : FHG.Marks) (z : Cell) (T : Finset (Finset Cell)) (hT : ∀ X ∈ T, z ∈ X) :
    ∑ X ∈ T, |sec (fun Y => prefB D b cst F q μ m (i+1) Y g) y h X ω mk -
         sec (fun Y => prefB D b cst F q μ m i Y g) y h X ω mk| ≤
      ε / 2 * (1/2)^i * h.nm^2 := by
  classical
  have cy := (FHGR.U.R3.cx_le y).trans hy
  have ch := (FHGR.U.R3.cx_le h).trans hh
  have dp := PF.del_pos hc hR (i+1)
  have py : ‖FH.W.cx (y.add h 1)‖ ≤ δ := by rw [(cx_pm y h).1]; exact (norm_add_le _ _).trans (by linarith)
  have my : ‖FH.W.cx (y.add h (-1))‖ ≤ δ := by rw [(cx_pm y h).2]; exact (norm_sub_le _ _).trans (by linarith)
  have zy : ‖FH.W.cx y‖ ≤ δ := by linarith
  have di := FH.BR.del_anti hc hR i
  have c4 := hc.pos.2.2.2.2
  have ri := FH.R6.Rj0 hc hR i
  have K0 : 0 ≤ 𝐜.C4 * 𝐜.Rj q.R₀ i ^ 9 * Real.exp (-(𝐜.lam q.R₀ i * 2 ^ i)) := by positivity
  have fs := Track.fibre (r.pre _ le_rfl) K0 (n:=n) le_rfl le_rfl z T hT
  have A0 : 0 ≤ 16 / δ^2 * h.nm^2 := by positivity
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left fs A0) (inc_num hc hR i hn hε ht))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ => ?_
  unfold sec
  dsimp only
  rw [rep _ le_rfl _ py,rep _ le_rfl _ my,rep _ le_rfl _ zy,rep i (Nat.le_succ i) _ (py.trans di),
      rep i (Nat.le_succ i) _ (my.trans di),rep i (Nat.le_succ i) _ (zy.trans di)]
  unfold prefTB
  by_cases hz : g = 0 ∧ pinIn X ω
  · simp only [if_pos hz,sub_self,abs_zero]
    split_ifs <;> positivity
  simp only [if_neg hz]
  by_cases hf : fits n n X
  · simp only [if_pos hf]
    rw [(cx_pm y h).1,(cx_pm y h).2]
    have e := Track.second (T := img n n X) r cy ch ((hf.1.image _).image _) (Shw (d:=n) (J:=n) (FH.shiftCells (sA n X) (sT n X) X)
      (ω.shift (sA n X) (sT n X))) (fun _ h => show_on hf (fun p => hz ⟨p.1,General.pin_shift _ _ p.2⟩) h) (mrX n n (FH.shiftCells (sA n X) (sT n X) X) (mkS (sA n X) (sT n X) mk))
    have ar : ∀ a b c d e f : ℝ, a+b-2*c-(d+e-2*f) = a-d+(b-e)-2*(c-f) := fun _ _ _ _ _ _ => by ring
    rw [ar]
    refine e.trans ?_
    have bh : ‖FH.W.cx h‖ ≤ h.nm := FHGR.U.R3.cx_le _
    have a1 : (1:ℝ) ≤ (1 + (FH.cdiam X:ℝ)) ^ 6 := one_le_pow₀ (by simp)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) bh 2)
      (by positivity)) ENNReal.toReal_nonneg).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right A0 a1) ENNReal.toReal_nonneg)
  · simp [hf]


end FH.RiskH.NP.Track
#print axioms FH.RiskH.NP.Track.square
