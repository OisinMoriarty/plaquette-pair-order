import FH.R22_Guard
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R W : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K Z t s d r α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i : Ix} {x y z u v a b : Vec} {J f : Vec → Vec}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
    {τ : Type} {E : ℕ → Finset τ} {g : ℕ → τ → Box}
theorem volume_pos (h : H22.Thick Q) : 0 < Q.vol := by
  have a : 0 < (Q.L1:ℝ) := ext_pos h 0
  have b : 0 < (Q.L2:ℝ) := ext_pos h 1
  exact mul_pos (mul_pos a b) Q.hlen

theorem probe_sq (δ : ℝ) (a b x : Vec) (o : Fin 3) : FHE.sq (probe δ a b o x) ≤ 1 := by
  have h := sq_le_sq₀ (bump_nn δ a b x) zero_le_one
  have v := h.mpr (bump_le δ a b x)
  simpa [probe,FHE.sq,axis,ite_pow,Pi.smul_apply] using v

theorem Guard.bound (g : Guard Q R δ a b) (h : H22.Thick Q) (e : Nested Q R)
    (p : FHE.L2v FHE.Q J) (o : Fin 3) :
    FHE.ip FHE.Q J (probe δ a b o) ^ 2 ≤ FHE.en (inner Q R) J * (R.vol/Q.vol) := by
  have hi := e.inside h
  have hl := (FHE.L2v_cont (continuous_probe δ a b o)).mono hi
  have a1 : FHE.ip FHE.Q J (probe δ a b o) = FHE.ip (inner Q R) J (probe δ a b o) := by
    rw [FHE.ip,FHE.ip]
    have f (x : Vec) (hx : x ∉ inner Q R) :
        FHE.dot (J x) (probe δ a b o x) = 0 := by rw [g.support o hx,FHE.dot_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero f,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => f x (fun z => hx (hi z)))]
  have a2 : FHE.en (inner Q R) (probe δ a b o) ≤ R.vol/Q.vol := by
    have m : volume (inner Q R) ≠ ⊤ := by rw [vol_inner]; exact ENNReal.ofReal_ne_top
    refine (setIntegral_mono_on hl.isq (integrableOn_const (C:=(1:ℝ)) m)
      (measure_inner ..) (fun _ _ => probe_sq ..)).trans_eq ?_
    rw [setIntegral_const,smul_eq_mul,mul_one,Measure.real,vol_inner,
      ENNReal.toReal_ofReal (div_nonneg (by unfold Box.vol;have t := R.hlen;positivity) (volume_pos h).le)]
  rw [a1,←sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (FHE.cs (p.mono hi) hl) 2).trans ?_
  rw [mul_pow,Real.sq_sqrt (FHE.en_nn ..),Real.sq_sqrt (FHE.en_nn ..)]
  exact mul_le_mul_of_nonneg_left a2 (FHE.en_nn ..)

#print axioms Guard.bound
end FH.R22
