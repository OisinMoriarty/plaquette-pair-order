/-
Pass the pressure estimate on the full unit ball from origin cubes to every aligned subcube. The scalar mesh argument is the open part of R8_D2Full.d2_full.
-/
import FH.DT_Heterogeneous
import FH.R8_D2Open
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

namespace Partition
open Classical
open FH.BR
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k : ℕ} {Φ : FHG.MPot} {ε₀ : ℝ} {w : Word} {lam : Record}

open FH.HX.Cu.KQ
variable {str β : ℝ} {L ℓ : List Ev} {b : Fin 3 → ℝ} {bs : ι → Fin 3 → ℝ}

variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {X : THist → ℝ≥0∞}
variable {z : State} {Φp : State → ℕ → FHG.MPot}

variable {A : Finset FreeEvent}

variable {C cμ : ℝ} {Ψ : FHG.MPot}

open FH.DR FH.T.U
variable {P₀ : Params} {c : DConst} {Az : PriorPreds} {G : State → ℕ → Prop}
variable {Ok : State → ℝ → Prop} {D C₁ C₂ Cb q e : ℝ}

def Aligned (z : State) (m : ℕ) (str q e : ℝ) : Prop :=
  ∀ {w : ℕ} {Q : Box} {b : V3_D}, 1 ≤ w → FH.KQ.GCube w Q → Q.s ≤ m → n3 b ≤ 1 →
    openSup z str Q b ≤ ((z.P.p * Q.vol + q * n3 b ^ 2 * Q.vol +
        e * Q.s ^ (2+z.P.σ) : ℝ) : EReal)

theorem shifted (hu : StateOk P₀ c z) (pri : SPrior_D Az c z D)
    (hs : FH.KQ.Sup z Ψ) (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16)
    (ml : (m:ℝ) ≤ (1-c.cgap)*D) (md : (m:ℝ) ≤ D)
    (p4 : FH.KQ.P4 Az P₀ c (fun _ _ => True) C₁ C₂)
    (bare : ∀ (Q : Box) lam (b : Fin 3 → ℝ), Q.IsCube → 1 ≤ Q.s → Q.s ≤ D →
      FHG.Unrestr Q lam → n3 b ≤ 1 → Zfree z b .open_ Q lam ≤
      er (Real.exp (z.P.p * Q.vol + Cb * n3 b ^ 2 * Q.vol + C * (z.P.ε₀ * Q.vol + Q.s ^ 2)))) :
    let q := max C₁ Cb
    let U := FH.R8.unitC P₀ c q (FH.R8.blockC C C₂)
    Aligned z m c.str (q + 4*U) U := by
  intro q U n Q b hn hQ hl hb
  have he : 0 ≤ FH.R8.blockC C C₂ := by unfold FH.R8.blockC; positivity
  have sr := hQ.2.1
  rw [sr,FH.KQ.gc_vol hQ]
  refine FH.KQ.cube_tr hu.pot hn hQ (FH.R8.open_unit (q:=q) hu hs h0 hn hb he ?_)
  intro w hw hwm hwin R hR
  have w1 : 1 ≤ (↑(b₀ * w : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (show 0 < b₀ by norm_num [b₀]) hw
  have wl : (↑(b₀ * w : ℕ) : ℝ) ≤ m := by
    refine le_trans ?_ hl
    rw [sr,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hwm) (by positivity)
  have hle : R.s = (↑(b₀ * w : ℕ) : ℝ) := by rw [Nat.cast_mul]; exact hR.2.1
  have hv : R.vol = (↑(b₀ * w : ℕ) : ℝ) ^ 3 := by rw [Nat.cast_mul]; exact FH.KQ.gc_vol hR
  rw [← Nat.cast_mul]
  refine FH.R8.block_cost hu pri p4 w1 (wl.trans ml) hR.1 hle hv h16 ?_ ?_
  · exact hwin.imp_left (fun h => by rw [h,Nat.mul_one])
  · apply FH.KQ.unr_half h16
    intro lam hl'
    have hbare := bare R lam b hR.1 (hle.symm ▸ w1) (hle.trans_le (wl.trans md)) hl' hb
    rwa [hv,hle] at hbare

def PieceDomain (m : ℕ) (Q : Box) : Prop :=
  (Q.vol = 1 ∧ Q.s = 1 ∧ Q.len = 1) ∨ (∃ w : ℕ, 1 ≤ w ∧ FH.KQ.GCube w Q ∧ Q.s ≤ m)

theorem domain_len (u : PieceDomain m Q) : 1 ≤ Q.len := by
  rcases u with h | ⟨w,hw,r,_⟩
  · exact h.2.2.ge
  · rw [r.1.2.2.2,r.2.1]
    exact one_le_mul_of_one_le_of_one_le (by norm_num [b₀]) (by exact_mod_cast hw)

def Cubic (z : State) (m : ℕ) (str q e : ℝ) : Prop :=
  ∀ {Q : Box} {b : V3_D}, PieceDomain m Q → n3 b ≤ 1 →
    openSup z str Q b ≤ ((z.P.p * Q.vol + (q * n3 b ^ 2 * Q.vol +
      e * Q.s ^ (2+z.P.σ)) : ℝ) : EReal)

theorem unit_box (hu : StateOk P₀ c z) (hs : FH.KQ.Sup z Ψ)
    (al : Aligned z m c.str q e) :
    Cubic z m c.str |q| (|e| + |FH.KQ.Kb P₀.τ c.cμ| + |c.Mp|) := by
  intro Q b hq hb
  rcases hq with h|⟨n,hn,h,hl⟩
  · unfold openSup
    refine iSup₂_le fun lam _ => FH.K.up_iff.2 ?_
    refine (FH.KQ.crude hs hu.mu (FH.KQ.st_nu hu) hb h.2.2.ge lam).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    rw [h.1,h.2.1,Real.one_rpow,hu.same.τ]
    linarith [abs_nonneg e,le_abs_self (FH.KQ.Kb P₀.τ c.cμ),(abs_le.1 hu.pr).1,
      le_abs_self c.Mp,show 0 ≤ |q| * n3 b ^ 2 by positivity]
  · refine (al hn h hl hb).trans (EReal.coe_le_coe_iff.2 ?_)
    rw [add_assoc]
    refine add_le_add le_rfl (add_le_add ?_ ?_)
    · have hv : 0 ≤ Q.vol := by rw [FH.KQ.gc_vol h]; positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)) hv
    · have hv : 0 ≤ Q.s := by rw [h.2.1]; positivity
      exact mul_le_mul_of_nonneg_right
        (by linarith [le_abs_self e,abs_nonneg (FH.KQ.Kb P₀.τ c.cμ),abs_nonneg c.Mp]) (by positivity)

end Partition
end FH.DT
#print axioms FH.DT.Partition.shifted
#print axioms FH.DT.Partition.unit_box

