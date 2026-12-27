/-
The first half of C13, and the exact scalar conversion for its second half.
No support, pressure or smallness conditions are needed for the first half.
-/
import FH.CN_Sep
import FH.R6_PmC
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Bridge
open FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {a : ℝ × ℝ × ℝ} {r : ℝ} {Q : Box}
variable {ι : Type} {x : ι → ℝ × ℝ × ℝ} {R : ι → ℝ}

open FHG (er)
open FH.B (gPow)
variable {g : ℝ} {V : CbB d J} {e : ExB d J}

theorem adm_net (h : adC P g Q e) (hg : g = 0) :
    netCount Q (rcB Q e) = 0 :=
  h.2.2.2.2.1.2.2.2 (by simp [FHG.Hof,hg])

theorem c13_net (h : (pmC d J P hor).adm g V e) :
    g = 0 → (pmC d J P hor).net V e = 0 :=
  adm_net h

theorem restore_exact {m : ℤ} (hg : 0 ≤ g) (hm : g = 0 → m = 0) :
    gPow g m * er g ^ m.natAbs = 1 := by
  unfold gPow
  split
  · rename_i hx
    simp [hx]
  · rename_i hx
    have hp : 0 < g := hg.lt_of_ne fun h => hx (hm h.symm)
    rw [← mul_pow, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top,one_pow]

theorem restore_net {X Y : ℝ≥0∞} (h : adC P g Q e) (hg : 0 ≤ g)
    (hb : X * er g ^ (netCount Q (rcB Q e)).natAbs ≤ Y) :
    X ≤ gPow g (netCount Q (rcB Q e)) * Y := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (zero_le _))
  rw [mul_left_comm,restore_exact hg (adm_net h),mul_one]

omit [NeZero J] in
theorem rcB_half (Q : Box) (e : ExB d J) :
    ∀ a ∈ (rcB Q e).acts, a.kind = .half := by
  classical
  intro a ha
  simp only [rcB,recT,List.mem_flatMap] at ha
  obtain ⟨b,_,hb⟩ := ha
  split at hb
  · obtain ⟨u,_,z,_,hz⟩ := List.mem_flatMap.mp hb |>.imp fun _ => And.imp_right fun h =>
      List.mem_flatMap.mp h
    split_ifs at hz <;> simp only [List.mem_singleton,List.not_mem_nil] at hz <;>
      subst a <;> rfl
  · exact False.elim (List.not_mem_nil hb)

end FH.RiskH.Bridge
#print axioms FH.RiskH.Bridge.c13_net
#print axioms FH.RiskH.Bridge.restore_net
#print axioms FH.RiskH.Bridge.rcB_half
