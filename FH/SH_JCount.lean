/-
  The actual list-length estimate pays the same total jump variation used in the discrete proof.
-/
import FH.SH_JLaw
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Avg
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12
local notation "er" => ENNReal.ofReal
open FH.QG.SH.MF
open FH.QG.SH.MF.Tr hiding Patch
variable {B : Patch} {V Q : Box} {P P₀ : Params} {c : DConst} {S : State} {lam : Record}
variable {d r s a C t D θ ξ Cb Ca Cp : ℝ} {b : V3_D} {x y : Site}
variable {p z : Pos} {n k cp m : ℕ} {fl : FreeList} {H : Observer} {μ : Mean} {o : Fin 3}
variable {Φ : MPot}

def lengthCost (P₀ : Params) (c : DConst) (C : ℝ) := 2*J14.rate P₀ c C

theorem length_pos (P₀ : Params) (c : DConst) (C : ℝ) : 0 < lengthCost P₀ c C :=
  mul_pos zero_lt_two (zero_lt_one.trans_le (J14.rate_low _ _ _))

theorem length_eq (P : Params) (Q : Box) (lam : Record) (fl : FreeList) :
    er (massBound (watch P Q lam) fl) = J14.length (eventsOf fl) := by
  have he : nFull Q Graph.empty = 0 := by
    rw [nFull,Finset.card_eq_zero]
    exact Finset.eq_empty_iff_forall_notMem.mpr fun i => Fin.elim0 i
  simp [massBound,watch,he,J14.length,eventsOf,lst]

theorem length_paid (h : FreeLaw S b Q lam) (hs : J14.Sample P₀ c S Q a b lam C) :
    Paid h.mean (massBound (watch S.P Q lam)) (lengthCost P₀ c C * Q.s^3) := by
  have hd := hs.size
  refine Paid.of_meas (fun _ _ => by simp only [massBound];exact measurable_const)
    (mul_nonneg (length_pos _ _ _).le (by positivity)) ?_
  simp only [length_eq]
  change weigh Q _ (fun fl => J14.length (eventsOf fl)) / Zfree S b .open_ Q lam ≤ _
  apply ENNReal.div_le_of_le_mul
  rw [lengthCost,mul_assoc]
  exact hs.mean

#print axioms length_paid
end FH.QG.SH.Avg
