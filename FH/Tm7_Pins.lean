/-
FH.Tm7_Pins. The wall forces at least the absolute net number of pins. Exponentiating the total event count only changes the Poisson envelope.
-/
import FH.BP_Item
import FH.X_G7
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Tm7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ}
open FH.Fin

theorem compulsory (hw : WellFormed Q lam)
    (h : weight P g b Ψ Q lam.wlo lam.whi lam.timed ts ev ≠ 0) :
    (netCount Q lam).natAbs ≤ B.nPin ev := by
  have s : ∀ a ∈ lam.timed, ∀ u ∈ a.us, u.x ∈ Q.sites := by
    intro a ha u hu
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 ha
    simp only [List.mem_singleton] at hu
    exact hu.symm ▸ (hw x hx).1
  have k := (history_count s h).1
  have e : listDn lam.timed = sumDn lam.acts := by
    simp [listDn,Record.timed,sumDn,unitsDn,Function.comp_def]
  have m : netCount Q lam = ∑ i, pinSign (ev i) := by
    unfold netCount
    rw [k,e];ring
  have a : |∑ i, pinSign (ev i)| ≤ (B.nPin ev : ℤ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    unfold B.nPin; rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun i _ => (free_units _ ((weight_ne h).1 i)).2.2.2
  rw [m];rw [Int.abs_eq_natAbs] at a;exact_mod_cast a

def boosted (P : Params) : Params :=
  { P with τ := Real.exp 1 * P.τ, hτ := mul_pos (Real.exp_pos _) P.hτ }

theorem boost_rate (P : Params) (b : Fin 3 → ℝ) (Q : Box) (a : FreeEvent) :
    B.okRate (boosted P) b Q a = Real.exp 1 * B.okRate P b Q a := by
  unfold B.okRate
  split
  · cases a <;> simp only [B.rate,boosted] <;> ring
  simp

theorem boost (P : Params) (b : Fin 3 → ℝ) (Q : Box) (ev : Fin n → FreeEvent) :
    rates (boosted P) b Q ev = E n * rates P b Q ev := by
  unfold rates E
  simp_rw [boost_rate]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Real.exp_nat_mul,mul_one,ENNReal.ofReal_mul (by positivity)]

#print axioms compulsory
#print axioms boost
end FH.Tm7
