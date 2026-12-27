/-
All rates use one dominating kernel. The local density charges each free pin or prescribed source exactly once.
-/
import FH.CY_Match
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {Q : Box}
  {hor : Bool} {g g' u χ t R : ℝ} {G : Finset (MkB d J)} {e : ExB d J}
  {ω : Hs d} {h : HB d J}

def charged : Ac d → Prop
  | .inl e => e.1.isPin = true
  | .inr p => p.2.1.getD 0 ≠ 0

def countAt (Q : Box) (J : ℕ) (ω : Hs d) : ℕ :=
  (Finset.univ.filter (fun i => inA Q J (ω.2 i,ω.1.2.2 i) ∧ charged (ω.1.2.2 i))).card

def rate (g : ℝ) (Q : Box) (J : ℕ) (ω : Hs d) : ℝ≥0∞ :=
  ENNReal.ofReal (g ^ countAt Q J ω)

theorem power (g : ℝ) (Q : Box) (J : ℕ) (ω : Hs d) :
    g ^ countAt Q J ω = ∏ i, if inA Q J (ω.2 i,ω.1.2.2 i) then
      (if charged (ω.1.2.2 i) then g else 1) else 1 := by
  unfold countAt
  rw [← Finset.prod_const,Finset.prod_filter]
  exact Finset.prod_congr rfl fun i _ => by rw [ite_and]

theorem rate_meas (g : ℝ) (Q : Box) : Measurable (rate g Q J : Hs d → ℝ≥0∞) := by
  unfold rate
  simp only [power]
  exact ENNReal.measurable_ofReal.comp (prod_meas (d:=d) (J:=J) Q
    (fun a => if charged a then g else 1) (fun _ => 1))

omit [NeZero d] in
theorem am_rate (P : Params) (g : ℝ) (a : Ac d) :
    am P g a = (if charged a then g else 1) * am P 1 a := by
  rcases a with ⟨f,_⟩|p
  · cases f <;> simp [am,amplitude,charged,FreeEvent.isPin]
    ring
  simp [am,charged]

theorem density (P : Params) (g0 : 0 ≤ g) (Q : Box) (J : ℕ) (ω : Hs d) :
    Din P g Q J ω = rate g Q J ω * Din P 1 Q J ω := by
  unfold Din rate
  rw [← ENNReal.ofReal_mul (pow_nonneg g0 _),power,←mul_assoc,← Finset.prod_mul_distrib]
  congr 2
  exact Finset.prod_congr rfl fun i _ => by by_cases h : inA Q J (ω.2 i,ω.1.2.2 i) <;> simp [h,am_rate P g]

omit [NeZero J] in
theorem rate_large (g0 : 0 ≤ g) (g1 : g ≤ 1) (h : 0 < countAt Q J ω) :
    rate g Q J ω ≤ ENNReal.ofReal g ∧ rate 0 Q J ω = 0 := by
  exact ⟨ENNReal.ofReal_le_ofReal (pow_le_of_le_one g0 g1 h.ne'),by simp [rate,zero_pow h.ne']⟩

omit [NeZero J] in
theorem rate_zero (h : countAt Q J ω = 0) (g : ℝ) : rate g Q J ω = 1 := by
  simp [rate,h]

#print axioms density
end FH.CY
