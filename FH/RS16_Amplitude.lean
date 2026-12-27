/-
Amplification by the positive pin rate on the core and exact splitting of rate products.
-/
import FH.RS16_Occupation
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RS16
open FH FH.R7 Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

open FH.HX.Sh
local notation "er" => ENNReal.ofReal
variable {a b c t g : ℝ} {P : Params} {π : List Timed} {req : List (ℝ × Unit1)}
    {G : Multiset (ℝ × FreeEvent) → ℝ≥0∞} {K : ℝ≥0∞}

variable {B : Set ℝ} {h U Y : ℝ}

variable {F : Frame Q d} {o : Site} {j : ℤ} {U : Box} {e : FreeEvent}

open FH.HX.Cu FH.R4
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {D Cq Ce : ℝ}

variable {m l : ℕ} {ct : Fin m → ℝ} {ce : Fin m → FreeEvent}
    {ot : Fin l → ℝ} {oe : Fin l → FreeEvent}

variable {st : Fin k → ℝ} {se : Fin k → FreeEvent}

variable {P : Params} {z₀ : ℝ} {β : Fin 3 → ℝ} {Φ : Potential}

variable {M : FHG.Model} {A : FHG.Fix3} {q : FHG.Par} {μ ρ : ℝ}

variable {i : ℕ} {bt : Fin i → ℝ} {be : Fin i → FreeEvent}

open FHG

open FH.BR
variable {X : Finset Cell} {Z : FHG.MPot} {ε₀ : ℝ} {H H' : History}

theorem amp_nn (P : Params) (hg : 0 ≤ g) (ev : Fin n → FreeEvent) :
    0 ≤ ∏ i, amplitude P g (ev i) :=
  Finset.prod_nonneg fun i _ => by have := P.hτ;cases ev i <;> simp only [amplitude] <;> positivity

theorem massA_mono (P : Params) (h₀ : 0 ≤ z₀) (h : z₀ ≤ g) (ev : Fin n → FreeEvent) :
    massA P z₀ ev ≤ massA P g ev := by
  have := P.hτ
  refine ENNReal.ofReal_le_ofReal <| Finset.prod_le_prod ?_ ?_
  · intro i _;cases ev i <;> simp only [amplitude] <;> positivity
  intro i _
  cases ev i
  · exact le_rfl
  unfold amplitude
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)) this.le

theorem amp_product (P : Params) (g : ℝ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    ∏ i, amplitude P g (ev i) = ((ms ts ev).map fun x => amplitude P g x.2).prod := by
  unfold ms;rw [Multiset.map_map];rfl

theorem massA_split (P : Params) (hg : 0 ≤ g)
    (j : ms bt be = allEv ts ev ct ce ot oe st se) :
    massA P g be = massA P g ev * (massA P g ce * (massA P g oe * massA P g se)) := by
  unfold massA
  rw [← ENNReal.ofReal_mul (amp_nn P hg oe), ← ENNReal.ofReal_mul (amp_nn P hg ce),
    ← ENNReal.ofReal_mul (amp_nn P hg ev),amp_product P g bt,amp_product P g ts,amp_product P g ct,
    amp_product P g ot,amp_product P g st,j,allEv]
  simp only [Multiset.map_add,Multiset.prod_add]

theorem massA_pay (P : Params) (h₀ : 0 ≤ z₀) (h : z₀ ≤ g)
    (j : ms bt be = allEv ts ev ct ce ot oe st se) :
    massA P 0 ev * (massA P z₀ ce * (massA P g oe * massA P g se)) ≤ massA P g be := by
  rw [massA_split P (h₀.trans h) j]
  exact mul_le_mul' (massA_mono P le_rfl (h₀.trans h) ev)
    (mul_le_mul_right' (massA_mono P h₀ h ce) _)

#print axioms massA_pay
end FH.RS16
