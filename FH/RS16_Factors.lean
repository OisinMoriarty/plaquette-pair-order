/-
Exact factorization of full and lateral densities. The inequality at fixed endpoints also covers incompatible output words.
-/
import FH.RS16_Temporal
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

theorem charge_eq (P : Params) (β : Fin 3 → ℝ) (Q : Box) (ev : Fin n → FreeEvent) :
    charge P β Q ev = massA P 0 ev * er (Real.exp (∑ i, mvE β (ev i))) := by
  rw [charge,horizontal,ENNReal.ofReal_mul (amp_nn P le_rfl ev)]
  rfl

theorem inner_le (P : Params) (h₀ : 0 ≤ z₀) (β : Fin 3 → ℝ) (Z : FHG.MPot)
    (Q : Box) (w v : Word) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent)
    (ct : Fin m → ℝ) (ce : Fin m → FreeEvent) :
    inner P z₀ β (bare Z) Q w v ts ev ct ce ≤
      massA P z₀ ce * er (Real.exp (score P β Q ce (occupation Q w (insideList Q ts ev ct ce))
        (PhiOpen (bare Z) Q ⟨w,insideList Q ts ev ct ce⟩))) := by
  unfold inner weight
  dsimp only
  split
  · rw [ENNReal.ofReal_mul (amp_nn P h₀ ce)]
    exact le_rfl
  exact zero_le _

def density (P : Params) (g : ℝ) (β : Fin 3 → ℝ) (Z : FHG.MPot)
    (d : ℕ) (w : Word) (i : ℕ) (bt : Fin i → ℝ) (be : Fin i → FreeEvent) :=
  FHG.weightT P g (FHG.Fld.of β) Z (FH.P.TH d d w bt be)

theorem density_eq (P : Params) (hg : 0 ≤ g) (β : Fin 3 → ℝ) (Z : FHG.MPot)
    (hd : 2 ≤ d) (leg : Dt d d w bt be) :
    density P g β Z d w i bt be = massA P g be *
      er (Real.exp (score P β (tbox d d) be (FH.P.TH d d w bt be).occ
        (FHG.PhiT Z d d w (b0 bt be) []))) := by
  have sk : skewF (FHG.Fld.of β) (FH.P.TH d d w bt be).fl = 1 := by unfold skewF FHG.Fld.of;simp
  have C : (∀ i, okT d (be i)) ∧ ∃ v, run (FH.P.TH d d w bt be).acts w = some v ∧
      ∀ x ∈ (tbox d 1).sites, v x = w x :=
    ⟨leg.ok,by rw [acts_bT _ leg.mono];exact (run_bT (by omega)).mpr leg.run⟩
  have u : (FHG.Fld.of β).vec = β := by funext j;fin_cases j <;> rfl
  refine (if_pos C).trans ?_
  rw [sk,mul_one,u, massA,← ENNReal.ofReal_mul (amp_nn P hg be)]
  rfl

#print axioms density_eq
end FH.RS16
