/-
Each complete extension pays its share of the full torus integrand, with a uniform charge independent of the internal history.
-/
import FH.RS16_Factors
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

def fullCharge (P : Params) (D Cq Ce h : ℝ) (d : ℕ) :=
  ((5*Ce*D^2*h + sideCharge P D Cq Ce) +
  ((5*(grid d).card:ℕ)*h + (5*(grid d).card:ℕ)*Rate P (5*(grid d).card))) + price P d D Ce

theorem fullCharge_le (P : Params) (d : ℕ) (ha : 0 ≤ h)
    (bg : Budget D Cq Ce (List.ofFn ts)) :
    cost P D Cq Ce h d n + price P d D Ce ≤ fullCharge P D Cq Ce h d := by
  have u : (n:ℝ) ≤ Ce*D^2 := by simpa using bg.size
  unfold cost fullCharge
  push_cast
  linarith only [mul_le_mul_of_nonneg_right u ha]

theorem exp_pay {a b c f : ℝ} {A B C T U : ℝ≥0∞}
    (p : a+b+c ≤ f) (q : A*(B*(C*T)) ≤ U) :
    er (Real.exp a)*(A*er (Real.exp b))*(B*er (Real.exp c))*C*T ≤ U*er (Real.exp f) := by
  have v := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr p)
  refine le_trans (le_of_eq ?_) (mul_le_mul' q v)
  rw [←er_exp,←er_exp]
  ring

theorem pay (hμ : |P.μ| ≤ 1) (hν : |P.ν| ≤ 6) (hb : FHG.n3 β ≤ 1)
    (h₀ : 0 ≤ z₀) (hz : z₀ ≤ Real.exp (-h)) (ha : 0 ≤ h)
    (hZ : FHGR.U.PotOkM ε₀ Z) (Q : Box) (d : ℕ) (w v : Word) :
    Pay P z₀ β (bare Z) h D Cq Ce (fullCharge P D Cq Ce h d) d Q w v
      (FH.HX.Sh.up (density P (Real.exp (-h)) β Z d (perW (pick d w)))) := by
  intro n m l k ts ev ct ce ot oe st se v' bg c
  obtain ⟨i,bt,be,o,j⟩ := c.sorted
  rw [←j,up_eq _ _ o,density_eq _ (h₀.trans hz) _ _ c.toFrame.hd (c.periodic o j),charge_eq]
  refine le_trans (mul_le_mul_right' (mul_le_mul_right' (mul_le_mul_left'
    (inner_le P h₀ β Z Q w v ts ev ct ce) _) _) _) ?_
  exact exp_pay (by linarith only [c.score o j bg hμ hν hb hZ,fullCharge_le P d ha bg])
    (massA_pay P h₀ hz j)

#print axioms pay
end FH.RS16
