/- An interior rectangular test. The spatial current reads just the
   free moves contained entirely in the rectangle. The time current
   reads occupation in that same rectangle from the parent law. -/
import FH.J9_Point
import FH.SH_MIntegral
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J11
open FH FH.HX.Cu FH.HX.Cu.J9 FH.BR FH.QG.SH.MF Classical
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params}
  {lam : Record} {b h : V3_D} {n : ℕ}
  {ℓ L : List Ev} {u w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}

def spatial (h : V3_D) (ℓ : List Ev) := (ℓ.map (fun y => mvE h y.2)).sum

def charge (P : Params) (Q : Box) (lam : Record) (h : V3_D) (ℓ : List Ev) :=
  spatial h ℓ + h 2 * (occupation Q lam.wlo (chron (lam.timed ++ ℓ.map tmE)) - P.ν*Q.vol)

def score (P : Params) (B : Box) (lam : Record) (h : V3_D) (ℓ : List Ev) :=
  spatial h (inside B ℓ) +
    h 2 * (occupation B lam.wlo (chron (lam.timed ++ ℓ.map tmE)) - P.ν*B.vol)

def pay (P : Params) (Φ : MPot) (b : V3_D) (Q : Box) (lam : Record) : Pay :=
  wL P 0 b (FHG.PhiOnM Φ Q .open_ []) Q lam.wlo lam.whi lam.timed

lemma pay_lst (P : Params) (Φ : MPot) (b : V3_D) (Q : Box) (lam : Record)
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    pay P Φ b Q lam (lst ts ev) = weight P 0 b (FHG.PhiOnM Φ Q .open_ []) Q
      lam.wlo lam.whi lam.timed ts ev := (weight_wL ..).symm

lemma charge_lst (P : Params) (Q : Box) (lam : Record) (h : V3_D)
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    charge P Q lam h (lst ts ev) =
      ∑ i, h i * current P Q ev (occupation Q lam.wlo (allActs lam.timed ts ev)) i := by
  rw [cur_eq,charge,spatial,lst,List.map_ofFn,List.sum_ofFn,List.map_ofFn]
  rfl

lemma pay_tilt (P : Params) (Φ : MPot) (b h : V3_D) (Q : Box) (lam : Record)
    (hs : Srt ℓ) :
    pay P Φ b Q lam ℓ * er (Real.exp (charge P Q lam h ℓ)) =
      pay P Φ (b+h) Q lam ℓ := by
  obtain ⟨n,ts,ev,_,e⟩ := srt_get ℓ hs
  change ℓ = lst ts ev at e
  rw [e,pay_lst,pay_lst,charge_lst]
  unfold weight; dsimp only
  split
  · rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le,mul_assoc,← Real.exp_add]
    have mix (x : Fin 3 → ℝ) : ∑ i, (b+h) i * x i =
        (∑ i, b i * x i) + (∑ i, h i * x i) := by
      simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    rw [mix]
    congr 3; ring
  · simp

end FH.J11
#print axioms FH.J11.pay_tilt
