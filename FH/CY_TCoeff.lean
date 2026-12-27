/-
Extract the drift from the signed primitive, including configurations with a vanishing matrix entry.
-/
import FH.CY_TMarks
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.HI FH.PA FH.PB FH.R6 FH.P
open FHG (tor)
variable {D₀ : Local} {b : SBas D₀} {v : Fin 3 → ℝ} {d J : ℕ} [NeZero d] [NeZero J]
  {V : CbB d J} {P : Params} {Q : Box} {hor : Bool} {ε κ δ t : ℝ}
  {x : Pl d} {y : Site} {o : Bool} {e : ExB d J}
  {G A : Finset (MkB d J)} {ω : Hs d} {h : HB d J}

open FH.AR
variable {u : (Ysy b ε hor d).Ω} {Z : Finset (Sl d × Fin J)}
  {j : Fin J} {k : Fin u.1.1} {χ : Bool}

def tilt (v : Fin 3 → ℝ) : C.Fld := FH.W.cx (FHG.Fld.of v)

def credit (Q : Box) (v : Fin 3 → ℝ) (G : Finset (MkB d J)) : ℂ :=
  Complex.exp ((∑ z ∈ G, gain Q v z : ℝ):ℂ)

theorem fy (v : Fin 3 → ℝ) {s : FHG.Shape} (l : Lt s) :
    l.fy (tilt v) = Complex.exp (disp v l : ℂ) * l.fy 0 := by
  have a : tilt v 0 = v 0 := rfl
  have b : tilt v 1 = v 1 := rfl
  have c : tilt v 3 = 0 := Complex.ofReal_zero
  simp [Lt.fy,a,b,c,disp]

omit [NeZero d] [NeZero J] in
theorem sw_change (v : Fin 3 → ℝ) :
    swF b ε P hor d J (tilt v) u =
      Complex.exp (((∑ i, drift u v i) + v 2 * qin b ε hor d J u : ℝ):ℂ)
        * swF b ε P hor d J 0 u := by
  have k : ∀ i, sg (sgnv u i) *
      ((D₀.τ:ℂ) * Lt.fy (tilt v) (u.1.2.1 i).1 *
        sit b (tor d) ((u.1.2.1 i).1.mat D₀ ε hor) (u.1.2.1 i).2.2 (u.1.2.1 i).2.1) =
      Complex.exp (drift u v i : ℂ) * (sg (sgnv u i) *
        ((D₀.τ:ℂ) * Lt.fy 0 (u.1.2.1 i).1 *
          sit b (tor d) ((u.1.2.1 i).1.mat D₀ ε hor) (u.1.2.1 i).2.2 (u.1.2.1 i).2.1)) := by
    intro i
    rw [fy (s:=tor d)]
    unfold drift
    ring
  have t : tilt v 2 = v 2 := rfl
  unfold swF
  rw [Finset.prod_congr rfl fun i _ => k i,Finset.prod_mul_distrib,← Complex.exp_sum,t]
  simp only [Pi.zero_apply,zero_mul,add_zero,Complex.ofReal_add,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.exp_add]
  ring

theorem tally (hD : D₀.Good) (p : Enters V.1 Z) (f : cfg b ε hor d J Z u)
    (w : Entries b ε hor d u) (h : quiet u) (v : Fin 3 → ℝ) :
    (∑ i, drift u v i) + v 2 * qin b ε hor d J u =
      ∑ i, ∑ x ∈ object u i,
        (lifted V.1 v x - v 2 * spanT V.1 J (u.2 i)) * unitStep u i x := by
  rw [weighted hD p f w h,vertical hD (cb_len V) p f w h,mul_neg,←sub_eq_add_neg,
    Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold total
  rw [←mul_assoc,Finset.mul_sum,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => (sub_mul _ _ _).symm

#print axioms sw_change
#print axioms tally
end FH.CY
