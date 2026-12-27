/-
Convert the partition inequalities to logarithms only after proving positivity and finiteness at both pin rates and at zero.
-/
import FH.CY_PLog
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.R4 FH.C13
variable {X : Finset Cell} {H : History} {w : Word} {x : Site} {g : ℝ}
  {l l' : List Timed} {a b : Timed} {u v : Unit1} {d J n : ℕ}
  {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
open FHG
variable {i k : Fin n} {p q : ℤ × ℤ × ℤ}
open FH.RiskC
variable {P : Params} {Φ Ψ Υ : FHG.MPot} {ε δ E r : ℝ} {z : Fin 3 → ℝ}

theorem Per.log (k : Per d J ε δ Φ Ψ) (p : Per d J ε δ Υ Ψ) (g0 : 0 ≤ g)
    (a : 0 ≤ tvol d J*δ) (h : tvol d J*δ ≤ E) (e : E ≤ 1/128)
    (t : |Real.log (FHG.Zper P (2*g) (FHG.Fld.of z) Υ d J).toReal -
      Real.log (FHG.Zper P g (FHG.Fld.of z) Φ d J).toReal| ≤ E) :
    |Real.log (FHG.Zper P g (FHG.Fld.of z) Φ d J).toReal -
      Real.log (FHG.Zper P 0 (FHG.Fld.of z) Ψ d J).toReal| ≤ 25*E := by
  have v := weak_finite (d:=d) (J:=J) (P:=P) (z:=z) k.p g0
  have w := weak_finite (d:=d) (J:=J) (P:=P) (z:=z) p.p (show 0 ≤ 2*g by positivity)
  have u := weak_finite (d:=d) (J:=J) (P:=P) (z:=z) k.q le_rfl
  have vl := k.left (P:=P) (z:=z) g0
  have vr := k.right (P:=P) (z:=z) p g0
  have l := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top v) vl
  have w' := ENNReal.mul_ne_top (show (2:ℝ≥0∞) ≠ ⊤ by simp)
    (show FHG.er (Real.exp (2 * (tvol d J*δ))) ≠ ⊤ from ENNReal.ofReal_ne_top)
  have w'' := ENNReal.mul_ne_top w' w
  have u' := ENNReal.mul_ne_top
    (show FHG.er (Real.exp (tvol d J*δ)) ≠ ⊤ from ENNReal.ofReal_ne_top) u
  have r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨w'',u'⟩) vr
  rw [ENNReal.toReal_add w'' u'] at r
  norm_num [ENNReal.toReal_mul,FHG.er,ENNReal.toReal_ofReal (Real.exp_pos _).le] at l r
  exact sandwich_scalar
    (ENNReal.toReal_pos (FH.P.Zper_pos _ _ _ _ _) v)
    (ENNReal.toReal_pos (FH.P.Zper_pos _ _ _ _ _) w)
    (ENNReal.toReal_pos (FH.P.Zper_pos _ _ _ _ _) u) a h e l r t

#print axioms Per.log
end FH.CY
