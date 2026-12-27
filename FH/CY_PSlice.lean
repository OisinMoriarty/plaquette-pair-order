/-
Bounds at fixed event list. The zero-rate slice vanishes exactly as needed on pin-bearing lists.
-/
import FH.CY_PDouble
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

structure Per (d J : ℕ) (ε δ : ℝ) (Φ Ψ : FHG.MPot) : Prop where
  hd : 2 ≤ d
  hJ : 0 < J
  pay : Pay ε
  p : Weak ε Φ
  q : Weak ε Ψ
  cost : Delta δ Φ Ψ

theorem Per.symm (k : Per d J ε δ Φ Ψ) : Per d J ε δ Ψ Φ :=
  ⟨k.hd,k.hJ,k.pay,k.q,k.p,k.cost.symm⟩

theorem Per.double (k : Per d J ε δ Φ Ψ) (p : Per d J ε δ Υ Ψ) : Per d J ε (δ+δ) Φ Υ :=
  ⟨k.hd,k.hJ,k.pay,k.p,p.p,k.cost.trans p.cost.symm⟩

theorem slice_erase (h : countP ev ≠ 0) : sliceT P 0 z Φ d J w ev = 0 := by
  refine (lintegral_congr (g:=fun _ => 0) (fun t => ?_)).trans lintegral_zero
  have e := amp_factor P ev 0 1
  rw [zero_mul,zero_pow h,zero_mul] at e
  unfold activity FHG.weightT
  split_ifs
  · change FHG.er ((∏ i, amplitude P 0 (ev i)) * _) * _ = _
    rw [e,zero_mul,show FHG.er 0 = 0 from ENNReal.ofReal_zero,zero_mul]
  rfl

theorem slice_same (h : countP ev = 0) : sliceT P 0 z Φ d J w ev = sliceT P g z Φ d J w ev := by
  refine lintegral_congr (fun t => ?_)
  have e := amp_factor P ev 0 g
  rw [zero_mul,h,pow_zero,one_mul] at e
  unfold activity FHG.weightT
  split_ifs
  · change FHG.er ((∏ i, amplitude P 0 (ev i)) * _) * _ = _
    rw [e];rfl
  rfl

theorem Per.same (k : Per d J ε δ Φ Ψ) (u : ∀ x, w (redT d x) = w x)
    (g0 : 0 ≤ g) (h : countP ev = 0) :
    sliceT P g z Φ d J w ev ≤ FHG.er (Real.exp (tvol d J * δ)) * sliceT P g z Ψ d J w ev := by
  rw [←one_mul (sliceT _ _ _ _ _ _ _ ev),←ENNReal.ofReal_one]
  refine slice_bound (fun s hs => collect _ _ fun b bias => ?_)
  rw [show FHG.er 1 = 1 from ENNReal.ofReal_one,one_mul]
  have e := (abs_le.mp (per_cost k.cost k.p k.q k.pay k.hd (b.dt k.hd k.hJ u hs))).2
  rw [show nPins ⟨n,s,ev⟩ = 0 from h,Nat.cast_zero,zero_div,zero_add] at e
  exact paid_equal P g g0 _ _ _ _ ev e

theorem Per.more (k : Per d J ε δ Φ Ψ) (u : ∀ x, w (redT d x) = w x) (g0 : 0 ≤ g) :
    FHG.er (bonus (countP ev)) * sliceT P g z Φ d J w ev ≤
      FHG.er (Real.exp (tvol d J * δ)) * sliceT P (2*g) z Ψ d J w ev := by
  refine slice_bound (fun s hs => collect _ _ fun b bias => ?_)
  exact fee_double P g0 ev _ _ _ _ (abs_le.mp
    (per_cost k.cost k.p k.q k.pay k.hd (b.dt k.hd k.hJ u hs))).2

#print axioms Per.same
#print axioms Per.more
end FH.CY
