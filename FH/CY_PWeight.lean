/-
Reduce torus weights to the amplitude and a common bias. No term in the slope, tilt or occupation is changed.
-/
import FH.CY_PSums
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

def Joins (d J : ℕ) (w : Word) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :=
  (∀ i, okT d (ev i)) ∧ ∃ v, run (FH.P.TH d J w ts ev).acts w = some v ∧
    ∀ x ∈ (tbox d 1).sites, v x = w x

theorem Joins.dt (h : Joins d J w ts ev) (hd : 2 ≤ d) (hJ : 0 < J)
    (u : ∀ x, w (redT d x) = w x) (ht : ts ∈ simplex (tbox d J) n) :
    Dt d J w ts ev := by
  have b := h.2
  rw [acts_bT _ ht.1,run_bT (by omega)] at b
  exact ⟨ht.1,fun i => by simpa [tbox,Box.t1,hJ] using ht.2 i,h.1,u,b⟩

def feeT (P : Params) (g bias A : ℝ) (ev : Fin n → FreeEvent) :=
  FHG.er ((∏ i, amplitude P g (ev i)) * Real.exp (bias + A))

theorem collect (a b : ℝ≥0∞) (h : Joins d J w ts ev →
    ∀ bias : ℝ, a * feeT P g bias (PhiT Φ d J w (b0 ts ev) []) ev ≤
      b * feeT P r bias (PhiT Ψ d J w (b0 ts ev) []) ev) :
    a * activity P g z Φ d J w ev ts ≤ b * activity P r z Ψ d J w ev ts := by
  unfold activity FHG.weightT
  split_ifs with k
  · rw [←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (h k _) (zero_le _)
  rw [mul_zero,mul_zero]

theorem weak_finite (p : Weak ε Φ) (g0 : 0 ≤ g) :
    FHG.Zper P g (FHG.Fld.of z) Φ d J ≠ ⊤ := by
  let a := ((tcells d J).card:ℝ)*ε
  let Ψ : FHG.MPot := fun _ _ _ => 0
  have q : FHG.PotOkM 0 Ψ := (FH.F4.zero_marked le_rfl zero_le_one).toPotOkM
  refine ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=Real.exp a)) (FH.P.Zper_fin q P g d J z))
    (z_bound ?_)
  intro u n e
  rw [←one_mul (sliceT _ _ _ _ _ _ _ e),←ENNReal.ofReal_one]
  refine slice_bound (fun s _ => collect _ _ fun _ bias => ?_)
  rw [show FHG.er 1 = 1 from ENNReal.ofReal_one,one_mul]
  refine paid_equal P g g0 _ _ _ _ e ?_
  have f : PhiT Ψ d J (perW u) (b0 s e) [] = 0 := by
    simp [PhiT,Ψ]
  rw [f,sub_zero]
  exact (abs_le.mp (per_crude p _ _ _ _)).2

#print axioms weak_finite
end FH.CY
