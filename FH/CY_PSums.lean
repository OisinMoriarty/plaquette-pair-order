/-
Integrate each ordered list of events separately, keeping its number of pins fixed.
-/
import FH.CY_PCrude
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

abbrev activity (P : Params) (g : ℝ) (z : Fin 3 → ℝ) (Φ : FHG.MPot)
    (d J : ℕ) (w : Word) (ev : Fin n → FreeEvent) (ts : Fin n → ℝ) :=
  FHG.weightT P g (FHG.Fld.of z) Φ (FH.P.TH d J w ts ev)

abbrev sliceT (P : Params) (g : ℝ) (z : Fin 3 → ℝ) (Φ : FHG.MPot)
    (d J : ℕ) (w : Word) (ev : Fin n → FreeEvent) :=
  ∫⁻ ts in simplex (tbox d J) n, activity P g z Φ d J w ev ts

theorem slices (P : Params) (g : ℝ) (z : Fin 3 → ℝ) (Φ : FHG.MPot) (d J : ℕ) :
    FHG.Zper P g (FHG.Fld.of z) Φ d J =
      ∑ w : Fin d × Fin d → Letter, ∑' k : ℕ, ∑' ev : Fin k → FreeEvent,
        sliceT P g z Φ d J (perW w) ev := by
  unfold FHG.Zper FHG.ZT
  have c0 : (Finset.univ.filter fun v => (FHG.Graph.empty.node v).src ≠ 0).card = 0 := by
    rw [Finset.card_eq_zero];exact Finset.eq_empty_of_forall_notMem fun v => Fin.elim0 v
  have e0 : edgeXT FHG.Graph.empty (FHG.Fld.of z).vec = 0 :=
    Finset.sum_eq_zero fun i _ => Fin.elim0 i
  simp only [c0,e0,pow_zero,Real.exp_zero,one_mul,FHG.er,ENNReal.ofReal_one,mul_one]
  rfl

theorem slice_bound {a b : ℝ} (ha : ∀ ts ∈ simplex (tbox d J) n,
    FHG.er a * activity P g z Φ d J w ev ts ≤ FHG.er b * activity P r z Ψ d J w ev ts) :
    FHG.er a * sliceT P g z Φ d J w ev ≤ FHG.er b * sliceT P r z Ψ d J w ev := by
  unfold sliceT
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono_ae ((ae_restrict_iff' (FH.DR.simplex_meas _ _)).2
    (Eventually.of_forall ha))

theorem z_bound {a : ℝ} (ha : ∀ w : Fin d × Fin d → Letter, ∀ n, ∀ ev : Fin n → FreeEvent,
    sliceT P g z Φ d J (perW w) ev ≤ FHG.er a * sliceT P r z Ψ d J (perW w) ev) :
    FHG.Zper P g (FHG.Fld.of z) Φ d J ≤ FHG.er a * FHG.Zper P r (FHG.Fld.of z) Ψ d J := by
  rw [slices,slices,Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [←ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [←ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (ha w n)

#print axioms z_bound
end FH.CY
