/-
  Mean-square errors and integrated costs on individual refined cells.
-/
import FH.SH_VPrepared
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


variable {n : ℕ} {U W : V → V} {q : V → ℝ} {M A B : ℝ} {D : V → ℝ}
def localEn (W U : V → V) {n : ℕ} (k : Cx n) :=
  en (cell n k) (fun x => W x - U x)

theorem local_nn (W U : V → V) (k : Cx n) : 0 ≤ localEn W U k :=
  integral_nonneg fun _ => sq_nn _

theorem err_split (hw : L2v Q W) (hu : L2v Q U) (k : Cx n) (v : V) :
    err W k v ≤ 2 * localEn W U k + 2 * err U k v := by
  have hv := L2v_cont (f := fun _ => v) continuous_const
  have h1 := (hw.sub hu).isq.mono_set (cell_Q n k)
  have h2 := (hu.sub hv).isq.mono_set (cell_Q n k)
  unfold err localEn en
  rw [← integral_const_mul,← integral_const_mul,← integral_add (h1.const_mul 2) (h2.const_mul 2)]
  refine integral_mono ((hw.sub hv).isq.mono_set (cell_Q _ _))
    ((h1.const_mul 2).add (h2.const_mul 2)) fun x => ?_
  simpa only [sub_add_sub_cancel] using vadd (W x-U x) (U x-v)

theorem err_bound (hw : L2v Q W) (k : Cx n) {v : V} (hv : nE v ≤ M) :
    err W k 0 ≤ 2 * err W k v + 2 * (wt n * M^2) := by
  have h := err_split hw (L2v_cont (f := fun _ => v) continuous_const) k 0
  have e : err (fun _ => v) k 0 = wt n * FHE.sq v := by
    rw [err_zero,en,setIntegral_const,wt_real,smul_eq_mul]
  rw [e] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (vbnd hv) (wt_pos n).le) (by norm_num)))

def bill (D : V → ℝ) {n : ℕ} (k : Cx n) := ∫ x in cell n k, D x

theorem bill_some (hu : L2v Q U) (hi : IntegrableOn D Q) (k : Cx n) (a : Slope q M)
    (h : ∀ x ∈ cell n k, price A B (some a) (U x) ≤ D x) :
    wt n * FHE.conj q a.v + A * err U k a.v ≤ bill D k := by
  have h1 : IntegrableOn (fun _ => FHE.conj q a.v) (cell n k) := integrableOn_const (wt_fin k)
  have h2 := ((hu.sub (L2v_cont (f := fun _ => a.v) continuous_const)).isq.mono_set
    (cell_Q n k)).const_mul A
  have hi' : IntegrableOn (fun x => FHE.conj q a.v + A * FHE.sq (U x-a.v)) (cell n k) := h1.add h2
  have hm : MeasurableSet (cell n k) := meas_oc n (fun j => (k j:ℕ))
  have he := setIntegral_mono_on hi' (hi.mono_set (cell_Q n k)) hm h
  rw [integral_add h1 h2,setIntegral_const,wt_real,smul_eq_mul,integral_const_mul] at he
  exact he

theorem bill_none (hu : L2v Q U) (hi : IntegrableOn D Q) (k : Cx n)
    (h : ∀ x ∈ cell n k, B * FHE.sq (U x) ≤ D x) :
    B * err U k 0 ≤ bill D k := by
  have hm : MeasurableSet (cell n k) := meas_oc n (fun j => (k j:ℕ))
  have he := setIntegral_mono_on ((hu.isq.mono_set (cell_Q n k)).const_mul B)
    (hi.mono_set (cell_Q n k)) hm h
  rw [integral_const_mul] at he
  rw [err_zero]
  exact he

#print axioms err_split
#print axioms err_bound
#print axioms bill_some
#print axioms bill_none
end FH.QG.SH.VF
