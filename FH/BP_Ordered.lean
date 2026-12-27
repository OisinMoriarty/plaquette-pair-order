/-
FH.BP_Ordered. The incoming time is the preceding free event or the left endpoint. Removing the first coordinate gives a new left endpoint with no change in the remaining costs.
-/
import FH.BP_Peak
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

variable {n : ℕ}
def prev (a : ℝ) (ts : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.val = 0 then a else ts ⟨i.val-1,by omega⟩

theorem prev_between {ts : Fin n → ℝ} (ht : StrictMono ts) {i j : Fin n}
    (h : i < j) (a : ℝ) : ts i ≤ prev a ts j ∧ prev a ts j < ts j := by
  unfold prev
  rw [dif_neg (show j.val ≠ 0 by omega)]
  exact ⟨ht.monotone (by simp only [Fin.le_def]; omega),ht (by simp only [Fin.lt_def];omega)⟩

theorem prev_succ (ts : Fin (n+1) → ℝ) (a : ℝ) (i : Fin n) :
    prev a ts i.succ = prev (ts 0) (Fin.tail ts) i := by
  unfold prev
  rw [dif_neg (by simp)]
  split
  · congr 1
    ext
    simp_all
  · unfold Fin.tail
    congr 1
    ext
    simp only [Fin.val_succ]
    omega

def sumPeak (q a : ℝ) (L : List ℝ) (ts : Fin n → ℝ) :=
  ∑ i, peak q (prev a ts i) (ts i) L

def mult (q : ℝ) (L : List ℝ) (a : ℝ) (ts : Fin n → ℝ) := E (sumPeak q a L ts / 2)

theorem mult_zero (q : ℝ) (L : List ℝ) (a : ℝ) (ts : Fin 0 → ℝ) : mult q L a ts = 1 := by
  simp [mult,sumPeak]

theorem mult_succ (q : ℝ) (L : List ℝ) (a : ℝ) (ts : Fin (n+1) → ℝ) :
    mult q L a ts = factor q L a (ts 0) * mult q L (ts 0) (Fin.tail ts) := by
  unfold mult sumPeak factor
  rw [Fin.sum_univ_succ,add_div,E_add]
  have p : prev a ts 0 = a := by simp [prev]
  simp only [p,prev_succ]
  rfl

theorem factor_ms {α : Type} [MeasurableSpace α] {u v : α → ℝ} (hu : Measurable u)
    (hv : Measurable v) (q : ℝ) (L : List ℝ) : Measurable (fun y => factor q L (u y) (v y)) :=
  (Real.measurable_exp.comp ((peak_ms hu hv q L).div_const 2)).ennreal_ofReal

attribute [irreducible] mult
theorem mult_ms (q : ℝ) (L : List ℝ) (n : ℕ) :
    Measurable fun p : ℝ × (Fin n → ℝ) => mult q L p.1 p.2 := by
  induction n with
  | zero => simp only [mult_zero]; exact measurable_const
  | succ n ih =>
    simp only [mult_succ]
    have t0 : Measurable fun p : ℝ × (Fin (n + 1) → ℝ) => p.2 0 := (measurable_pi_apply 0).comp measurable_snd
    have h2 : Measurable fun p : ℝ × (Fin (n + 1) → ℝ) => (p.2 0, Fin.tail p.2) :=
      t0.prodMk (measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).comp measurable_snd)
    have h1 : Measurable fun p : ℝ × (Fin (n+1) → ℝ) => factor q L p.1 (p.2 0) :=
      factor_ms measurable_fst t0 q L
    have h3 : Measurable fun p : ℝ × (Fin (n+1) → ℝ) => mult q L (p.2 0) (Fin.tail p.2) := ih.comp h2
    exact h1.mul h3

#print axioms mult_ms
end FH.BP
