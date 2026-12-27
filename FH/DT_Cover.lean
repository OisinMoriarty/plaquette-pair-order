/-
One- and two-point interval tests covering every short cyclic gap. Mirrored and forward grids both stay in the time period.
-/
import FH.DT_Slab
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Alter
open Classical
variable {m n : ℕ} {a q s t u : ℝ} {rev : Bool} {ts : Times n}

def N (m : ℕ) (q : ℝ) := ⌊(m:ℝ)/2/q⌋₊+1
def edge (m : ℕ) (q : ℝ) (rev : Bool) (k : ℕ) :=
  if rev then (m:ℝ) - k*q else k*q
def pay (m : ℕ) (q : ℝ) (ts : Times n) : ℝ≥0∞ :=
  HX.Sh.ind (1 ≤ (box false 0 q ts).card) +
    ∑ rev : Bool, ∑ k ∈ Finset.range (N m q),
      HX.Sh.ind (2 ≤ (box rev (edge m q rev k) (2*q) ts).card)

theorem box_ms (rev : Bool) (a s : ℝ) (p : ℕ) :
    Measurable fun ts : Times n => HX.Sh.ind (p ≤ (box rev a s ts).card) := by
  have h : Measurable fun ts : Times n => ((box rev a s ts).card:ℝ) := by
    have e (ts : Times n) : ((box rev a s ts).card:ℝ) =
        ∑ i, if coord rev a (ts i) ∈ Set.Ico 0 s then (1:ℝ) else 0 := by
      rw [← Finset.sum_filter]; simp [box]
    simp only [e]
    refine Finset.measurable_sum _ fun i _ => Measurable.ite
      (measurableSet_Ico.preimage ?_) measurable_const measurable_const
    cases rev
    · exact (measurable_pi_apply i).sub_const _
    · exact measurable_const.sub (measurable_pi_apply i)
  refine Measurable.ite ?_ measurable_const measurable_const
  have e (ts : Times n) : p ≤ (box rev a s ts).card ↔ (p:ℝ) ≤ (box rev a s ts).card := by norm_cast
  simp only [e]
  exact measurableSet_le measurable_const h

theorem pay_ms (m : ℕ) (q : ℝ) : Measurable (pay (n := n) m q) :=
  (box_ms _ _ _ _).add (Finset.measurable_sum _ fun rev _ => Finset.measurable_sum _ fun k _ => box_ms _ _ _ _)

theorem edge_fits (hm : 2 ≤ m) (hq : 0 < q) (rev : Bool) {k : ℕ} (hk : k ∈ Finset.range (N m q)) :
    Fits m rev (edge m q rev k) := by
  have u : (k:ℝ)*q ≤ m/2 := by
    rw [← le_div_iff₀ hq]
    exact (Nat.le_floor_iff (by positivity)).1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  cases rev <;> simp only [Fits,edge,if_true,Bool.false_eq_true,if_false] <;>
    constructor <;> linarith [show 0 ≤ (k:ℝ)*q by positivity]

theorem grid (hq : 0 < q) (ht : 0 ≤ t) (ht' : t ≤ m/2) (htu : t ≤ u) (hu : u-t < q) :
    ∃ k ∈ Finset.range (N m q), t - k*q ∈ Set.Ico 0 (2*q) ∧ u-k*q ∈ Set.Ico 0 (2*q) := by
  let k := ⌊t/q⌋₊
  have v : (k:ℝ)*q ≤ t := (le_div_iff₀ hq).1 (Nat.floor_le (by positivity))
  have w : t < ((k:ℝ)+1)*q := (div_lt_iff₀ hq).1 (Nat.lt_floor_add_one _)
  refine ⟨k,Finset.mem_range.2 (Nat.lt_succ_iff.2 (Nat.floor_mono (div_le_div_of_nonneg_right ht' hq.le))),?_⟩
  simp only [Set.mem_Ico]
  constructor <;> constructor <;> linarith

theorem close_pay (m : ℕ) (hq : 0 < q) {i j : Fin n}
    (hi : 0 < ts i) (hj : ts j < m) (hij : ts i < ts j) (h : ts j - ts i < q) :
    1 ≤ pay m q ts := by
  have e : ∃ rev, ∃ k ∈ Finset.range (N m q),
      i ∈ box rev (edge m q rev k) (2*q) ts ∧ j ∈ box rev (edge m q rev k) (2*q) ts := by
    by_cases ht : ts i ≤ (m:ℝ)/2
    · obtain ⟨k,hk,r,t⟩ := grid hq hi.le ht hij.le h
      exact ⟨false,k,hk,mem_box.2 r,mem_box.2 t⟩
    · obtain ⟨k,hk,r,t⟩ := grid (m := m) (t := m - ts j) (u := m - ts i)
        hq (by linarith) (by linarith) (by linarith) (by linarith)
      refine ⟨true,k,hk,mem_box.2 ?_,mem_box.2 ?_⟩ <;>
        simp only [coord,edge,if_true,Set.mem_Ico] at r t ⊢ <;> constructor <;> linarith [r.1,r.2,t.1,t.2]
  obtain ⟨rev,k,hk,a,b⟩ := e
  have h2 : 2 ≤ (box rev (edge m q rev k) (2*q) ts).card :=
    Finset.one_lt_card.2 ⟨i,a,j,b,fun e => hij.ne (congrArg ts e)⟩
  refine le_add_left (le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ rev)))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le _) hk)
  rw [ind_t h2]

theorem seam_pay (m : ℕ) {i : Fin n} (hi : 0 < ts i) (h : ts i < q) :
    1 ≤ pay m q ts := by
  have u : 1 ≤ (box false 0 q ts).card := Finset.card_pos.2 ⟨i,mem_box.2
    (by simp [coord,hi.le,h])⟩
  unfold pay; rw [ind_t u]; exact le_add_right le_rfl

end Alter
end FH.DT
#print axioms FH.DT.Alter.close_pay
