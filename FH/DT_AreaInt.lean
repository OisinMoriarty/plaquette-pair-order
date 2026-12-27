/-
Factor the crossing integral using the disjoint spatial boundary classes. The resulting exponent is a sum of piecewise durations times local rates.
-/
import FH.DT_Rim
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

namespace Partition
open Classical
open FH.BR
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k : ℕ} {Φ : FHG.MPot} {ε₀ : ℝ} {w : Word} {lam : Record}

open FH.HX.Cu.KQ
variable {str β : ℝ} {L ℓ : List Ev} {b : Fin 3 → ℝ} {bs : ι → Fin 3 → ℝ}

variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {X : THist → ℝ≥0∞}
variable {z : State} {Φp : State → ℕ → FHG.MPot}

variable {A : Finset FreeEvent}

def rimFee (P : Params) (β : ℝ) (Q : Box) : ℝ :=
  rateA P β (evs (ring Q)) * (Q.t1 - Q.t0)

def rimLaw (P : Params) (β : ℝ) (I : Finset ι) (B : ι → Box) (M : Multiset Ev) : ℝ≥0∞ :=
  FH.HX.Sh.ind (∀ x ∈ M, ∃ i ∈ I, rim (B i) x.1 x.2) *
    ∏ i ∈ I, atom P β (evs (ring (B i))) (M.filter fun x => rim (B i) x.1 x.2)

theorem rimLaw_mm (P : Params) (β : ℝ) (I : Finset ι) (B : ι → Box) :
    MM (rimLaw P β I B) := by
  have e : ∀ ev, MeasurableSet {t : ℝ | ∃ i ∈ I, rim (B i) t ev} := fun ev => by
    rw [show {t : ℝ | ∃ i ∈ I, rim (B i) t ev} = ⋃ i ∈ I, {t | rim (B i) t ev} by ext; simp]
    exact Finset.measurableSet_biUnion _ fun i _ => rim_meas (B i) ev
  exact MM.indmul (G:=fun M => ∏ i ∈ I,
    atom P β (evs (ring (B i))) (M.filter fun x => rim (B i) x.1 x.2))
    (fun n ev => Finset.measurable_prod _ fun i _ =>
      ((atom_mm _ _ _).filt (rim_meas (B i))) n ev)
    (p := fun t ev => ∃ i ∈ I, rim (B i) t ev) e

theorem rim_atom (P : Params) (β : ℝ) (Q : Box) :
    J Q.t0 Q.t1 (atom P β (evs (ring Q))) ≤ er (Real.exp (rimFee P β Q)) := by
  have len : Q.t0 < Q.t1 := by unfold Box.t1; linarith [Q.hlen]
  have h := FH.HX.Cu.exp_sum _ len (rateA_nn P β (evs (ring Q))) (toll_sum _ _ _).le 1
  unfold J
  simp_rw [atom_ms]
  simpa only [one_mul] using h

theorem rim_bound (P : Params) (β : ℝ) (D : Dv I B Q S) (K : ℝ≥0∞) :
    J Q.t0 Q.t1 (fun M => K * rimLaw P β I B M) ≤
      K * er (Real.exp (∑ i ∈ I, rimFee P β (B i))) := by
  rw [J_mul (rimLaw_mm P β I B)]
  unfold rimLaw
  rw [J_classes Q.t0 Q.t1 (fun i => rim_meas (B i)) (fun i => atom_mm P β (evs (ring (B i)))) I
    (fun i hi j hj t ev h h' => rim_inj D hi hj h h'),Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  refine mul_le_mul_left' (Finset.prod_le_prod' fun i hi => ?_) _
  exact (J_window (D.sub i hi).2.1 (D.sub i hi).2.2 (p := rim (B i)) (fun _ _ h => h.2.2) _).trans
    (rim_atom P β _)

theorem rim_cover (P : Params) (β : ℝ) (D : Dv I B (FHG.tbox m m) S)
    (ht : ts ∈ Sx (FHG.tbox m m).t0 (FHG.tbox m m).t1 n)
    (htS : ∀ i, ts i ∉ S) (hc : ∀ i, Cr I B (ts i) (ev i)) :
    (∏ i, toll P β (alphabet m) (ev i)) ≤ rimLaw P β I B (ms ts ev) := by
  by_cases ok : ∀ i, ev i ∈ alphabet m
  swap
  · push_neg at ok
    obtain ⟨i,hi⟩ := ok
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [toll,if_neg hi])]
    exact zero_le _
  have cov : ∀ y ∈ ms ts ev, ∃ i ∈ I, rim (B i) y.1 y.2 :=
    (ms_forall (p:=fun t e => ∃ i ∈ I, rim (B i) t e)).2 fun i => rim_cross D (ht.2 i).1 (ht.2 i).2 (htS i) (ok i) (hc i)
  have valid : ∀ y ∈ ms ts ev, y.2 ∈ alphabet m :=
    (ms_forall (p:=fun _ e => e ∈ alphabet m)).2 ok
  rw [rimLaw,ind_t cov,one_mul,← atom_prod P β D valid cov,atom_ms]

end Partition
end FH.DT
#print axioms FH.DT.Partition.rim_cover
#print axioms FH.DT.Partition.rim_bound

