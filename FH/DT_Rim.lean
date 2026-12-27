/-
Crossing marks localized by the piece containing their starting site and time. Counting each alphabet only for the duration of that piece avoids a uniform-in-time loss for multiscale divisions.
-/
import FH.DT_PressSplit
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

def alphabet (m : ℕ) : Finset FreeEvent :=
  (evs (FHG.tbox m 1).sites).filter (Mv m)

theorem alphabet_all : Covered m S I B (alphabet m) := by
  intro t e _ _ _ h _
  refine Finset.mem_filter.2 ⟨?_,h⟩
  obtain ⟨x,o,a,b,a',b',rfl,hx,_⟩ := h
  exact Finset.mem_union_left _ (Finset.mem_image.2
    ⟨(x,o,a,b,a',b'),Finset.mem_product.2 ⟨hx,Finset.mem_univ _⟩,rfl⟩)

def src : FreeEvent → Site
  | .move x .. => x
  | .pin x .. => x

def rim (Q : Box) (t : ℝ) (e : FreeEvent) : Prop :=
  src e ∈ Q.sites ∧ e ∈ evs (ring Q) ∧ Q.t0 < t ∧ t < Q.t1

theorem rim_meas (Q : Box) (e : FreeEvent) : MeasurableSet {t | rim Q t e} :=
  (MeasurableSet.const _).inter ((MeasurableSet.const _).inter measurableSet_Ioo)

theorem rim_inj (D : Dv I B Q S) {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    {t : ℝ} {e : FreeEvent} (h : rim (B i) t e) (k : rim (B j) t e) : i = j :=
  D.dis i hi j hj _ t h.1 h.2.2 k.1 k.2.2

theorem rim_cross (D : Dv I B (FHG.tbox m m) S) {t : ℝ}
    (a : (FHG.tbox m m).t0 < t) (b : t < (FHG.tbox m m).t1) (s : t ∉ S)
    {e : FreeEvent} (u : e ∈ alphabet m) (p : Cr I B t e) :
    ∃ i ∈ I, rim (B i) t e := by
  obtain ⟨x,o,c,d,c',d',rfl,hx,_⟩ := (Finset.mem_filter.1 u).2
  obtain ⟨i,hi,xi,ti⟩ := D.cov x hx t a b s
  refine ⟨i,hi,xi,?_,ti⟩
  have no : FH.nbr x o ∉ (B i).sites := fun h =>
    p i hi ⟨by simpa [FreeEvent.units] using And.intro xi h,ti⟩
  have xr : x ∈ ring (B i) := by
    refine Finset.mem_filter.2 ⟨xi,?_⟩
    rw [mem_s] at xi no
    cases o <;> simp only [FH.nbr,Bool.false_eq_true,if_false,if_true] at no <;> omega
  exact Finset.mem_union_left _ (Finset.mem_image.2
    ⟨(x,o,c,d,c',d'),Finset.mem_product.2 ⟨xr,Finset.mem_univ _⟩,rfl⟩)

def atom (P : Params) (β : ℝ) (A : Finset FreeEvent) (M : Multiset Ev) : ℝ≥0∞ :=
  (M.map fun y => toll P β A y.2).prod

theorem atom_ms (P : Params) (β : ℝ) (A : Finset FreeEvent) (ts : Fin n → ℝ)
    (ev : Fin n → FreeEvent) : atom P β A (ms ts ev) = ∏ i, toll P β A (ev i) := by
  rw [atom,ms,Multiset.map_map]
  rfl

theorem atom_mm (P : Params) (β : ℝ) (A : Finset FreeEvent) : MM (atom P β A) := by
  intro n ev
  simp_rw [atom_ms]
  exact measurable_const

theorem atom_prod (P : Params) (β : ℝ) (D : Dv I B Q S) {M : Multiset Ev}
    (ok : ∀ y ∈ M, y.2 ∈ alphabet m)
    (cov : ∀ y ∈ M, ∃ i ∈ I, rim (B i) y.1 y.2) :
    atom P β (alphabet m) M =
    ∏ i ∈ I, atom P β (evs (ring (B i))) (M.filter fun y => rim (B i) y.1 y.2) := by
  induction M using Multiset.induction_on with
  | empty => simp [atom]
  | cons y M ih =>
    obtain ⟨i,hi,h⟩ := cov y (Multiset.mem_cons_self ..)
    have u := ok y (Multiset.mem_cons_self ..)
    specialize ih (fun z hz => ok z (Multiset.mem_cons_of_mem hz))
      (fun z hz => cov z (Multiset.mem_cons_of_mem hz))
    have e : atom P β (alphabet m) (y ::ₘ M) = toll P β (alphabet m) y.2 * atom P β (alphabet m) M := by
      rw [atom,Multiset.map_cons,Multiset.prod_cons]; rfl
    rw [e,ih,← Finset.mul_prod_erase I _ hi,← Finset.mul_prod_erase I _ hi,
      Multiset.filter_cons_of_pos (p:=fun y : Ev => rim (B i) y.1 y.2) M h,← mul_assoc]
    congr 1
    · simp only [atom,Multiset.map_cons,Multiset.prod_cons,toll,if_pos u,if_pos h.2.1]
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Multiset.filter_cons_of_neg]
      exact fun v => Finset.ne_of_mem_erase hj (rim_inj D (Finset.mem_of_mem_erase hj) hi v h)

end Partition
end FH.DT
#print axioms FH.DT.Partition.rim_cross
#print axioms FH.DT.Partition.atom_prod

