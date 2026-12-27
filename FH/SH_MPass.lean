/-
  Poisson crossing factors are kept to the first power, with no restriction on alignment of the seams.
-/
import FH.SH_MEnergy
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {G : Graph} {lam : Record} {ℓ L : List Ev}


variable {c : Case} {F : Tilt G} {κ : FreeEvent → ℝ≥0∞}

def CapRate (I : Finset ι) (B : ι → Box) (Q : Box) (S : Set ℝ)
    (c : Case) (F : Tilt G) (κ : FreeEvent → ℝ≥0∞) : Prop :=
  ∀ y : Ev, Q.t0 < y.1 → y.1 < Q.t1 → y.1 ∉ S → y.2.ok Q.sites → Cr I B y.1 y.2 →
    er (rate c F y) ≤ κ y.2

theorem crossing (L : List Ev) (hL : ∀ y ∈ L, er (rate c F y) ≤ κ y.2) :
    er (L.map (rate c F)).prod ≤ (L.map fun y => κ y.2).prod := by
  induction L with
  | nil => simp
  | cons y L ih =>
    simp only [List.map_cons,List.prod_cons,ENNReal.ofReal_mul (rate_nn c F y)]
    exact mul_le_mul' (hL y List.mem_cons_self) (ih (fun z hz => hL z (List.mem_cons_of_mem _ hz)))

open Classical in
theorem pass (D : Dv I B Q S) (hc : CapRate I B Q S c F κ)
    (h0 : Valid Q lam G ℓ)
    (ht : ∀ y ∈ ℓ, Q.t0 < y.1 ∧ y.1 < Q.t1 ∧ y.1 ∉ S)
    (hL : L.Perm (ℓ.filter fun y => Cr I B y.1 y.2)) :
    er (ℓ.map (rate c F)).prod ≤ (L.map fun y => κ y.2).prod *
    ∏ i ∈ I, er ((part (B i) ℓ).map (rate c F)).prod := by
  rw [split_prod D,← (hL.map _).prod_eq,
    ENNReal.ofReal_mul (prod_nn _ (rate_nn _ _) _),
    ENNReal.ofReal_prod_of_nonneg fun _ _ => prod_nn _ (rate_nn _ _) _]
  refine mul_le_mul' (crossing L fun y hy => ?_) le_rfl
  obtain ⟨h,hh⟩ := List.mem_filter.1 (hL.mem_iff.1 hy)
  obtain ⟨hl,hu,hs⟩ := ht y h
  exact hc y hl hu hs (h0.1 y h) (of_decide_eq_true hh)

def times (G : Graph) (S : Set ℝ) := S ∪ Set.range fun i => (G.node i).time

theorem avoid (D : Dv I B Q S) (G : Graph) : Dv I B Q (times G S) :=
  ⟨D.sub, fun x hx t ht ht' he => D.cov x hx t ht ht' fun hs => he (.inl hs), D.dis,
    D.vol, D.cnt.union (Set.finite_range _)⟩

#print axioms pass
#print axioms avoid
end FH.QG.SH.MF
