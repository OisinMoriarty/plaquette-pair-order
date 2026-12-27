/-
Disjoint selection classes indexed by first site and unit time cell. Include every possible wrapping move.
-/
import FH.DT_Split
import FH.DT_Moment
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

namespace Charge
open Classical
variable {n : ℕ} {Q : Box} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

variable {m : ℕ} {P₀ : Params} {c : DConst} {S : State} {Φ : MPot} {C Cp : ℝ}
  {rk : RankRule} {X : Fixd} {lam : Record}

variable {I : Finset (Site × ℕ)} {w : Word} {P : Params} {Φp : State → ℕ → MPot}

abbrev CellT := Site × ℕ
def cells (m : ℕ) : Finset CellT := (FHG.tbox m m).sites ×ˢ Finset.range m
def seam (m : ℕ) (z : CellT) : Prop := z.1 ∈ BR.ring (FHG.tbox m m)
def covers (m : ℕ) (I : Finset CellT) : Prop := ∀ z ∈ cells m, seam m z → z ∈ I
def cls (m : ℕ) (z : CellT) (t : ℝ) (e : FreeEvent) : Prop :=
  Mv m e ∧ (e.units.head?.map (·.x) = some z.1) ∧ z.2 ≤ t ∧ t < z.2 + 1
def sel (m : ℕ) (I : Finset CellT) (t : ℝ) (e : FreeEvent) : Prop := ∃ z ∈ I, cls m z t e
theorem cls_meas (m : ℕ) (z : CellT) (e : FreeEvent) : MeasurableSet {t | cls m z t e} :=
  (MeasurableSet.const _).inter ((MeasurableSet.const _).inter measurableSet_Ico)
theorem sel_meas (m : ℕ) (I : Finset CellT) (e : FreeEvent) : MeasurableSet {t | sel m I t e} := by
  rw [show {t | sel m I t e} = ⋃ i ∈ I, {t | cls m i t e} by ext; simp [sel]]
  exact Finset.measurableSet_biUnion _ fun i _ => cls_meas _ _ _

theorem cls_unique {z z' : CellT} {t : ℝ} {e : FreeEvent}
    (h : cls m z t e) (k : cls m z' t e) : z = z' := by
  have u : (0:ℝ) ≤ t := (Nat.cast_nonneg z.2).trans h.2.2.1
  exact Prod.ext (Option.some.inj (h.2.1.symm.trans k.2.1))
    (((Nat.floor_eq_iff u).2 h.2.2).symm.trans ((Nat.floor_eq_iff u).2 k.2.2))

theorem cls_mem {z : CellT} {t : ℝ} {e : FreeEvent} (h : cls m z t e) : e ∈ BR.evs {z.1} := by
  obtain ⟨⟨x,o,a,b,a',b',rfl,_⟩,u,_⟩ := h
  change some x = some z.1 at u
  exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(x,o,a,b,a',b'),Finset.mem_product.2
    ⟨Finset.mem_singleton.2 (Option.some.inj u),Finset.mem_univ _⟩,rfl⟩)

theorem sel_mv {t : ℝ} {e : FreeEvent} (h : sel m I t e) : Mv m e := by
  obtain ⟨_,_,h⟩ := h
  exact h.1

theorem sel_wr {t : ℝ} {e : FreeEvent} (hc : covers m I) (a : 0 < t) (b : t < m)
    (h : Mv m e) (hw : Wr m e) : sel m I t e := by
  obtain ⟨x,o,u,v,u',v',rfl,hx,hn⟩ := wr_move h.okT hw
  have hx' := (mem_bx (d := m) x).1 hx
  have hn' : ¬ ((0 ≤ (FH.nbr x o).1 ∧ (FH.nbr x o).1 < m) ∧ (0 ≤ (FH.nbr x o).2 ∧ (FH.nbr x o).2 < m)) :=
    fun h => hn ((mem_bx _).2 h)
  have hs : x ∈ BR.ring (FHG.tbox m m) := Finset.mem_filter.2 ⟨hx,by
    show x.1 = 0 ∨ x.1 = 0 + (m:ℤ)-1 ∨ x.2 = 0 ∨ x.2 = 0 + (m:ℤ)-1
    cases o <;> simp only [FH.nbr,Bool.false_eq_true,if_false,if_true] at hn' <;> omega⟩
  have hz : (x,⌊t⌋₊) ∈ cells m :=
    Finset.mem_product.2 ⟨hx,Finset.mem_range.2 ((Nat.floor_lt a.le).2 b)⟩
  exact ⟨_,hc _ hz hs,h,rfl,Nat.floor_le a.le,Nat.lt_floor_add_one _⟩

theorem interior_of (hm : 0 < m) {t : ℝ} {e : FreeEvent} (a : 0 < t) (b : t < m)
    (h : Mv m e) (hn : ¬ Wr m e) : Interior (FHG.tbox m m) t e := by
  obtain ⟨x,o,u,v,u',v',rfl,hx,he⟩ := h
  exact ⟨a,by simpa [FHG.tbox,Box.t1,hm] using b,x,o,u,v,u',v',rfl,hx,
    by_contra fun hy => hn ⟨⟨_,v,v'⟩,List.mem_cons_of_mem _ (List.mem_cons_self ..),hy⟩,he⟩

end Charge
end FH.DT
#print axioms FH.DT.Charge.sel_wr
#print axioms FH.DT.Charge.interior_of
