/-
FH.Hot8_Class. Ordinary moves are classified by their true origins. Either endpoint may be the source.
-/
import FH.GX8_F12
import FH.J20_Expectation
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Hot8
open FH FH.U FH.BP FH.HX.Cu FH.DR
open Classical
local notation "er" => ENNReal.ofReal

open FH.HX.Sh (ms MM Sx ms_list Sx_meas ind_t ind_f)
open FH.J17 (Legal)
variable {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    {Q : Box} {P : Params} {M : List Ev} {T r : ℝ} {c : Case} {w : Wit}
    {rk : RankRule} {D C γ : ℝ} {L : List ℝ}

open FH.HX.Sh (J MM.indmul J_congr J_classes ms_forall)
open FH.DT.Charge (card_ms card_mm)
variable {I S : Finset Cell} {z z' : Cell} {t : ℝ} {e : FreeEvent}
    {M' : Multiset Ev} {F : Cell → ℕ → ℝ≥0∞}

def cls (z : Cell) (t : ℝ) (e : FreeEvent) : Prop :=
  ∃ y, moveOrigin e = some (z.1,y) ∧ ⌊t⌋ = z.2

def sel (I : Finset Cell) (t : ℝ) (e : FreeEvent) : Prop := ∃ z ∈ I, cls z t e

theorem cls_meas (z : Cell) (e : FreeEvent) : MeasurableSet {t | cls z t e} := by
  rw [show {t | cls z t e} = {_t : ℝ | ∃ y, moveOrigin e = some (z.1,y)} ∩
    Set.Ico (z.2:ℝ) (z.2+1) by ext; simp [cls,Int.floor_eq_iff,exists_and_right]]
  exact (MeasurableSet.const _).inter measurableSet_Ico

theorem sel_meas (I : Finset Cell) (e : FreeEvent) : MeasurableSet {t | sel I t e} := by
  rw [show {t | sel I t e} = ⋃ i ∈ I, {t | cls i t e} by ext; simp [sel]]
  exact Finset.measurableSet_biUnion _ fun i _ => cls_meas _ _

theorem cls_unique (h : cls z t e) (k : cls z' t e) : z = z' := by
  obtain ⟨x,a,b⟩ := h
  obtain ⟨y,c,d⟩ := k
  exact Prod.ext (Prod.mk.inj (Option.some.inj (a.symm.trans c))).1 (b.symm.trans d)

theorem cls_move (h : cls z t e) : e.isPin = false := by
  obtain ⟨x,a,_⟩ := h
  cases e with
  | pin => cases a
  | move => rfl

def sites (x : Site) : Finset Site := {x,(x.1-1,x.2),(x.1,x.2-1)}

theorem cls_mem (h : cls z t e) : e ∈ BR.evs (sites z.1) := by
  obtain ⟨y,a,_⟩ := h
  cases e with
  | pin => cases a
  | move x o b j b' j' =>
    refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨(x,o,b,j,b',j'),Finset.mem_product.2
      ⟨?_,Finset.mem_univ _⟩,rfl⟩)
    simp only [moveOrigin] at a
    split_ifs at a
    · rw [← (Prod.mk.inj (Option.some.inj a)).1]
      simp [sites]
    · rw [← (Prod.mk.inj (Option.some.inj a)).1]
      cases o <;> simp [sites,nbr]

theorem inside (h : cls z t e) (p : e.ok Q.sites) (a : Q.t0 < t) (b : t < Q.t1) :
    z ∈ BR.cellsOf Q := by
  obtain ⟨y,u,v⟩ := h
  refine Finset.mem_product.mpr ⟨?_,Finset.mem_Icc.mpr ?_⟩
  · cases e with
    | pin => cases u
    | move =>
      simp only [moveOrigin] at u
      split_ifs at u
      · rw [← (Prod.mk.inj (Option.some.inj u)).1];exact p.1
      · rw [← (Prod.mk.inj (Option.some.inj u)).1];exact p.2.1
  rw [← v];exact ⟨Int.floor_mono a.le,Int.floor_mono b.le⟩
#print axioms cls_mem
#print axioms inside
end FH.Hot8
