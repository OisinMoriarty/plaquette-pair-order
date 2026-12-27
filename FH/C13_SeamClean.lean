/-
Every defect-free strict support of a torus trajectory has a clean representative in the finite cube.
-/
import FH.C13_SeamMask
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C13
open FH FH.HX.Cu FH.HX.Sh FH.BR Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v : Word} {d n k p : ℕ}

variable {X T : Finset Cell} {H : History} {marks : FHG.Marks}
    {Φ Ψ Υ : FHG.MPot} {ε δ a b r : ℝ}
    {lam : Record} {ext : FHG.ExtM} {G : FHG.Graph}
    {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {pres : List Timed}

open FHG FH.RiskC
variable {L Ml : List Ev}

theorem seam_clean (hd : 2 ≤ d) (D : FH.R4.Dt d d w ts ev)
    (hp : (L ++ Ml).Perm (lst ts ev)) (hL : ∀ y ∈ L, Wr d y.2)
    (hM : ∀ y ∈ Ml, ¬ Wr d y.2) (sr : FH.HX.Cu.Srt Ml)
    (off : ¬hits (bd (tbox d d) ∪ mask [] ts ev) X) :
    Clean X ⟨w,chron (rawT d L Ml)⟩ [] := by
  have rng : ∀ y ∈ L ++ Ml, 0 < y.1 ∧ y.1 < d :=
    fun y hy => lst_forall (p := fun y => 0 < y.1 ∧ y.1 < d).mpr D.rng y (hp.mem_iff.mp hy)
  have ok := ok_all D hp
  have s := seam_source hd w (L:=L) (fun y hy =>
    ⟨ok y (List.mem_append_left _ hy),hL y hy,rng y (List.mem_append_left _ hy)⟩)
  have he := seam_unwrap (fun y hy => ok y (List.mem_append_right _ hy)) hM
  obtain ⟨k,t,e,hm,rfl⟩ := srt_get Ml sr
  have ht : t ∈ simplex (tbox d d) k := by
    refine ⟨hm,fun i => ?_⟩
    rw [show (tbox d d).t1 = d by simp [tbox,Box.t1,show 0 < d by omega]]
    exact rng (t i,e i) (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have eq : chron (rawT d L (lst t e)) = allActs (recT d w L).timed t e := by
    rw [rawT,lst,List.map_ofFn];rfl
  have run := run_bx hd D hp hL hM
  rw [eq] at run ⊢
  refine s.clean ht (fun i => he (t i,e i) (List.mem_ofFn.mpr ⟨i,rfl⟩)) (seam_fresh D hp hL) run ?_
  rintro ⟨z,hz,hx⟩
  exact off ⟨z,(Finset.union_subset_union_right (seam_mask (d:=d) (w:=w) hp)) hz,hx⟩

theorem seam_repr (hd : 2 ≤ d) (D : FH.R4.Dt d d w ts ev)
    (off : ¬hits (bd (tbox d d) ∪ mask [] ts ev) X) (st : Str (tbox d d) X) :
    ∃ H : History, AgreeOn X (liftH d d w (FH.R4.b0 ts ev)) H ∧ Clean X H [] := by
  let u := fun y : Ev => decide (Wr d y.2)
  let L := (lst ts ev).filter u
  let Ml := (lst ts ev).filter (fun y => !u y)
  have hp : (L ++ Ml).Perm (lst ts ev) := List.filter_append_perm u _
  have hL : ∀ y ∈ L, Wr d y.2 := by simp [L,u]
  have hM : ∀ y ∈ Ml, ¬ Wr d y.2 := by simp [Ml,u]
  have sr : FH.HX.Cu.Srt Ml := (srt_ofFn ev D.mono).filter _
  exact ⟨_,agree_bx hd D hp hL hM st,seam_clean hd D hp hL hM sr off⟩

#print axioms seam_repr
end FH.C13
