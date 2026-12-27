/-
Free pins retain their original cells under cutting. Wrapped moves carry no pin.
-/
import FH.C13_Seam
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

theorem seam_mask {s : Fin k → ℝ} {e : Fin k → FreeEvent}
    (hp : (L ++ lst s e).Perm (lst ts ev)) :
    mask (recT d w L).timed s e ⊆ mask [] ts ev := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx|hx
  · obtain ⟨a,ha,_⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨ha,p⟩ := List.mem_filter.mp ha
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
    exact False.elim (Bool.false_ne_true p)
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  have v : (s i, e i) ∈ lst ts ev :=
    hp.mem_iff.mp (List.mem_append_right L (List.mem_ofFn.mpr ⟨i,rfl⟩))
  obtain ⟨j,q⟩ := List.mem_ofFn.mp v
  have pi := (Finset.mem_filter.mp hi).2
  obtain ⟨hs,he⟩ := Prod.mk.inj q
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he];exact pi⟩,by rw [hs,he]⟩)

theorem seam_fresh {s : Fin k → ℝ} {e : Fin k → FreeEvent}
    (D : FH.R4.Dt d d w ts ev)
    (hp : (L ++ lst s e).Perm (lst ts ev)) (hL : ∀ y ∈ L, Wr d y.2) :
    ∀ i, ∀ a ∈ (recT d w L).timed, s i ≠ a.t := by
  intro i a ha
  obtain ⟨a,hb,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,hc⟩ := List.mem_flatMap.mp hb
  change s i ≠ a.t
  rw [(mem_hvT (ok_all D hp y (List.mem_append_left _ hy)) (hL y hy) a hc).1]
  exact Ne.symm ((List.pairwise_append.mp (nd_all D hp)).2.2 y hy (s i,e i)
    (List.mem_ofFn.mpr ⟨i,rfl⟩))

#print axioms seam_mask
end FH.C13
