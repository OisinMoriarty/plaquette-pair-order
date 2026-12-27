/-
The pathwise indicator in a torus trace forces the checkerboard constraints on every subbox with its actual crossing prescription.
-/
import FH.DT_ExamSchedule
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


namespace Exam
open Partition Mirror Inspect Temporal FH.F4
open Classical
open FH.BR
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k : ℕ} {Φ : FHG.MPot} {ε₀ : ℝ} {w : Word} {lam : Record}

open FH.HX.Cu.KQ
variable {str β : ℝ} {L ℓ : List Ev} {b : Fin 3 → ℝ} {bs : ι → Fin 3 → ℝ}

variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {X : THist → ℝ≥0∞}
variable {z : State} {Φp : State → ℕ → FHG.MPot}

variable {C e τ D : ℝ} {Ψ : FHG.MPot} {u : ℕ → ℝ} {K : ι → Finset ℕ} {i : ι} {l : ℕ}
variable {π : List Timed} {T : Finset ℕ} {R : Finset Site}


set_option maxHeartbeats 600000 in
theorem cut (hm : 2 ≤ m) (dv : Dv I B (FHG.tbox m m) S)
    (hu : FH.KQ.Sup z Ψ) (pf : PrefixOn z m Φ D) (r : Schedule m l τ S I B u K X)
    (d : Dt m m (wp m w) ts ev) (mv : ∀ i, Mv m (ev i)) (cl : run (bT m ts ev) w = some w)
    (htS : ∀ i, ts i ∉ S) (hp : L.Perm ((lst ts ev).filter fun y => Cr I B y.1 y.2))
    (g : X (tH w ts ev) ≠ 0) :
    rawOpen z.P Φ m w L (lst ts ev) ≤
      er (Real.exp (pieceCost I B z.P.ε₀)) * er ((cuts m L).map (ampL z.P 0 0)).prod *
      ∏ i ∈ I, costed z.P Ψ τ D m (wp m w) B u K L i (innerList (B i) (lst ts ev)) := by
  by_cases h0 : rawOpen z.P Φ m w L (lst ts ev) = 0
  · rw [h0]; exact zero_le _
  have so : Srt (lst ts ev) := srt_ofFn ev d.mono
  have rng : ∀ y ∈ cuts m (lst ts ev),
      (FHG.tbox m m).t0 < y.1 ∧ y.1 < (FHG.tbox m m).t1 ∧ y.1 ∉ S := by
    intro y hy
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).1 (List.mem_filter.1 hy).1
    rw [tlen hm]
    exact ⟨(d.rng i).1,(d.rng i).2,htS i⟩
  obtain ⟨u,v,huv,hw,h⟩ := piece_path dv (ℓ:=cuts m (lst ts ev)) (P:=z.P) (g:=0) (b:=0) le_rfl pf.1
    (seam_in hm (wp m w) L) (e:=.open_) trivial (so.sublist (List.filter_sublist ..))
    rng (cuts_perm hp m) h0
  refine h.trans (mul_le_mul_left' ?_ _)
  have e : ∀ i ∈ I, (cuts m (lst ts ev)).filter (fun y => inP (B i) y.1 y.2) =
      innerList (B i) (tH w ts ev).2 := fun i hi => inner_cuts dv hi _
  rw [Finset.prod_congr (s₂:=I) (g:=fun i => wL z.P 0 0 (FHG.PhiOnM Φ (B i) .open_ []) (B i) (u i) (v i)
    (piece m (wp m w) L (B i) (u i) (v i)).timed (innerList (B i) (tH w ts ev).2)) rfl
    (fun i hi => by rw [e i hi]; rfl)]
  refine Finset.prod_le_prod' fun i hi => ?_
  have q : good τ (B i) (pres m (wp m w) L (B i)) _ (K i) :=
    r.good_at hm dv ⟨d.mono,d.rng⟩ mv htS hp hi
  refine Exam.local_le (prefix_subbox hm dv hu pf hi) q (huv i hi) (r.holds g hi ?_)
    (so.sublist (List.filter_sublist ..))
  intro x hx t t0 t1
  have a := hw i hi x hx t t0 t1
  rw [e i hi] at a
  exact a.trans (word_opened hm d mv cl (lifted dv d hp) t ((dv.sub i hi).1 hx))

end Exam
end FH.DT
#print axioms FH.DT.Exam.cut

