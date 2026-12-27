/-
Schedules of forced checkerboards on interior time faces, represented by indices of a common spaced mesh.
-/
import FH.DT_ExamBridge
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


structure Schedule (m l : ℕ) (τ : ℝ) (S : Set ℝ) (I : Finset ι) (B : ι → Box)
    (u : ℕ → ℝ) (K : ι → Finset ℕ) (X : THist → ℝ≥0∞) : Prop where
  skip : blind m τ u l ⊆ S
  spaced : Spaced u
  thin : ∀ i ∈ I, ThinPiece m (B i)
  dom : ∀ i ∈ I, PieceDomain m (B i)
  under : ∀ i ∈ I, ∀ j ∈ K i, j < l
  live : ∀ i ∈ I, ∀ j ∈ K i, (B i).t0 ≤ u j ∧ u j ≤ (B i).t1
  unit : ∀ h, X h ≤ 1
  key : ∀ h, X h ≠ 0 → ∀ i ∈ I, ∀ j ∈ K i, Squares.frozen (B i).sites (h.word m (u j))

theorem copy_frozen {x y : Word} (p : Squares.frozen R x) (k : ∀ a ∈ R, y a = x a) :
    Squares.frozen R y := by
  exact ⟨fun i hi => by rw [k i hi]; exact p.1 i hi,
    fun i hi j hj t => by rw [k i hi,k j hj]; exact p.2 i hi j hj t⟩

theorem Schedule.holds {h : THist} {a : Word}
    (r : Schedule m l τ S I B u K X) (p : X h ≠ 0) (hi : i ∈ I)
    (hw : ∀ x ∈ (B i).sites, ∀ t, (B i).t0 < t → t < (B i).t1 →
        wordAt a π t x = h.word m t x) : Flags (B i).sites (tests (B i) u (K i)) a π := by
  intro t ht
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨hj,k⟩ := Finset.mem_filter.1 hj
  apply copy_frozen (r.key h p i hi j hj)
  obtain ⟨s,t⟩ := k
  exact fun x hx => hw x hx _ (by linarith) (by linarith)

def costed (P : Params) (Ψ : FHG.MPot) (τ D : ℝ) (m : ℕ) (w : Word) (B : ι → Box)
    (u : ℕ → ℝ) (K : ι → Finset ℕ) : Loc ι :=
  fun L i => admissible P Ψ τ D (B i) (pres m w L (B i)) u (K i)

theorem Schedule.good_at (r : Schedule m l τ S I B u K X)
    (hm : 2 ≤ m) (dv : Dv I B (FHG.tbox m m) S)
    (ht : ts ∈ Sx 0 m n) (mv : ∀ i, Mv m (ev i))
    (htS : ∀ i, ts i ∉ S) (hp : L.Perm ((lst ts ev).filter fun y => Cr I B y.1 y.2))
    (hi : i ∈ I) : good τ (B i) (pres m w L (B i)) u (K i) := by
  have d := cross_data alphabet_all mv ht.2 htS hp
  refine avoiding r.skip hm dv hi (r.thin i hi) (K:=K) (r.under i hi) ?_
    (fun y hy => ⟨(d y hy).1.okT,(d y hy).2.1,(d y hy).2.2.1⟩) ?_
  · refine hp.symm.pairwise ?_ fun x => x.symm
    exact ((srt_ofFn ev ht.1).sublist (List.filter_sublist ..)).imp fun p => p.ne
  intro y hy
  obtain ⟨j,rfl⟩ := (List.mem_ofFn' _ _).1 (List.mem_filter.1 (hp.mem_iff.1 hy)).1
  exact htS _

end Exam
end FH.DT
#print axioms FH.DT.Exam.Schedule.good_at

