/-
Local hypotheses for coupling an entire C.13 stage. These will be proved for the corrected path model.
-/
import FH.CY_Zone
import FH.CN_Iso
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.CN FH.R5
variable {M : PM} {g g' R T δ E B ε : ℝ} {j n W : ℕ} {y : Fld}
  {U V : Pot M} {F : Fam M g} {F' : Fam M g'} {L : Label M g} {L' : Label M g'}
  {X Y : Finset M.Cell} {Q : M.Cb} {ω : M.Hist} {G : ML M}

def Only (X : Finset M.Cell) (G A : ML M) : Prop :=
  G.filter (fun z => M.mcell z ∈ X) = A

theorem Only.empty (h : ¬M.has X G) : Only (M:=M) X G ∅ :=
  Finset.filter_eq_empty_iff.mpr fun z hz m => h ⟨z,hz,m⟩

theorem Only.self {A : ML M} (s : ∀ z ∈ A, M.mcell z ∈ X) : Only (M:=M) X A A :=
  Finset.filter_true_of_mem s

theorem Only.sub {A : ML M} (h : Only (M:=M) X G A) (f : Y ⊆ X)
    (s : ∀ z ∈ A, M.mcell z ∈ Y) : Only (M:=M) Y G A := by
  unfold Only at h ⊢
  ext z
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨a,b⟩;rw [←h];exact Finset.mem_filter.mpr ⟨a,f b⟩
  intro a
  refine ⟨?_,s z a⟩
  rw [←h] at a
  exact (Finset.mem_filter.mp a).1

structure Domain (M : PM) where
  good : Finset M.Cell → M.Hist → ML M → Prop
  balanced : ML M → Prop
  empty : balanced ∅
  sub : ∀ {X Y ω G}, X ⊆ Y → good Y ω G → good X ω G

/-- The events in the replacement kernel have all charges absent or are paid at rate g.
A prior label may test the matched trials even if other labels are present far away. -/
structure Stable (D : Domain M) (g R : ℝ) : Prop where
  nT : M.nT g R = M.nT 0 R
  tests : ∀ {b Q ω G A}, TC M b R Q →
    D.good (M.B b (4*R)) ω G → Only (M:=M) (M.B b (4*R)) G A →
    (∀ z ∈ A, M.mcell z ∈ M.B b (R/20)) → D.balanced A →
    M.net Q (M.ext Q ω G) = 0 ∧ (M.adm g Q (M.ext Q ω G) ↔ M.adm 0 Q (M.ext Q ω G))
  couple : ∀ {b Q ω G A}, TC M b R Q →
    D.good (M.B b (4*R)) ω G → ¬ M.has (M.B b (4*R)) G →
    (∀ z ∈ A, M.mcell z ∈ M.B b (R/20)) →
    Coupled (M.ker g Q A (M.ext Q ω G)) (M.ker 0 Q A (M.ext Q ω G))
      (M.ker 1 Q A (M.ext Q ω G)) g (fun x => D.good (M.B b (4*R)) x A)

#print axioms Only.sub
end FH.CY
