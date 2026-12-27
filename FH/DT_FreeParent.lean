/-
Open-parent geometry and zero-pin regularity. The auxiliary torus box is used only to index the integration and record the common dimensions.
-/
import FH.DT_FreeSurface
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


namespace Free
open Classical FH.BR FH.F4 FH.HX.Cu.KQ Partition Inspect Exam Temporal
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k l : ℕ} {Φ : FHG.MPot} {w v : Word} {lam : Record}
variable {L ℓ : List Ev} {b : V3_D} {π : List Timed} {u : ℕ → ℝ} {T : Finset ℕ}
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {z : State} {i : ι}
variable {C τ e q : ℝ}
variable {R : Box} {F : List Ev → ℝ}


structure Parent (m : ℕ) (Q : Box) : Prop where
  sites : Q.sites = (FHG.tbox m m).sites
  left : Q.t0 = 0
  right : Q.t1 = m
  vol : Q.vol = (m:ℝ)^3

theorem Parent.transfer (p : Parent m Q) (hm : 2 ≤ m)
    (d : Dv I B (FHG.tbox m m) S) : Dv I B Q S := by
  constructor
  · rw [p.sites,p.left,p.right,← tlen hm]
    exact d.sub
  · rw [p.sites,p.left,p.right,← tlen hm]
    exact d.cov
  · exact d.dis
  · rw [d.vol,p.vol,box_volume hm]
  · exact d.cnt

def openRaw (P : Params) (Φ : FHG.MPot) (Q : Box) (lam : Record) (ℓ : List Ev) :=
  wL P 0 0 (FHG.PhiOnM Φ Q .open_ []) Q lam.wlo lam.whi lam.timed ℓ

theorem regular_moves (p : Parent m Q) (a : openRaw P Φ Q lam ℓ ≠ 0) :
    ∀ y ∈ ℓ, Mv m y.2 := by
  have v : ∀ y ∈ ℓ, y.2.ok Q.sites := by
    by_contra n
    apply a
    unfold openRaw wL
    dsimp only
    rw [if_neg (fun t => n t.1)]
  intro y hy
  have k := v y hy
  rw [p.sites] at k
  rcases y with ⟨t,x⟩
  cases x with
  | move x o a b c d => exact ⟨x,o,a,b,c,d,rfl,k.1,k.2.2⟩
  | pin x u v =>
    have j : (ℓ.map (ampL P 0 0)).prod = 0 := by
      apply List.prod_eq_zero
      exact List.mem_map.2 ⟨_,hy,by simp [ampL,amplitude]⟩
    exact False.elim (a (by simp [openRaw,wL,j]))

def Counted (I : Finset ι) (B : ι → Box) (lam : Record) (u : ℕ → ℝ) (l : ℕ)
    (F : List Ev → ℝ) : Prop :=
  ∀ ℓ, ∃ K : ι → Finset ℕ, F ℓ ≤ credit I B K ∧ ∀ i ∈ I,
    K i ⊆ ticks (B i) u l ∧ (K i = ∅ ∨ quiet lam (B i)) ∧
    ∀ j ∈ K i, Squares.frozen (B i).sites (wordAt lam.wlo (order lam.timed ℓ) (u j))

def localMix (P : Params) (Φ : FHG.MPot) (τ : ℝ) (lam : Record) (B : ι → Box)
    (u : ℕ → ℝ) (l : ℕ) : Loc ι :=
  fun L i => offers P Φ τ (B i) (boundary lam (B i) L) u l

end Free
end FH.DT
#print axioms FH.DT.Free.regular_moves

