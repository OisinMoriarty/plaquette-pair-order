import FH.R22_Bump
import FH.R22_Nested
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R W : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K Z t s d r α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i : Ix} {x y z u v a b : Vec} {J f : Vec → Vec}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
    {τ : Type} {E : ℕ → Finset τ} {g : ℕ → τ → Box}
structure Guard (Q R : Box) (δ : ℝ) (a b : Vec) : Prop where
  pos : 0 < δ
  lo : dist (bottom Q R) a < δ
  hi : dist (top Q R) b < δ

theorem Guard.coordinate (h : dist x y ≤ δ) (o) : |x o-y o| ≤ δ := by
  have p := (dist_nonneg.trans h)
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg p] at h
  exact (Real.norm_eq_abs _).symm.trans_le (h o)

theorem Guard.sub (h : Guard Q R δ a b) (u : bump δ a b x ≠ 0) (e : dist y x ≤ δ) :
    y ∈ inner Q R := by
  refine mem_inner.mpr fun o => ?_
  have d := core h.pos u o
  constructor <;> linarith [abs_le.mp (coordinate e o),abs_le.mp (coordinate h.lo.le o),
    abs_le.mp (coordinate h.hi.le o),h.pos]

theorem Guard.support (h : Guard Q R δ a b) (o) (u : x ∉ inner Q R) :
    probe δ a b o x = 0 := by
  have z : bump δ a b x = 0 := by
    by_contra e
    exact u (h.sub e (by rw [dist_self];exact h.pos.le))
  rw [probe,z,zero_smul]

theorem Guard.edge (h : Guard Q R δ a b) (u : bump δ a b x ≠ 1)
    (e : dist y x ≤ δ) (m : ∀ o, bottom Q R o ≤ y o ∧ y o < top Q R o) :
    ∃ o, |x o-bottom Q R o| ≤ 5*δ ∨ |x o-top Q R o| ≤ 5*δ := by
  by_contra! z
  refine u (middle h.pos fun o => ?_)
  obtain ⟨z1,z2⟩ := z o
  rcases lt_abs.mp z1 with l|l <;> rcases lt_abs.mp z2 with t|t <;>
    constructor <;> linarith [abs_le.mp (coordinate e o),h.pos,m o,
      abs_le.mp (coordinate h.lo.le o),abs_le.mp (coordinate h.hi.le o)]

#print axioms Guard.edge
end FH.R22
