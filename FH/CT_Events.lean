import FH.CT_Gate
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.AR FH.PB FH.R6

namespace Gate

variable {b : SBas D} {ε : ℝ} {hor : Bool}
    {P : Params} {κ g : ℝ}
local notation "Y₁" => Ysy b ε hor d
local notation "Y₂" => Ysy b ε hor e

variable {a : Gate d J e K} {ω : (Ysy b ε hor d).Ω} {Z : Finset (Sl d × Fin J)}


lemma nonempty {s : FHG.Shape} (D : Local) (l : Lt s) : (l.X D).Nonempty := by
  have e : ∀ p : At s, (XA s p).Nonempty := fun _ => Finset.insert_nonempty _ _
  rcases l with p|p|b|p|p|p|p|p <;> simp only [Lt.X]
  · exact e p
  · exact (e p.1).mono Finset.subset_union_left
  · exact Finset.insert_nonempty _ _
  · exact Finset.insert_nonempty _ _
  · exact Finset.insert_nonempty _ _
  · exact Finset.singleton_nonempty _
  · by_contra h
    have g := Route.ser1_in.1 (Finset.subset_of_eq (Finset.not_nonempty_iff_eq_empty.mp h))
    exact (e p.1).ne_empty (Finset.subset_empty.1 g.1)
  · by_contra h
    have g := Route.ser2_in.1 (Finset.subset_of_eq (Finset.not_nonempty_iff_eq_empty.mp h))
    exact (e p.1.1).ne_empty (Finset.subset_empty.1 g.1.1)

lemma cut_fin {u : ℝ} (h : 0 ≤ u) (j : u < J) :
    ((tj J ⌊u⌋).val : ℤ) = ⌊u⌋ := by
  have lo := Int.floor_nonneg.mpr h
  have hi : ⌊u⌋ < J := Int.floor_lt.2 (by exact_mod_cast j)
  change (((⌊u⌋ % J).toNat) : ℤ) = _
  rw [Int.emod_eq_of_lt lo hi,Int.toNat_of_nonneg lo]

lemma cut_slab {u : ℝ} (h : 0 ≤ u) (j : u < J) :
    u ∈ slabS 1 (tj J ⌊u⌋).val := by
  have e : ((tj J ⌊u⌋).val : ℝ) = (⌊u⌋ : ℝ) := by exact_mod_cast cut_fin h j
  simp only [slabS,Set.mem_Ico,mul_one,e]
  exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

lemma cut_back {u : ℝ} {j : Fin J} (h : u ∈ slabS 1 j) : tj J ⌊u⌋ = j := by
  simp only [slabS,Set.mem_Ico,mul_one] at h
  have g : ⌊u⌋ = (j.val : ℤ) := Int.floor_eq_iff.2 (by push_cast; exact h)
  refine Fin.ext (Int.ofNat_inj.1 ?_)
  rw [cut_fin (by linarith [show (0:ℝ) ≤ j.val by positivity]) (by
    have hj : (j.val:ℝ) + 1 ≤ J := by exact_mod_cast j.isLt
    linarith),g]

lemma footprint {j : Fin J} {x : Sl d} :
    (x,j) ∈ foot 1 J ω ↔
      (∃ i : Fin ω.1.1, x ∈ (Y₁).X (ω.1.2.1 i).1 ∧ ω.2 i ∈ slabS 1 j) ∨
      ∃ u ∈ slabS 1 j, stt ω u x ≠ none := by
  classical
  constructor
  · intro h
    rcases (Finset.mem_filter.1 h).2 with g|g
    · exact .inl g
    · exact .inr (nonempty_of_measure_ne_zero g.ne')
  · rintro (g|⟨u,hu,hx⟩)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,.inl g⟩
    · rw [← cut_back hu]
      simp only [slabS,Set.mem_Ico,mul_one] at hu
      have hj : (j.val:ℝ) + 1 ≤ J := by exact_mod_cast j.isLt
      exact foot_of b ε hor (by linarith [show (0:ℝ) ≤ j.val by positivity]) (by linarith) hx
end Gate

#print axioms Gate.footprint
end FH.CT
