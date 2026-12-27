import FH.CT_Clocks
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.PB FH.R6
variable {L : ℕ}
namespace Tile
variable {A : Tile d J L} {B : Tile e K L}

variable {η : Hs d} {η' : Hs e} {x : Pl d} {y : Pl e} {b t k : ℝ}


def Stamp (η : Hs d) (x : Pl d) (s : ℝ) (l : Letter) : Prop :=
  ∃ i, η.2 i = s ∧ R6.At η x i ∧ outL η x i = l

lemma Stamp.act_iff {s : ℝ} {l : Letter} :
    Stamp η x s l ↔
    ∃ a, (s,a) ∈ acs η ∧ At a x ∧ ((tu a x).getD (.e,.e)).2 = l := by
  constructor
  · rintro ⟨i,rfl,g,rfl⟩
    exact ⟨_,at_acs.2 ⟨i,rfl,rfl⟩,at_iff.2 g,rfl⟩
  · rintro ⟨a,h,g,l⟩
    obtain ⟨i,rfl,rfl⟩ := at_acs.1 h
    exact ⟨i,rfl,at_iff.1 g,l⟩

lemma vl_after (hb : b ≤ t) (h : ∀ i, b < η.2 i → η.2 i ≤ t → ¬ R6.At η x i) :
    vl η x t = vl η x b := by
  have m : (Finset.univ.filter fun i => η.2 i ≤ t ∧ (tu (η.1.2.2 i) x).isSome = true) =
      (Finset.univ.filter fun i => η.2 i ≤ b ∧ (tu (η.1.2.2 i) x).isSome = true) := by
    exact Finset.filter_congr fun i _ =>
      ⟨fun v => ⟨le_of_not_gt fun g => h i g v.1 v.2,v.2⟩,fun v => ⟨v.1.trans hb,v.2⟩⟩
  unfold vl; rw [m]

lemma stamp_end (h : ∀ s, b < s → s ≤ t → ∀ l, Stamp η x s l → False)
    (hb : b ≤ t) : vl η x t = vl η x b :=
  vl_after hb fun i p q r => h _ p q _ ⟨i,rfl,r,rfl⟩

end Tile
#print axioms Tile.vl_after
end FH.CT
