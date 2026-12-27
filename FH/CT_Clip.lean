import FH.CT_Clean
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

variable {X Y : Finset (RC d J)} {η : Hs d} {η' : Hs e}
    {x : Pl d} {t : ℝ} {a : Ac d}


open Classical in
def take (A : Tile d J L) (η : Hs d) : List (ℝ × Ac d) :=
  (acs η).filter fun a => decide (A.start < a.1 ∧ a.1 ≤ A.finish ∧ A.Safe a.2)

def clip (A : Tile d J L) (B : Tile e K L) (η : Hs d) : Hs e :=
  mkH (fun x => vl η (B.s.xy A.s x) A.start) (skt ((A.take η).map (A.tick B)))

lemma taken {z : ℝ × Ac d} :
    z ∈ A.take η ↔ z ∈ acs η ∧ A.start < z.1 ∧ z.1 ≤ A.finish ∧ A.Safe z.2 := by
  simp [take]

lemma clipped (A : Tile d J L) (B : Tile e K L) (η : Hs d) :
    (acs (A.clip B η)).Perm ((A.take η).map (A.tick B)) := by
  rw [clip,acs_mkH']; exact skt_pm _

lemma clip_time (B : Tile e K L) {z : ℝ × Ac d} (m : z ∈ A.take η) :
    B.start < (A.tick B z).1 ∧ (A.tick B z).1 ≤ B.finish := by
  rw [← (A.delta B).1,← (A.delta B).2]
  exact ⟨add_lt_add_right (taken.1 m).2.1 _,add_le_add_right (taken.1 m).2.2.1 _⟩

lemma clip_can (A : Tile d J L) (B : Tile e K L) (h : Can J η) :
    Can K (A.clip B η) := by
  refine can_mk ?_ ?_ ?_ ?_
  · apply List.Nodup.map_on _ (List.Nodup.filter _ (unique h))
    exact fun _ u _ v => no_collision A B (taken.1 u).2.2.2 (taken.1 v).2.2.2
  · intro z m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 m
    have v := clip_time B hx
    exact ⟨B.endpts.1.trans v.1,v.2.trans_lt B.endpts.2.2⟩
  · intro z m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 m
    exact act_gd A B (good h (taken.1 hx).1).2.2
  · intro z mz w mw ne
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 mz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.1 mw
    have i := taken.1 hx; have j := taken.1 hy
    exact (distinct h i.1 j.1 (fun e => ne (congrArg _ e))).fwd A B i.2.2.2 j.2.2.2

end Tile
#print axioms Tile.clip_can
end FH.CT
