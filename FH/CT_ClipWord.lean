import FH.CT_Clip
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


lemma clip_back (A : Tile d J L) (B : Tile e K L) (η : Hs d) (y : Pl e) (t : ℝ) :
    B.SendsAt A (A.clip B η) η y t := by
  intro a _ m
  obtain ⟨z,hz,p⟩ := List.mem_map.1 ((clipped _ _ _).mem_iff.1 m)
  have v := taken.1 hz
  have s : a = A.act B z.2 := (congrArg Prod.snd p).symm
  exact ⟨s ▸ v.2.2.2.fwd B,by rw [← p,tick_back B v.2.2.2]; exact v.1⟩

lemma clip_send (B : Tile e K L) (h : Can J η) (hx : A.Focus x)
    (ht : A.start < t) (ht' : t ≤ A.finish) : A.SendsAt B η (A.clip B η) x t := by
  intro a y m
  have g := hx.safe (good h m).2.2 y
  exact ⟨g,(clipped _ _ _).mem_iff.2 (List.mem_map_of_mem (taken.2 ⟨m,ht,ht',g⟩))⟩

lemma clip_start (B : Tile e K L) (η : Hs d) (hx : A.Focus x) :
    vl (A.clip B η) (A.s.xy B.s x) B.start = vl η x A.start := by
  have no : ∀ i, (A.clip B η).2 i ≤ B.start → ¬ R6.At (A.clip B η) (A.s.xy B.s x) i := by
    intro i p _
    have m := (clipped A B η).mem_iff.1 (mem_acs.2 ⟨i,rfl⟩)
    obtain ⟨z,hz,eq⟩ := List.mem_map.1 m
    have v := (clip_time B hz).1
    rw [eq] at v
    exact v.not_ge p
  rw [vl_none no]
  change vl η (B.s.xy A.s (A.s.xy B.s x)) A.start = _
  rw [xy_back B hx.site]

lemma clip_word (B : Tile e K L) (h : Can J η) (hx : A.Focus x) (ht : A.t.Band t) :
    vl η x t = vl (A.clip B η) (A.s.xy B.s x) (t+A.t.off B.t) := by
  apply stamp_vl h (clip_can A B h) (point_in ht).1.le
  · rw [(A.delta B).1,clip_start B _ hx]
  intro s p q
  exact stamp_eq (clip_send B h hx p (q.trans (point_in ht).2)) (clip_back _ _ _ _ _) hx.site

end Tile
#print axioms Tile.clip_word
end FH.CT
