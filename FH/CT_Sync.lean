import FH.CT_Read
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


def SendsAt (A : Tile d J L) (B : Tile e K L) (η : Hs d) (η' : Hs e)
    (x : Pl d) (t : ℝ) : Prop :=
  ∀ a : Ac d, At a x → (t,a) ∈ acs η → A.Safe a ∧ A.tick B (t,a) ∈ acs η'

lemma SendsAt.push (h : A.SendsAt B η η' x t) {l : Letter} (p : Stamp η x t l) :
    Stamp η' (A.s.xy B.s x) (t+A.t.off B.t) l := by
  obtain ⟨a,ha,hy,w⟩ := Stamp.act_iff.1 p
  obtain ⟨g,r⟩ := h _ hy ha
  exact Stamp.act_iff.2 ⟨_,r,g.touched B hy,by rw [g.tu_map B (hy.site g),w]⟩

lemma t_back (A : Tile d J L) (B : Tile e K L) (s : ℝ) :
    s + A.t.off B.t + B.t.off A.t = s := by
  rw [Axis.off_neg A.t B.t,Int.cast_neg,add_neg_cancel_right]

lemma stamp_eq (h : A.SendsAt B η η' x t)
    (g : B.SendsAt A η' η (A.s.xy B.s x) (t+A.t.off B.t))
    (m : x ∈ A.s.sites) (l : Letter) : Stamp η x t l ↔ Stamp η' (A.s.xy B.s x) (t+A.t.off B.t) l :=
  ⟨h.push,fun p => by
    have u := g.push p
    rwa [xy_back B m,t_back] at u⟩

lemma Rel.on_cell (h : A.Rel B X η η') (p : 0 < t) (q : t < J) (m : cellR (x,t) ∈ X) :
    A.SendsAt B η η' x t ∧ B.SendsAt A η' η (A.s.xy B.s x) (t+A.t.off B.t) := by
  have u := (cell p q (h.sub m)).2
  have v := point_dom (A:=B) (u.slide B.t)
  have w := Finset.mem_image_of_mem (A.gate B).phi m
  rw [point_map B _ u] at w
  exact ⟨(h.fwd x t p q m).2,(h.rev _ _ v.1 v.2 w).2⟩

lemma Rel.word (h : A.Rel B X η η') (p : 0 < t) (q : t < J) (m : cellR (x,t) ∈ X) :
    vl η x t = vl η' (A.s.xy B.s x) (t+A.t.off B.t) :=
  (h.fwd x t p q m).1

end Tile
#print axioms Tile.Rel.on_cell
end FH.CT
