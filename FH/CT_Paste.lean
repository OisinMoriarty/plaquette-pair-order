/-
Validity, the relation on the whole observed set, and the interior weight pass
from a pasted history to its counterpart on the other torus.
-/
import FH.CT_Match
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
variable {Q Q' : Box} {X : Finset (RC d J)} {ω γ : Hs d} {ω' γ' : Hs e}
  {I : List (ℝ × Ac d)} {I' : List (ℝ × Ac e)}

lemma Inner.len_lt (i : A.Inner Q) : Q.len < J := by
  have := i.ends; unfold Box.t1 at this; linarith [this.1,this.2.2]

namespace Match
variable (h : A.Match B Q Q' X ω ω' I I' γ γ')
include h

lemma can (c : Can J γ) : Can K γ' := by
  have i := h.cr.1
  have i' := h.cr.symm.1
  obtain ⟨E,nE,hE,eq⟩ := h.gl.form
  obtain ⟨E',nE',hE',eq'⟩ := h.gl'.form
  have nI : I.Nodup := by
    have n := unique c
    rw [eq,acs_mkH',(skt_pm _).nodup_iff] at n
    exact (List.nodup_append.1 n).2.1
  have nI' : I'.Nodup := h.perm.nodup_iff.2 (tick_inj (fun _ m => h.safe m) nI)
  have cross : ∀ a ∈ E', ∀ b ∈ I', Apart a b := by
    intro a ha b hb t u hu v hv uv
    have ha' := (hE' a).1 ha
    have ib := (h.gl'.ins b hb)
    have m : cellR (v.1,b.1) ∈ X.image (A.gate B).phi := by
      have := (i'.in_time' ib.2).1 ib.1.1
      exact h.symm.inside (ib.1.2 v hv) ⟨this.1.le,this.2.le⟩
    have aγ : (b.1,a.2) ∈ acs γ' := h.gl'.mem.2 (.inl (by rw [← t]; exact ha'))
    obtain ⟨s,r⟩ := h.symm.send ib.2.1 ib.2.2 m a.2 ⟨u,hu,uv⟩ aγ
    have bγ : B.tick A b ∈ acs γ := h.gl.mem.2 (.inr (h.symm.perm.mem_iff.2 (List.mem_map_of_mem hb)))
    have ne : B.tick A (b.1,a.2) ≠ B.tick A b := by
      intro q
      have q := no_collision B A (a:=(b.1,a.2)) s (h.symm.safe hb) q
      refine ha'.2 ?_
      have : a = b := by rw [← q,← t]
      rw [this]; exact ib.1
    have ap := (distinct c r bγ ne).fwd A B (s.fwd A) ((h.symm.safe hb).fwd A)
    rw [tick_back A (x:=(b.1,a.2)) s,tick_back A (h.symm.safe hb)] at ap
    exact ap rfl u hu v hv uv
  rw [eq']
  refine can_mk ?_ ?_ ?_ ?_
  · refine List.nodup_append.2 ⟨nE',nI',?_⟩
    rintro a ha b hb rfl
    exact ((hE' a).1 ha).2 (h.gl'.ins a hb).1
  · intro a ha
    rcases List.mem_append.1 ha with m|m
    · have := good h.gl'.can ((hE' a).1 m).1; exact ⟨this.1,this.2.1⟩
    · exact (h.gl'.ins a m).2
  · intro a ha
    rcases List.mem_append.1 ha with m|m
    · exact (good h.gl'.can ((hE' a).1 m).1).2.2
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.1 (h.perm.mem_iff.1 m)
      exact act_gd A B (good c (h.gl.mem.2 (.inr hb))).2.2
  · intro a ha b hb ne
    rcases List.mem_append.1 ha with m|m <;> rcases List.mem_append.1 hb with n|n
    · exact distinct h.gl'.can ((hE' a).1 m).1 ((hE' b).1 n).1 ne
    · exact cross a m b n
    · exact (cross b n a m).symm
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.1 (h.perm.mem_iff.1 m)
      obtain ⟨y,hy,rfl⟩ := List.mem_map.1 (h.perm.mem_iff.1 n)
      exact (distinct c (h.gl.mem.2 (.inr hx)) (h.gl.mem.2 (.inr hy)) (fun q => ne (by rw [q]))).fwd
        A B (h.safe hx) (h.safe hy)

omit h in
lemma _root_.FH.CT.Tile.Glue.outside (i : A.Inner Q) (h : Glue J Q ω I γ) (c : Can J γ)
    (f : Fits J Q ω γ) {x : Pl d} {t : ℝ} (p : 0 < t) (q : t < J) (o : ¬ (inS Q x ∧ inT Q J t)) :
    vl γ x t = vl ω x t := by
  have s : SameE Q J ω γ := by
    refine ⟨fun a n => ?_,fun x _ => (congrFun h.word x).symm,fun x hx => ?_⟩
    · rw [h.mem]
      exact ⟨fun m => .inl ⟨m,n⟩,fun m => m.elim And.left fun m => absurd (h.ins a m).1 n⟩
    · rw [i.md_stop,f.hi x hx]
  exact (ext_vl i.len_lt h.can c s p.le ((Exp_iff Q i.len_lt x p q).1 o)).1.symm

variable (c : Can J γ) (f : Fits J Q ω γ)
include c f

lemma read : A.Read B X γ γ' := by
  have i := h.cr.1
  have i' := h.cr.symm.1
  have c' := h.can c
  have f' := h.fits c c' f
  intro x t p q m
  refine ⟨?_,h.send p q m⟩
  have w := cell p q (h.rel.sub m)
  have p' := point_dom (A:=B) (w.2.slide B.t)
  by_cases o : inS Q x ∧ inT Q J t
  · have := (i.in_time' ⟨p,q⟩).1 o.2
    exact h.low c c' o.1 ⟨this.1.le,this.2.le⟩
  · have o' : ¬ (inS Q' (A.s.xy B.s x) ∧ inT Q' K (t+A.t.off B.t)) := by
      rw [h.cr.2.2,i.base_map B w.1.site,i.time_map B ⟨p,q⟩ p']; exact o
    rw [h.gl.outside i c f p q o,h.gl'.outside i' c' f' p'.1 p'.2 o']
    exact h.rel.word p q m

lemma relate : A.Rel B X γ γ' :=
  ⟨h.rel.sub,h.read c f,h.symm.read (h.can c) (h.fits c (h.can c) f)⟩

end Match
end Tile
#print axioms Tile.Match.can
#print axioms Tile.Match.relate
end FH.CT
