/-
Two histories obtained by replacing the interior actions of locally related
exteriors by matching interior lists. The data are symmetric in the two tori.
-/
import FH.CT_Install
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

/-- `γ` is `ω` outside the cube and `I` inside -/
structure Glue (J : ℕ) (Q : Box) (ω : Hs d) (I : List (ℝ × Ac d)) (γ : Hs d) : Prop where
  can : Can J ω
  form : ∃ E : List (ℝ × Ac d), E.Nodup ∧ (∀ a, a ∈ E ↔ a ∈ acs ω ∧ ¬ inA Q J a) ∧
    γ = mkH ω.1.2.1 (skt (E ++ I))
  ins : ∀ a ∈ I, inA Q J a ∧ 0 < a.1 ∧ a.1 < J

lemma Glue.mem (h : Glue J Q ω I γ) {a} : a ∈ acs γ ↔ (a ∈ acs ω ∧ ¬ inA Q J a) ∨ a ∈ I := by
  obtain ⟨E,_,hE,rfl⟩ := h.form
  rw [acs_mkH',(skt_pm _).mem_iff,List.mem_append,hE]

lemma Glue.word (h : Glue J Q ω I γ) : γ.1.2.1 = ω.1.2.1 := by
  obtain ⟨E,_,hE,rfl⟩ := h.form; rfl

/-- the constraints of the interior path when the cube is away from the seam -/
structure Fits (J : ℕ) (Q : Box) (ω γ : Hs d) : Prop where
  cons : Cons γ fun x t => inS Q x ∧ inT Q J t
  lo : ∀ x, inS Q x → vl γ x Q.t0 = vl ω x Q.t0
  hi : ∀ x, inS Q x → vm γ x Q.t1 = vm ω x Q.t1

structure Match (A : Tile d J L) (B : Tile e K L) (Q Q' : Box) (X : Finset (RC d J))
    (ω : Hs d) (ω' : Hs e) (I : List (ℝ × Ac d)) (I' : List (ℝ × Ac e)) (γ : Hs d) (γ' : Hs e) : Prop where
  cr : A.CR B Q Q'
  sub : cls' Q ⊆ X
  rel : A.Rel B X ω ω'
  gl : Glue J Q ω I γ
  gl' : Glue K Q' ω' I' γ'
  perm : I'.Perm (I.map (A.tick B))

namespace Match
variable (h : A.Match B Q Q' X ω ω' I I' γ γ')
include h

lemma safe {a} (m : a ∈ I) : A.Safe a.2 := h.cr.1.safe (h.gl.ins a m).1

lemma symm : B.Match A Q' Q (X.image (A.gate B).phi) ω' ω I' I γ' γ where
  cr := h.cr.symm
  sub := by rw [h.cr.cell.2]; exact Finset.image_subset_image h.sub
  rel := h.rel.symm
  gl := h.gl'
  gl' := h.gl
  perm := by
    refine List.Perm.trans (List.Perm.of_eq ?_) (h.perm.symm.map (B.tick A))
    rw [List.map_map]
    exact ((List.map_congr_left fun a m => tick_back B (h.safe m)).trans (List.map_id _)).symm

/-- actions at an observed point -/
lemma send {x : Pl d} {t : ℝ} (p : 0 < t) (q : t < J) (m : cellR (x,t) ∈ X) :
    A.SendsAt B γ γ' x t := by
  intro a y ha
  rcases h.gl.mem.1 ha with ⟨u,v⟩|u
  · obtain ⟨s,r⟩ := (h.rel.fwd x t p q m).2 a y u
    refine ⟨s,h.gl'.mem.2 (.inl ⟨r,fun w => v ?_⟩)⟩
    rw [h.cr.2.2] at w
    exact (h.cr.1.inner_act B (a:=(t,a)) s ⟨p,q⟩ (good h.gl'.can r |>.imp id And.left)).1 w
  · exact ⟨h.safe u,h.gl'.mem.2 (.inr (h.perm.mem_iff.2 (List.mem_map_of_mem u)))⟩

lemma stamps {x : Pl d} {t : ℝ} (p : 0 < t) (q : t < J) (m : cellR (x,t) ∈ X) (l : Letter) :
    Stamp γ x t l ↔ Stamp γ' (A.s.xy B.s x) (t+A.t.off B.t) l := by
  have c := cell p q (h.rel.sub m)
  have u := c.2
  have v := point_dom (A:=B) (u.slide B.t)
  have w := Finset.mem_image_of_mem (A.gate B).phi m
  rw [point_map B _ u] at w
  exact stamp_eq (h.send p q m) (h.symm.send v.1 v.2 w) c.1.site l

lemma inside {x : Pl d} (hx : inS Q x) {t : ℝ} (g : Q.t0 ≤ t ∧ t ≤ Q.t1) : cellR (x,t) ∈ X :=
  h.sub (h.cr.1.cell_in hx g)

omit h in
lemma _root_.FH.CT.Tile.Glue.start (i : A.Inner Q) (h : Glue J Q ω I γ) (c : Can J γ) (x : Pl d) :
    vl γ x Q.t0 = vl ω x Q.t0 := by
  refine (seg_z c h.can i.ends.1.le (fun s p q a _ => ?_) (congrFun h.word x)).1
  have hs : s < J := q.trans_lt (i.ends.2.1.trans i.ends.2.2)
  have n : ¬ inA Q J (s,a) := fun w => ((i.in_time' ⟨p,hs⟩).1 w.1).1.not_ge q
  rw [h.mem]
  exact ⟨fun m => m.elim And.left fun m => absurd (h.ins _ m).1 n,fun m => .inl ⟨m,n⟩⟩

lemma outer_low {x : Pl d} (hx : inS Q x) {t : ℝ} (g : Q.t0 ≤ t ∧ t ≤ Q.t1) :
    vl ω x t = vl ω' (A.s.xy B.s x) (t+A.t.off B.t) := by
  have m := h.cr.1.time_dom g
  exact h.rel.word m.1 m.2 (h.inside hx g)

lemma outer_top {x : Pl d} (hx : inS Q x) :
    vm ω x Q.t1 = vm ω' (A.s.xy B.s x) (Q.t1+A.t.off B.t) :=
  vm_transfer h.cr.1.ends.2.1 fun _ p q => h.outer_low hx ⟨p.le,q.le⟩

variable (c : Can J γ) (c' : Can K γ')
include c c'

lemma low {x : Pl d} (hx : inS Q x) {t : ℝ} (g : Q.t0 ≤ t ∧ t ≤ Q.t1) :
    vl γ x t = vl γ' (A.s.xy B.s x) (t+A.t.off B.t) := by
  have i := h.cr.1
  refine stamp_vl c c' g.1 ?_ fun s p q l => ?_
  · rw [h.gl.start i c,h.outer_low hx ⟨le_rfl,i.ends.2.1.le⟩]
    have r := h.gl'.start h.symm.cr.1 c' (A.s.xy B.s x)
    rw [h.cr.2.2,(i.starts B).1] at r
    exact r.symm
  · have r : Q.t0 ≤ s ∧ s ≤ Q.t1 := ⟨p.le,q.trans g.2⟩
    have m := i.time_dom r
    exact h.stamps m.1 m.2 (h.inside hx r) l

lemma top {x : Pl d} (hx : inS Q x) {t : ℝ} (g : Q.t0 < t ∧ t ≤ Q.t1) :
    vm γ x t = vm γ' (A.s.xy B.s x) (t+A.t.off B.t) :=
  vm_transfer g.1 fun _ p q => h.low c c' hx ⟨p.le,(q.trans_le g.2).le⟩

lemma fits (f : Fits J Q ω γ) : Fits K Q' ω' γ' := by
  have i := h.cr.1
  have i' := h.cr.symm.1
  have bx : ∀ {y : Pl e}, inS Q' y → inS Q (B.s.xy A.s y) ∧ A.s.xy B.s (B.s.xy A.s y) = y := by
    intro y hy
    have s := i'.base hy
    refine ⟨?_,xy_back A s⟩
    have := (i'.base_map A s).2 hy
    rwa [← h.cr.symm.2.2] at this
  have e₀ : Q'.t0 = Q.t0 + A.t.off B.t := by rw [h.cr.2.2]; exact (i.starts B).1
  have e₁ : Q'.t1 = Q.t1 + A.t.off B.t := by rw [h.cr.2.2]; exact (i.starts B).2
  constructor
  · intro j y p hp hy
    obtain ⟨hx,ex⟩ := bx hy.1
    set x := B.s.xy A.s y
    set t := γ'.2 j + (B.t.off A.t:ℝ)
    have et : t + (A.t.off B.t:ℝ) = γ'.2 j := t_back B A _
    have dm := c'.tm j
    have tt := (i'.in_time' dm).1 hy.2
    have g : Q.t0 < t ∧ t < Q.t1 := by
      rw [e₀,e₁,← et] at tt
      constructor <;> linarith [tt.1,tt.2]
    have m := i.time_dom ⟨g.1.le,g.2.le⟩
    have aj : (γ'.2 j,γ'.1.2.2 j) ∈ acs γ' := mem_acs.2 ⟨j,rfl⟩
    have ay : At (γ'.1.2.2 j) y := at_iff.2 (by rw [hp]; rfl)
    have w := Finset.mem_image_of_mem (A.gate B).phi (h.inside hx ⟨g.1.le,g.2.le⟩)
    rw [point_map B _ (cell m.1 m.2 (h.rel.sub (h.inside hx ⟨g.1.le,g.2.le⟩))).2,et,ex] at w
    obtain ⟨s,r⟩ := h.symm.send dm.1 dm.2 w _ ay aj
    obtain ⟨k,k₁,k₂⟩ := at_acs.1 r
    have q := f.cons k x p (by rw [k₂,s.tu_map A (i'.base hy.1),hp])
      (by rw [k₁]; exact ⟨hx,(i.in_time' m).2 g⟩)
    rw [k₁] at q
    rw [← q]
    have := h.top c c' hx (t:=t) ⟨g.1,g.2.le⟩
    rw [et,ex] at this
    exact this.symm
  · intro y hy
    obtain ⟨hx,ex⟩ := bx hy
    have := h.low c c' hx ⟨le_rfl,i.ends.2.1.le⟩
    rw [ex,← e₀] at this
    rw [← this,f.lo _ hx,h.outer_low hx ⟨le_rfl,i.ends.2.1.le⟩,ex,e₀]
  · intro y hy
    obtain ⟨hx,ex⟩ := bx hy
    have := h.top c c' hx ⟨i.ends.2.1,le_rfl⟩
    rw [ex,← e₁] at this
    rw [← this,f.hi _ hx,h.outer_top hx,ex,e₁]

end Match
end Tile
#print axioms Tile.Match.fits
end FH.CT
