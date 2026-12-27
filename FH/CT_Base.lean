/-
A cube inside the tile: no seam, literal end times, and transport of its
base, its open time interval and its interior actions.
-/
import FH.CT_ClipWord
import FH.CT_GlueEmb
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
variable {Q : Box}

lemma unit_self (i : Fin d) : Unit i (i.val:ℝ) := ⟨le_rfl,by linarith⟩

lemma unit_dom {i : Fin d} {x : ℝ} (h : Unit i x) : 0 ≤ x ∧ x ≤ d := by
  have bd : (i.val:ℝ)+1 ≤ d := by exact_mod_cast i.isLt
  exact ⟨le_trans (Nat.cast_nonneg _) h.1,h.2.trans bd⟩

namespace Inner
variable (h : A.Inner Q)
include h

lemma ends : 0 < Q.t0 ∧ Q.t0 < Q.t1 ∧ Q.t1 < J := by
  have s := h.t.sides
  have := Q.hlen
  unfold center at s; dsimp only at s
  unfold Box.t1
  refine ⟨?_,?_,?_⟩ <;> linarith [s.1,s.2]

lemma in_time {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ J) :
    inT Q J t ↔ Q.t0 < t ∧ t < Q.t1 := by
  refine (h.t.within ⟨h₀,h₁⟩).trans ?_
  unfold center Box.t1; dsimp only
  rw [abs_lt]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

lemma no_seam (x : Pl d) : ¬ seam Q J x := by
  rintro ⟨_,q⟩
  have := (h.in_time le_rfl (Nat.cast_nonneg _)).1 q
  linarith [h.ends.1]

lemma md_start : md J Q.t0 = Q.t0 := by
  have p : (0:ℝ) < J := by exact_mod_cast NeZero.pos J
  have a := h.ends
  have : Int.fract (Q.t0/J) = Q.t0/J := Int.fract_eq_self.2
    ⟨div_nonneg a.1.le p.le,(div_lt_one p).2 (a.2.1.trans a.2.2)⟩
  rw [md,this,mul_div_cancel₀ _ p.ne']

lemma md_stop : mdR J Q.t1 = Q.t1 := by
  have p : (0:ℝ) < J := by exact_mod_cast NeZero.pos J
  have a := h.ends
  have q : md J Q.t1 = Q.t1 := by
    have : Int.fract (Q.t1/J) = Q.t1/J := Int.fract_eq_self.2
      ⟨div_nonneg (a.1.trans a.2.1).le p.le,(div_lt_one p).2 a.2.2⟩
    rw [md,this,mul_div_cancel₀ _ p.ne']
  rw [mdR_eq (by rw [q]; exact (a.1.trans a.2.1).ne'),q]

lemma base {x : Pl d} (hx : inS Q x) : x ∈ A.s.sites :=
  Axis.site.2 ⟨h.x.pad (unit_self _) (by have := hx.1; unfold center; dsimp only; linarith),
    h.y.pad (unit_self _) (by have := hx.2; unfold center; dsimp only; linarith)⟩

lemma base_iff {x : Pl d} : inS Q x ↔
    |(x.1.val:ℝ)-(center Q).1| < Q.L1/2 ∧ |(x.2.val:ℝ)-(center Q).2.1| < Q.L2/2 :=
  and_congr (h.x.within (unit_dom (unit_self _))) (h.y.within (unit_dom (unit_self _)))

lemma base_map (B : Tile e K L) {x : Pl d} (hx : x ∈ A.s.sites) :
    inS (A.box B Q) (A.s.xy B.s x) ↔ inS Q x := by
  have s := Axis.site.1 hx
  rw [(h.shifted B).base_iff,h.base_iff,center_box]
  have e₁ : (((A.s.xy B.s x).1.val):ℝ) = x.1.val + (A.s.off B.s:ℝ) := xy_eq B.s s.1
  have e₂ : (((A.s.xy B.s x).2.val):ℝ) = x.2.val + (A.s.off B.s:ℝ) := xy_eq B.s s.2
  simp only [e₁,e₂,trans,add_sub_add_right_eq_sub]
  rfl

lemma starts (B : Tile e K L) : (A.box B Q).t0 = Q.t0 + A.t.off B.t ∧
    (A.box B Q).t1 = Q.t1 + A.t.off B.t := by
  refine ⟨rfl,?_⟩
  change Q.t0 + (A.t.off B.t:ℝ) + Q.len = Q.t0 + Q.len + _
  ring

lemma time_dom {t : ℝ} (g : Q.t0 ≤ t ∧ t ≤ Q.t1) : 0 < t ∧ t < J :=
  ⟨h.ends.1.trans_le g.1,g.2.trans_lt h.ends.2.2⟩

lemma in_time' {t : ℝ} (g : 0 < t ∧ t < J) : inT Q J t ↔ Q.t0 < t ∧ t < Q.t1 :=
  h.in_time g.1.le g.2.le

lemma time_map (B : Tile e K L) {t : ℝ} (g : 0 < t ∧ t < J)
    (q : 0 < t + (A.t.off B.t:ℝ) ∧ t + (A.t.off B.t:ℝ) < K) :
    inT (A.box B Q) K (t + A.t.off B.t) ↔ inT Q J t := by
  rw [h.in_time' g,(h.shifted B).in_time' q,(h.starts B).1,(h.starts B).2]
  exact and_congr (add_lt_add_iff_right _) (add_lt_add_iff_right _)

lemma slide_dom (B : Tile e K L) {t : ℝ} (g : Q.t0 ≤ t ∧ t ≤ Q.t1) :
    0 < t + (A.t.off B.t:ℝ) ∧ t + (A.t.off B.t:ℝ) < K := by
  refine (h.shifted B).time_dom ?_
  rw [(h.starts B).1,(h.starts B).2]
  exact ⟨by linarith [g.1],by linarith [g.2]⟩

lemma safe {a : ℝ × Ac d} (g : inA Q J a) : A.Safe a.2 := fun u hu => h.base (g.2 u hu)

lemma inner_units (B : Tile e K L) {a : Ac d} (s : A.Safe a) :
    (∀ u ∈ uo (A.act B a), inS (A.box B Q) u.1) ↔ ∀ u ∈ uo a, inS Q u.1 := by
  rw [s.units B,List.forall_mem_map]
  exact forall_congr' fun u => forall_congr' fun hu => h.base_map B (s u hu)

lemma inner_act (B : Tile e K L) {a : ℝ × Ac d} (s : A.Safe a.2) (g : 0 < a.1 ∧ a.1 < J)
    (q : 0 < (A.tick B a).1 ∧ (A.tick B a).1 < K) :
    inA (A.box B Q) K (A.tick B a) ↔ inA Q J a :=
  and_congr (h.time_map B g q) (h.inner_units B s)

lemma inner_fwd (B : Tile e K L) {a : ℝ × Ac d} (g : inA Q J a) (t : 0 < a.1 ∧ a.1 < J) :
    inA (A.box B Q) K (A.tick B a) := by
  have u := (h.in_time' t).1 g.1
  exact (h.inner_act B (h.safe g) t (h.slide_dom B ⟨u.1.le,u.2.le⟩)).2 g

lemma cell_in {x : Pl d} {t : ℝ} (hx : inS Q x) (g : Q.t0 ≤ t ∧ t ≤ Q.t1) :
    cellR (x,t) ∈ cls' (d:=d) (J:=J) Q := by
  have m := h.time_dom g
  refine R6.cell_cl m.1.le m.2 hx ((cdf_le (by exact_mod_cast NeZero.pos J) _).trans ?_)
  have := g.1; have := g.2
  unfold Box.t1 at *
  rw [abs_le]; constructor <;> linarith

end Inner
end Tile
#print axioms Tile.Inner.inner_act
#print axioms Tile.Inner.md_stop
end FH.CT
