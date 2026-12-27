/-
Membership in a candidate tile matches exact spatial strips and time intervals.
-/
import FH.AE_Anchor
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr.R12
open FH
open Classical
variable {Q V : Box} {P : Params} {j k i B : ℕ} {u r z : ℝ}
variable {ph : Phase} {x v : V3} {T : Tile} {W : Panel}

theorem at_x {A : Span} (a : AtPhase ph u Q)
    (s : SpanSpec ph.o.1 ph.up1 u j k A) (wx : W.x = A.left) (ww : W.w = A.wide) (z : ℝ) :
    z+1/2 ∈ ivl1 Q j k ↔ rx W Q z := by
  have p := s.endpoints _ a.x1
  rw [ivl1,a.phase,a.l1,p.1,p.2,rx,wx,ww,Set.mem_Ico,Int.cast_add (Q.x1+A.left),Int.cast_natCast]

theorem at_y {A : Span} (a : AtPhase ph u Q)
    (s : SpanSpec ph.o.2 ph.up2 u j k A) (wx : W.y = A.left) (ww : W.h = A.wide) (z : ℝ) :
    z+1/2 ∈ ivl2 Q j k ↔ ry W Q z := by
  have p := s.endpoints _ a.x2
  rw [ivl2,a.phase,a.l2,p.1,p.2,ry,wx,ww,Set.mem_Ico,Int.cast_add (Q.x2+A.left),Int.cast_natCast]

theorem time_end (hr : 256 ≤ u/2^j) (hi : i < 2^j) :
    0 ≤ u*i/2^j ∧ u*i/2^j + u/2^j ≤ u := by
  have p : 0 < (2:ℝ)^j := by positivity
  have hu : 0 < u := by simpa using (lt_div_iff₀ p).mp (by linarith : 0 < u/2^j)
  refine ⟨by positivity,?_⟩
  rw [← add_div,div_le_iff₀ p,← mul_add_one]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show i+1 ≤ 2^j from hi)) hu.le

structure Registered (W : Panel) (ph : Phase) (u : ℝ) (T : Tile) : Prop where
  fits : ∀ Q, AtPhase ph u Q → Fits W Q T
  sized : W.Sized (u/2^T.j)
  dt : W.dt ≤ 2*(u/2^T.j)

theorem Registered.small {o : ℕ} (a : Registered W ph u T)
    (hj : T.j = o) (hr : 256 ≤ u/2^o) :
    W.Sized (u/2^o) ∧ 0 < W.along ∧ 0 < W.tall ∧
      (W.along:ℝ) ≤ 2*(u/2^o) ∧ (W.tall:ℝ) ≤ 2*(u/2^o) ∧ 0 ≤ W.dt ∧ W.dt ≤ 2*(u/2^o) := by
  subst o
  have p := a.sized
  let r := u / 2^T.j
  have q : 1 ≤ r/2 := by unfold r;linarith
  obtain ⟨h1,h2⟩ := Avg.Patch.size p
  refine ⟨p,?_,?_,h1,h2,p.1,a.dt⟩
  · unfold Avg.Patch.along
    split
    · next h => exact_mod_cast q.trans (p.2.1 (by rw [h];decide)).1
    · next h => exact_mod_cast q.trans (p.2.2.1 h).1
  unfold Avg.Patch.tall
  split
  · next h => exact_mod_cast q.trans (p.2.1 (by rw [h]; decide)).1
  · next h => exact Nat.floor_pos.2 (q.trans (p.2.2.2 h).1)

#print axioms at_x
#print axioms at_y
#print axioms Registered.small
end FH.QG.SH.MF.Tr.R12
