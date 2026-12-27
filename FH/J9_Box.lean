/- The frame of 26 rectangles as a division, preserving the actual box
   at its center. No alignment between the two spatial origins is used. -/
import FH.J9_Cross
import FH.HX_WZD
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J9
open FH FH.HX.Sh FH.HX.Cu FH.HX.Cu.J9 FH.J8
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}
  {lam : Record} {b : V3_D} {n : ℕ}

open FHGR (axI axT fbox)
open FH.BR (evs bdC)

abbrev Index := Fin 3 × Fin 3 × Fin 3
abbrev three : Finset (Fin 3) := Finset.univ
abbrev blocks : Finset Index := three ×ˢ (three ×ˢ three)
abbrev center : Index := (1,1,1)
lemma has_center : center ∈ blocks := by simp [blocks,three]
lemma count : (blocks.erase center).card = 26 := by decide

structure Layout (Q B : Box) (r M : ℝ) : Prop where
  inside : FHGR.InB Q B r
  unit : 1 ≤ r
  x : (Q.L1 : ℝ) ≤ M
  y : (Q.L2 : ℝ) ≤ M
  z : Q.len ≤ M

variable {r M : ℝ}
lemma Layout.span (h : Layout Q B r M) (i : Index) :
    Span (Bx Q B 1 i) r M := by
  obtain ⟨⟨l1,l2,l3⟩,d1,d2,d3⟩ := FHGR.fbox_sides (w := 1) h.inside i
  unfold Bx
  split
  next e =>
    subst i
    simp [fbox,axI,axT,Box.t1,B.hlen] at d1 d2 d3
    exact ⟨h.inside.m1,h.inside.m2,h.inside.m3,(Nat.cast_le.2 d1).trans h.x,(Nat.cast_le.2 d2).trans h.y,d3.trans h.z⟩
  next => exact ⟨l1,l2,l3,d1.trans h.x,d2.trans h.y,d3.trans h.z⟩

lemma Layout.partition (h : Layout Q B r M) :
    ∃ C : Finset Site,
      Dv blocks (Bx Q B 1) Q {B.t0,B.t1} ∧
      (∀ t ev, Q.t0 < t → t < Q.t1 → t ∉ ({B.t0,B.t1} : Set ℝ) → ev.ok Q.sites →
        Cr blocks (Bx Q B 1) t ev → ev ∈ evs C) ∧
      ((∑ i ∈ blocks, (bdC (Bx Q B 1 i)).card : ℕ) : ℝ) ≤ 6 * (9*M^2) ∧
      ((evs C).card : ℝ) * (Q.t1 - Q.t0) ≤ 528 * (9*M^2) ∧
      ((∑ i ∈ blocks, (Bx Q B 1 i).sites.card : ℕ) : ℝ) ≤ 9*M^2 := by
  have hB := h.inside
  have l1 := hB.l1; have h1 := hB.h1; have l2 := hB.l2; have h2 := hB.h2
  have l3 := hB.l3; have h3 := hB.h3; have m3 := hB.m3
  have := h.unit
  have tt : B.t1 - B.t0 = B.len := by unfold Box.t1; ring
  have tq : Q.t1 - Q.t0 = Q.len := by unfold Box.t1; ring
  have i1 : Q.x1 ≤ B.x1 := by exact_mod_cast (show (Q.x1 : ℝ) ≤ B.x1 by linarith)
  have i2 : Q.x2 ≤ B.x2 := by exact_mod_cast (show (Q.x2 : ℝ) ≤ B.x2 by linarith)
  have i3 : B.x1 + B.L1 ≤ Q.x1 + Q.L1 := by
    exact_mod_cast (show (B.x1 : ℝ) + B.L1 ≤ Q.x1 + Q.L1 by linarith)
  have i4 : B.x2 + B.L2 ≤ Q.x2 + Q.L2 := by
    exact_mod_cast (show (B.x2 : ℝ) + B.L2 ≤ Q.x2 + Q.L2 by linarith)
  have a1 := axZ_fr i1 i3
  have a2 := axZ_fr i2 i4
  have a3 := axR_fr (t := Q.t0) (s := Q.t1) (t' := B.t0) (s' := B.t1)
    (by linarith) (by linarith) (by linarith)
  rw [tq] at a3
  have hP : IsP (Bx Q B 1) three three three
      (fun i => (axI Q.x1 Q.L1 B.x1 B.L1 i).1) (fun i => (axI Q.x1 Q.L1 B.x1 B.L1 i).2)
      (fun i => (axI Q.x2 Q.L2 B.x2 B.L2 i).1) (fun i => (axI Q.x2 Q.L2 B.x2 B.L2 i).2)
      (fun i => (axT Q.t0 Q.t1 B.t0 B.t1 i).1) (fun i => (axT Q.t0 Q.t1 B.t0 B.t1 i).2) :=
    fun i _ => by
      unfold Bx
      by_cases e : i = (1,1,1)
      · rw [if_pos e,e]; simp [axI,axT,tt]
      · rw [if_neg e]; refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
        have := a3.one i.2.2 (Finset.mem_univ _)
        simp only [fbox]; exact if_pos (by linarith)
  refine ⟨_,prod_dv a1 a2 a3 hP,Csite_ok a1 a2 a3 hP,?_⟩
  have z1 := bd_sum a1 a2 a3 hP h.x h.y h.z
  have z2 := ev_sum a1 a2 a3 hP h.x h.y h.z
  have z3 := wd_sum a1 a2 a3 hP h.x h.y
  norm_num only [three, Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,
    show (3:ℝ)+3+3 = 9 by norm_num] at z1 z2 z3
  exact ⟨z1,z2,z3⟩

end FH.J9
#print axioms FH.J9.Layout.partition
