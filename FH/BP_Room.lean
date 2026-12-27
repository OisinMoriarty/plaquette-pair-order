/-
FH.BP_Room. All trial cubes and both rounding conventions have room to spare inside the parent cube.
-/
import FH.BP_Record
import FH.R6_Geo
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

variable {Q R : Box} {G : Graph} {lam : Record} {z : V3} {r u : ℝ} {v : V3}

/-- Enough room for the original edge and the maximal displacement of both ends. -/
structure Room (Q R : Box) : Prop where
  x : Q.x1+2 ≤ R.x1 ∧ R.x1+R.L1+2 ≤ Q.x1+Q.L1
  y : Q.x2+2 ≤ R.x2 ∧ R.x2+R.L2+2 ≤ Q.x2+Q.L2
  lo : Q.t0+4 ≤ R.t0
  hi : R.t1+4 ≤ Q.t1

theorem deep_faces {d : ℝ} (hd : 0 ≤ d) (h : Q.deep z d) :
    (Q.x1-1/2 ≤ z.1-d ∧ z.1+d ≤ Q.x1+(Q.L1:ℝ)-1/2) ∧
    (Q.x2-1/2 ≤ z.2.1-d ∧ z.2.1+d ≤ Q.x2+(Q.L2:ℝ)-1/2) ∧
    (Q.t0 ≤ z.2.2-d ∧ z.2.2+d ≤ Q.t1) := by
  have mn := h (show (z.1-d,z.2.1-d,z.2.2-d) ∈ Q3 z d by simp [Q3,abs_of_nonneg hd])
  have mx := h (show (z.1+d,z.2.1+d,z.2.2+d) ∈ Q3 z d by simp [Q3,abs_of_nonneg hd])
  exact ⟨⟨mn.1,mx.2.1⟩,⟨mn.2.2.1,mx.2.2.2.1⟩,mn.2.2.2.2.1,mx.2.2.2.2.2⟩

theorem space {i j : ℤ} {m n : ℕ} {x : ℝ} (hr : 8192 ≤ r)
    (left : (i:ℝ)-1/2 ≤ x-(1.3*r+17)) (right : x+(1.3*r+17) ≤ (i:ℝ)+m-1/2)
    (h : u ≤ 2*r) (k : |(n:ℝ)-u| ≤ 128) (w : |(j:ℝ)+((n:ℝ)-1)/2-x| ≤ u/8+257) :
    i+2 ≤ j ∧ j+n+2 ≤ i+m := by
  obtain ⟨a,b⟩ := abs_le.mp k
  obtain ⟨c,d⟩ := abs_le.mp w
  constructor
  · exact_mod_cast (show (i:ℝ)+2 ≤ j by linarith)
  · exact_mod_cast (show (j:ℝ)+n+2 ≤ (i:ℝ)+m by linarith)

theorem room_tb (hr : 8192 ≤ r) (h : Q.deep z (1.3*r+17)) (t : R6.Tb z r R) :
    Room Q R := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ := deep_faces (by linarith) h
  have xy := t.L.1
  have h2 : |(R.L2:ℝ)-R.s| ≤ 128 := xy ▸ t.L.2
  obtain ⟨m,n⟩ := abs_le.mp t.t
  refine ⟨space hr a b t.s1.2 t.L.2 t.x1,space hr c d t.s1.2 h2 t.x2,?_,?_⟩
  · linarith [t.len,t.s1.2]
  · unfold Box.t1 at *
    linarith [t.len,t.s1.2]

theorem trial_box (ph : Phase) (hr : 8192 ≤ r) (h : Q.deep z (1.3*r+17))
    (hu : u ∈ Set.Icc r (2*r)) (hv : v ∈ cubeS (1/8) u) :
    (cand ph z u v).IsCube ∧ Room Q (cand ph z u v) := by
  have t : R6.Tb z r (cand ph z u v) := R6.tb_cand ph z (by linarith : 0 < r) hu.1 hu.2 hv
  exact ⟨⟨t.lat,t.L.1,by norm_num [b₀];exact t.L.2,t.len⟩,room_tb hr h t⟩

#print axioms trial_box
end FH.BP
