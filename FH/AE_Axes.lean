/-
Both spatial orientations of a fixed-phase candidate.
-/
import FH.AE_Side
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr.R12
open FH
open Classical
variable {Q V : Box} {P : Params} {j k i B : ℕ} {u r z : ℝ}
variable {ph : Phase} {x v : V3} {T : Tile} {W : Panel}

theorem side_x {f : Face} (ph : Phase) (hf : f = .x1lo ∨ f = .x1hi)
    (hr : 256 ≤ u/2^j) (hi : i < 2^j) (hk : k < 2^j) :
    ∃ W : Panel, Registered W ph u ⟨f,j,i,k⟩ := by
  obtain ⟨A,s⟩ := strip ph.o.2 ph.up2 hr hi
  obtain ⟨t0,t1⟩ := time_end hr hk
  let e : ℤ := if f = .x1lo then 0 else Lof u
  let W : Panel := ⟨0,e,A.left,u*k/2^j,0,A.wide,u/2^j⟩
  have e0 : 0 ≤ e := by unfold e;split <;> omega
  have e1 : e + (0:ℕ) ≤ Lof u := by unfold e;split <;> omega
  have rp : 0 ≤ u/2^j := by linarith
  refine ⟨W,fun Q a => ?_,⟨rp,fun h => False.elim (h rfl),fun _ => s.size,fun _ => ⟨?_,?_⟩⟩,?_⟩
  · have geo : ∀ z, tang f z ∈ Tile.region Q ⟨f,j,i,k⟩ ↔ hit W Q z := by
      intro z
      have g := at_y (W:=W) a s rfl rfl z.2.1
      have t := at_time (W:=W) a j k rfl rfl z.2.2
      rcases hf with rfl|rfl <;> exact and_congr g t
    refine ⟨?_,?_,foot_from_geo geo,geo,e0,?_,s.start,?_,t0,rp,?_⟩
    · rcases hf with rfl|rfl <;> rfl
    · rcases hf with rfl|rfl <;> simp [normal,W,e,facePlane,a.l1]
    · rw [a.l1]; exact e1
    · rw [a.l2]; exact s.stop
    rw [a.time]; exact t1
  all_goals change _ ≤ _; dsimp only [W]; linarith
#print axioms side_x

theorem side_y {f : Face} (ph : Phase) (hf : f = .x2lo ∨ f = .x2hi)
    (hr : 256 ≤ u/2^j) (hi : i < 2^j) (hk : k < 2^j) :
    ∃ W : Panel, Registered W ph u ⟨f,j,i,k⟩ := by
  obtain ⟨A,s⟩ := strip ph.o.1 ph.up1 hr hi
  obtain ⟨t0,t1⟩ := time_end hr hk
  let e : ℤ := if f = .x2lo then 0 else Lof u
  let W : Panel := ⟨1,A.left,e,u*k/2^j,A.wide,0,u/2^j⟩
  have e0 : 0 ≤ e := by unfold e;split <;> omega
  have e1 : e + (0:ℕ) ≤ Lof u := by unfold e;split <;> omega
  have rp : 0 ≤ u/2^j := by linarith
  refine ⟨W,fun Q a => ?_,⟨rp,fun _ => s.size,fun h => False.elim (h rfl),fun _ => ⟨?_,?_⟩⟩,?_⟩
  · have geo : ∀ z, tang f z ∈ Tile.region Q ⟨f,j,i,k⟩ ↔ hit W Q z := by
      intro z
      have g := at_x (W:=W) a s rfl rfl z.1
      have t := at_time (W:=W) a j k rfl rfl z.2.2
      rcases hf with rfl|rfl <;> exact and_congr g t
    refine ⟨?_,?_,foot_from_geo geo,geo,s.start,?_,e0,?_,t0,rp,?_⟩
    · rcases hf with rfl|rfl <;> rfl
    · rcases hf with rfl|rfl <;> simp [normal,W,e,facePlane,a.l2]
    · rw [a.l1]; exact s.stop
    · rw [a.l2]; exact e1
    rw [a.time]; exact t1
  all_goals change _ ≤ _; dsimp only [W]; linarith
#print axioms side_y
end FH.QG.SH.MF.Tr.R12
