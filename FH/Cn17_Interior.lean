/-
FH.Cn17_Interior. The depth hypothesis on all points of a placed box implies the spatial and temporal slack needed for unrestricted walls.
-/
import FH.BP_Interior
import FH.Cn17_Prescribed
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E17
open FH FH.U FH.BP
open Classical
local notation "er" => ENNReal.ofReal

variable {Q R : Box} {x : Site} {t d : ℝ} {lam : Record}

def Deep (Q R : Box) (d : ℝ) := ∀ y ∈ R.set, Q.deep y d

theorem Deep.room (h : Deep Q R d) (hd : 18 ≤ d) : Room Q R := by
  have hl : R.t0 ≤ R.t1 := by unfold Box.t1;linarith [R.hlen]
  obtain ⟨⟨a,_⟩,⟨b,_⟩,c,_⟩ := deep_faces (by linarith : 0 ≤ d)
    (h (R.x1-1/2,R.x2-1/2,R.t0) (by simp [Box.set,hl]))
  obtain ⟨⟨_,a'⟩,⟨_,b'⟩,_,c'⟩ := deep_faces (by linarith : 0 ≤ d)
    (h (R.x1+(R.L1:ℝ)-1/2,R.x2+(R.L2:ℝ)-1/2,R.t1) (by simp [Box.set,hl]))
  dsimp only at a b c a' b' c'
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,by linarith,by linarith⟩
  · exact_mod_cast (show (Q.x1:ℝ)+2 ≤ R.x1 by linarith)
  · exact_mod_cast (show (R.x1:ℝ)+R.L1+2 ≤ Q.x1+(Q.L1:ℝ) by linarith)
  · exact_mod_cast (show (Q.x2:ℝ)+2 ≤ R.x2 by linarith)
  · exact_mod_cast (show (R.x2:ℝ)+R.L2+2 ≤ Q.x2+(Q.L2:ℝ) by linarith)

theorem point (hx : x ∈ R.sites) (ht : R.t0 < t ∧ t ≤ R.t1) :
    ((x.1:ℝ),(x.2:ℝ),t) ∈ R.set := by
  obtain ⟨⟨a,b⟩,c,e⟩ := (site_iff ..).mp hx
  have u : (R.x1:ℝ) ≤ x.1 := by exact_mod_cast a
  have v : (R.x2:ℝ) ≤ x.2 := by exact_mod_cast c
  have m : (x.1:ℝ)+1 ≤ R.x1+(R.L1:ℝ) := by exact_mod_cast (show x.1+1 ≤ R.x1+R.L1 by omega)
  have n : (x.2:ℝ)+1 ≤ R.x2+(R.L2:ℝ) := by exact_mod_cast (show x.2+1 ≤ R.x2+R.L2 by omega)
  simp only [Box.set,Set.mem_setOf_eq]
  exact ⟨by linarith,by linarith,by linarith,by linarith,ht.1.le,ht.2⟩

theorem Deep.unrest (h : Deep Q R d) (hd : 18 ≤ d) (o : Unrestr Q lam) : NoWall R lam := by
  intro a ha _ ht hx
  obtain ⟨f,hf⟩ := (o a ha).2.2.2.2
  obtain ⟨⟨b,c⟩,⟨e,g⟩,i,j⟩ := deep_faces (by linarith : 0 ≤ d) (h _ (point hx ht))
  dsimp only at b c e g i j
  cases f <;> simp only [faceDepth] at hf <;> linarith

#print axioms Deep.room
#print axioms Deep.unrest
end FH.E17
