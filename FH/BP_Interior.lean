/-
FH.BP_Interior. Every trial wall misses all old half-actions. Its crossing edges are full in the parent and contribute to the charged edge count.
-/
import FH.BP_Room
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

variable {Q R : Box} {G : Graph} {lam : Record} {x y : Site} {v w : Node}

theorem site_iff (R : Box) (x : Site) :
    x ∈ R.sites ↔ (R.x1 ≤ x.1 ∧ x.1 < R.x1+R.L1) ∧ R.x2 ≤ x.2 ∧ x.2 < R.x2+R.L2 := by
  simp only [Box.sites,Finset.mem_product,Finset.mem_Ico]

theorem Room.close (h : Room Q R) (hv : v.In R) (x : |v.site.1-w.site.1| ≤ 1)
    (y : |v.site.2-w.site.2| ≤ 1) (t : |v.time-w.time| ≤ 4) : w.In Q := by
  refine ⟨?_,by linarith [h.lo,hv.2.1,(abs_le.mp t).2],by linarith [h.hi,hv.2.2,(abs_le.mp t).1]⟩
  have m := (site_iff _ _).mp hv.1
  have a := h.x
  have b := h.y
  rw [site_iff]
  rw [abs_le] at x y
  omega

theorem Room.sub (h : Room Q R) : BP.sub Q R :=
  fun _ hv => h.close hv (by simp) (by simp) (by simp)

theorem Room.old (h : Room Q R) (wf : WellFormed Q lam) (nil : lam.added = []) : noOld R lam := by
  intro a ha k inside
  have na : a.kind ≠ .added := by
    intro e
    have v : a ∈ lam.added := List.mem_filter.mpr ⟨ha,by simp [e]⟩
    simp [nil] at v
  have hf : a.kind = .half := by cases p : a.kind <;> first | rfl | exact (na p).elim | exact (k p).elim
  have ax := (wf a ha).2.2.2.2 na
  have tm := (wf a ha).2.2.2.1 hf
  have m := (site_iff _ _).mp inside
  have x := h.x
  have y := h.y
  cases j : a.f <;> rw [j] at ax tm <;>
    first | (have q := ax.2 hf; omega) | simp [Face.temporal] at tm

theorem ends_close (g : FH.GraphOk Q G) (i : Fin G.E) :
    let v := G.node (G.edge i).tl
    let w := G.node (G.edge i).hd
    |v.site.1-w.site.1| ≤ 1 ∧ |v.site.2-w.site.2| ≤ 1 ∧ |v.time-w.time| ≤ 4 := by
  obtain ⟨a,b,c,d⟩ := g.ends i
  obtain ⟨x,y,t⟩ := W.kind_near (g.kind i)
  dsimp only
  rw [a,b]
  rw [abs_le] at c d t
  unfold η at c d
  exact ⟨x,y,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem Room.full (h : Room Q R) (g : FH.GraphOk Q G) {i : Fin G.E}
    (hc : Crossing R G i) : Full Q G i := by
  obtain ⟨a,b,t⟩ := ends_close g i
  by_cases k : (G.node (G.edge i).tl).In R
  · exact ⟨h.sub _ k,h.close k a b t⟩
  have z : (G.node (G.edge i).hd).In R := by
    by_contra no;exact hc (iff_of_false k no)
  exact ⟨h.close z (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]),h.sub _ z⟩

#print axioms Room.old
#print axioms Room.full
end FH.BP
