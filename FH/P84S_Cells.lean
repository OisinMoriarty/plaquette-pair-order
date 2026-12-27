/-
Covariance of closed cells, inset depth, interior actions and the
plain-wall edge condition for the actual corrected exterior.
-/
import FH.P84S_Boxes
open FH.PA FH.PB FH.R6
noncomputable section
namespace FH.P84S.Motion

variable {n : ℕ} [NeZero n] (m : Motion) (Q : Box)

theorem relabs (c : RC n n) :
    |(rlc (m.box Q) n n (pos (m.rc c))).1| = |(rlc Q n n (pos c)).1| ∧
    |(rlc (m.box Q) n n (pos (m.rc c))).2.1| = |(rlc Q n n (pos c)).2.1| ∧
    |(rlc (m.box Q) n n (pos (m.rc c))).2.2| = |(rlc Q n n (pos c)).2.2| := by
  obtain ⟨h₁,h₂,h₃⟩ := m.pos_maps c
  have e := And.intro (h₁.abs (mid Q).1) (And.intro (h₂.abs (mid Q).2.1) (h₃.abs (mid Q).2.2))
  simp only [rlc,box,Sign.start_centre,Sign.lower_centre]
  exact e

theorem depth (c : RC n n) : dep (m.box Q) (m.rc c) = dep Q c := by
  obtain ⟨a,b,t⟩ := m.relabs Q c
  unfold dep
  simp only [a,b,t]
  rfl

theorem cells_mem (c : RC n n) :
    m.rc c ∈ cls' (m.box Q) ↔ c ∈ cls' Q := by
  obtain ⟨a,b,t⟩ := m.relabs Q c
  simp only [cls',Finset.mem_filter,Finset.mem_univ,true_and,a,b,t]
  rfl

theorem cells : cls' (d:=n) (J:=n) (m.box Q) = (cls' Q).image m.rc := by
  ext c
  constructor
  · intro h
    exact Finset.mem_image.mpr ⟨m.rc c,(m.cells_mem Q _).mp (by rwa [m.rc_rc]),m.rc_rc _⟩
  · intro h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
    exact (m.cells_mem Q _).mpr hu

theorem base_mem (x : Pl n) : inS (m.box Q) (m.pl x) ↔ inS Q x := by
  obtain ⟨a,b⟩ := m.pl_maps x
  simp only [inS,box,Sign.start_centre,a.abs,b.abs]

theorem time_mem (t : ℝ) : inT (m.box Q) n (m.t.real t) ↔ inT Q n t := by
  have e : Maps n m.t t (m.t.real t) := ⟨0,by simp⟩
  simp only [inT,box,Sign.lower_centre,e.abs]

theorem inside (a : ℝ × Ac n) : inA (m.box Q) n (m.actP a) ↔ inA Q n a := by
  constructor
  · intro h
    refine ⟨(m.time_mem (n:=n) Q a.1).mp h.1,fun u hu => ?_⟩
    have hv := (m.mem_uo (a:=a.2) (u:=u)).mpr hu
    exact (m.base_mem Q u.1).mp (h.2 (m.unit u) hv)
  · intro h
    refine ⟨(m.time_mem (n:=n) Q a.1).mpr h.1,fun u hu => ?_⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ((m.uo_perm a.2).mem_iff.mp hu)
    exact (m.base_mem Q v.1).mpr (h.2 v hv)

theorem edge_iff (G : Finset (MkB n n)) (ω : Hs n) :
    plB Q (extC Q ω G) ↔
      ∀ c ∈ cls' (d:=n) (J:=n) Q, atCell G c true → 0 < dep Q c := by
  classical
  constructor
  · rintro h c hc ⟨z,hz,rfl,he⟩
    by_contra hn
    exact h z (Finset.mem_filter.mpr ⟨hz,hn⟩) (he rfl) hc
  · intro h z hz he hc
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hz
    exact h₂ (h z.cell hc ⟨_,h₁,rfl,fun _ => he⟩)

theorem plain {G G' : Finset (MkB n n)} (ω ω' : Hs n)
    (h : m.SameMarks (cls' Q) G G') :
    plB Q (extC Q ω G) ↔ plB (m.box Q) (extC (m.box Q) ω' G') := by
  rw [edge_iff,edge_iff,m.cells]
  constructor
  · intro g c hc
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hc
    rw [m.depth,← h _ hu true]
    exact g _ hu
  · intro g c hc e
    rw [← m.depth Q c]
    exact g _ (Finset.mem_image_of_mem _ hc) ((h _ hc true).mp e)

theorem marks_deep {G G' : Finset (MkB n n)} (h : m.Marks G G')
    (deep : ∀ z ∈ G, 0 < dep Q z.cell) : ∀ z ∈ G', 0 < dep (m.box Q) z.cell := by
  intro z hz
  obtain ⟨u,hu,eq,_⟩ := (h.symm.cells z.cell false).mp ⟨_,hz,rfl,by simp⟩
  have hg := deep _ hu
  rw [eq] at hg
  have hdep := m.depth Q (m.rc z.cell)
  rw [m.rc_rc] at hdep
  rw [hdep]; exact hg

end FH.P84S.Motion
#print axioms FH.P84S.Motion.cells
#print axioms FH.P84S.Motion.depth
#print axioms FH.P84S.Motion.inside
#print axioms FH.P84S.Motion.plain
#print axioms FH.P84S.Motion.marks_deep
