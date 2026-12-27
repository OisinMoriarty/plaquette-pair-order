/-
A regular presentation is a closed, legal history with distinct global
clocks, neutral single-site prescriptions, and no actions at the two time
faces. Ordered interior clocks taken fresh from such a presentation glue
without exterior collisions.
-/
import FH.Sync_View
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Sync
open Classical Lens General
variable {d J : ℕ} [NeZero d] [NeZero J] {Q : Box}
  {a b : HB d J} {r s t H : ℝ} {x y : Pl d} {X : Finset ℝ}
  {c : ℝ → Pl d → ℝ}

structure Regular (Q : Box) (w : HB d J) : Prop where
  legal : cls J w.1
  one : ∀ t u v, (t,u) ∈ acs w.1 → (t,v) ∈ acs w.1 → u = v
  neutral : ∀ t p, (t,.inr p) ∈ acs w.1 → ∃ x i j,
    p = ([(x,i,j)],some 0,decide ((0:ℤ) ≠ 0))
  faces : ∀ r ∈ Rim.slices true J Q, ∀ z, (r,z) ∉ acs w.1

def Ready (V : CbB d J) (e : ExB d J) : Prop :=
  ∃ (w : HB d J) (G₁ : Finset (MkB d J)), extC V.1 w.1 G₁ = e ∧ Regular V.1 w

omit [NeZero J] in
theorem Regular.simple (h : Regular Q a) : Simple a.1 :=
  fun t _ _ _ _ u v => Sum.inl.inj (h.one t _ _ u v)

def anchors (Q : Box) (a : HB d J) : Finset ℝ :=
  insert (J:ℝ) (Rim.slices true J Q ∪ ((acs a.1).map Prod.fst).toFinset)

omit [NeZero J] in
theorem anchor_face (Q : Box) (a : HB d J) : Rim.slices true J Q ⊆ anchors Q a :=
  fun _ hr => Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inl hr))

omit [NeZero J] in
theorem included (Q : Box) (a : HB d J) :
    md J Q.t0 ∈ anchors Q a ∧ md J Q.t1 ∈ anchors Q a :=
  ⟨anchor_face Q a (by simp [Rim.slices]),anchor_face Q a (by simp [Rim.slices])⟩

omit [NeZero J] in
theorem anchor_map (Q : Box) {z : Ac d} (h : (r,z) ∈ acs a.1) : r ∈ anchors Q a :=
  Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inr
    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,h,rfl⟩))))

theorem anchor_bound (h : Clear J Q Set.univ) : ∀ r ∈ anchors Q a, 0 < r ∧ r ≤ J := by
  intro r hr
  rcases Finset.mem_insert.mp hr with eq|hr
  · rw [eq]; exact ⟨dpos,le_rfl⟩
  rcases Finset.mem_union.mp hr with hs|hs
  · simp only [Rim.slices,if_true,Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl
    · exact ⟨h.1.1,(md_pos _).2.le⟩
    · exact ⟨h.2.1,(md_pos _).2.le⟩
  · obtain ⟨⟨t,z⟩,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    exact ⟨(time_mem hm).1,(time_mem hm).2.le⟩

theorem away (hl : Q.len < J) (h : Clear J Q Set.univ) :
    md J Q.t0 ≠ md J Q.t1 := by
  have hi := mdR_eq h.2.1.ne'
  have h0 := Q.hlen
  rcases arc (J:=J) Q hl with ⟨u,_⟩|⟨u,_⟩ <;> linarith

omit [NeZero J] in
theorem valid (h : Simple a.1) (q : Rim.Quiet (Rim.slices true J Q) a)
    (p : Plan J (md J Q.t1) (anchors Q a) c) :
    Setup a (anchors Q a) (md J Q.t1) c :=
  ⟨h,q _ (by simp [Rim.slices]),fun _ _ hm => anchor_map Q hm,by simp [anchors],p⟩

variable (S : Setup a (anchors Q a) (md J Q.t1) c)
include S

theorem regular (q : Rim.Quiet (Rim.slices true J Q) a) : Regular Q (play S) := by
  refine ⟨closed S,?_,?_,?_⟩
  · intro t u v hu hv
    have get (z : Ac d) : (t,z) ∈ acs (play S).1 → (t,z) ∈ acts a (anchors Q a) c :=
      (played S z).trans (acts_iff _).symm |>.mp
    exact single S (get u hu) (get v hv)
  · intro t p hp
    rcases (played S _).mp hp with ⟨e,_,he⟩|⟨r,_,x,_,he⟩
    · cases he
    · exact ⟨x,_,_,Sum.inr.inj he⟩
  · intro r hr z hz
    rcases (played S _).mp hz with ⟨e,he,_⟩|⟨s,hs,x,eq,_⟩
    · exact q _ hr e he
    · exact avoid S hs (anchor_face Q a hr) x eq.symm

theorem ends (hl : Q.len < J) (h : Clear J Q Set.univ) : Port.Ends Q a (play S) := by
  intro x _
  rw [mdR_eq h.2.1.ne']
  exact ⟨(low S (included Q a).1 (away hl h) (md_pos _).2 x).symm,
    (high S (included Q a).2 (md_pos _).2 x).symm⟩

end FH.RiskH.Sync
#print axioms FH.RiskH.Sync.regular
#print axioms FH.RiskH.Sync.ends
