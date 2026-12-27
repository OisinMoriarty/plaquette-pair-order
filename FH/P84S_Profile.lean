/-
Outside marker names and multiplicities need not match. The observable
data are incidence, incidence of an edge, and the installed units for
new insertions. All three are preserved by union.
-/
import FH.P84S_Installed
import FH.PC_A10
open FH.PA FH.PB FH.R6
noncomputable section
namespace FH.P84S
open Classical
variable {d J : ℕ} [NeZero d] [NeZero J]
    {G G' H H' : Finset (MkB d J)} {c : RC d J}
    {S T : Finset (RC d J)} {b : Bool} {X : Finset Cell}

def atCell (G : Finset (MkB d J)) (c : RC d J) (b : Bool) : Prop :=
  ∃ z ∈ G, z.cell = c ∧ (b = true → z.isEd = true)

lemma at_union :
    atCell (G ∪ H) c b ↔ atCell G c b ∨ atCell H c b := by
  simp only [atCell,Finset.mem_union]
  grind

lemma un_union {a : ℝ × Ac d} : a ∈ unB (G ∪ H) ↔ a ∈ unB G ∨ a ∈ unB H := by
  simp only [mem_unB,Finset.mem_union]
  grind

theorem hull_mono (h : S ⊆ T) : hul S ⊆ hul T := by
  intro p hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rcases (Finset.mem_filter.mp hp).2 with a|⟨k,a|⟨q,e,a⟩⟩
  · exact .inl (h a)
  · exact .inr ⟨k,.inl (h a)⟩
  · exact .inr ⟨k,.inr ⟨q,e,h a⟩⟩

lemma subchart (h : S ⊆ T) (e : FH.CY.Chart T X) : FH.CY.Chart S X :=
  ⟨fun _ hp => e.back _ (hull_mono h hp),e.range⟩

lemma selected_at (M : FHG.Marks) :
    atCell (selected d J X M) c b ↔ hit {c} (selected d J X M) := by
  constructor
  · rintro ⟨z,hz,e,_⟩
    exact ⟨z,hz,Finset.mem_singleton.mpr e⟩
  · rintro ⟨z,hz,he⟩
    refine ⟨_,hz,Finset.mem_singleton.mp he,fun _ => ?_⟩
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    rfl

namespace Motion
variable (m : Motion)
def actP (u : ℝ × Ac d) : ℝ × Ac d := (m.t.real u.1,m.ac u.2)
@[simp] theorem actP_actP (u : ℝ × Ac d) : m.actP (m.actP u) = u := by simp [actP]
theorem actP_inj : Function.Injective (m.actP (d:=d)) :=
  Function.Involutive.injective m.actP_actP

def SameMarks (S : Finset (RC d J)) (G G' : Finset (MkB d J)) : Prop :=
  ∀ c ∈ S, ∀ b, atCell G c b ↔ atCell G' (m.rc c) b

structure Marks (G G' : Finset (MkB d J)) : Prop where
  cells : ∀ c b, atCell G c b ↔ atCell G' (m.rc c) b
  acts : ∀ a, a ∈ unB G ↔ m.actP a ∈ unB G'

variable {m}

theorem SameMarks.mono (e : m.SameMarks T G G') (h : S ⊆ T) : m.SameMarks S G G' :=
  fun _ hc => e _ (h hc)

theorem SameMarks.symm (e : m.SameMarks S G G') : m.SameMarks (S.image m.rc) G' G := by
  intro c h b
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp h
  rw [m.rc_rc]
  exact (e _ hc b).symm

theorem SameMarks.has (e : m.SameMarks S G G') :
    hit S G ↔ hit (S.image m.rc) G' := by
  constructor
  · rintro ⟨z,hz,hc⟩
    obtain ⟨w,hw,eq,_⟩ := (e _ hc false).mp ⟨_,hz,rfl,by simp⟩
    exact ⟨w,hw,eq.symm ▸ Finset.mem_image_of_mem _ hc⟩
  · rintro ⟨z,hz,hc⟩
    obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp hc
    obtain ⟨w,hw,eq,_⟩ := (e _ hx false).mpr ⟨_,hz,ex.symm,by simp⟩
    exact ⟨w,hw,eq.symm ▸ hx⟩

theorem Marks.empty (m : Motion) : m.Marks (d:=d) (J:=J) ∅ ∅ := by
  constructor
  · simp [atCell]
  · simp [mem_unB]

theorem Marks.union (h : m.Marks G G') (k : m.Marks H H') :
    m.Marks (G ∪ H) (G' ∪ H') := by
  constructor
  · intro c b
    rw [at_union,at_union,h.cells,k.cells]
  · intro a
    rw [un_union,un_union,h.acts,k.acts]

theorem Marks.symm (h : m.Marks G G') : m.Marks G' G := by
  constructor
  · intro c b
    rw [h.cells,m.rc_rc]
  · intro a
    rw [h.acts,m.actP_actP]

theorem Marks.restrict (h : m.Marks G G') (S : Finset (RC d J)) :
    m.SameMarks S G G' := fun _ _ => h.cells _

theorem Marks.perm (h : m.Marks G G') : ((unB G).map m.actP).Perm (unB G') := by
  have nd (G : Finset (MkB d J)) : (unB G).Nodup :=
    G.nodup_toList.filterMap fun _ _ _ h₁ h₂ => PC.act_inj h₁ h₂
  refine (List.perm_ext_iff_of_nodup ((nd G).map m.actP_inj) (nd G')).mpr ?_
  intro a
  constructor
  · intro ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact (h.acts _).mp hb
  · intro ha
    exact List.mem_map.mpr ⟨_,(h.symm.acts _).mp ha,m.actP_actP _⟩
end Motion

theorem Dir.same_selected (r : Dir) (M : FHG.Marks)
    (h : FH.CY.Chart S (window d J X))
    (h' : FH.CY.Chart (S.image (r.centred d J X).rc) (window d J (X.image r.cell))) :
    (r.centred d J X).SameMarks S (selected d J X M)
      (selected d J (X.image r.cell) (M.map r.point)) := by
  intro c hc b
  have s : ({c} : Finset (RC d J)) ⊆ S := Finset.singleton_subset_iff.mpr hc
  rw [selected_at,selected_at]
  simpa only [Finset.image_singleton] using
    (r.hit_image (subchart s h) (subchart (Finset.image_subset_image s) h') M).symm

end FH.P84S
#print axioms FH.P84S.Motion.SameMarks.has
#print axioms FH.P84S.Motion.Marks.union
#print axioms FH.P84S.Motion.Marks.perm
#print axioms FH.P84S.Dir.same_selected
